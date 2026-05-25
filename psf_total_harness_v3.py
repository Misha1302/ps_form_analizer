#!/usr/bin/env python3
"""
Strong PS-form index-analysis test harness for the MCST LLVM internship task.

The harness generates many valid input files for a tested solution, runs the
solution, and compares its output with the expected answer: yes/no/maybe.

Design goals:
  * catch parser bugs: signs, whitespace, term/factor order, INT_MIN;
  * catch semantic bugs: byte-range overlap, different loop iterations,
    induction step/modulo constraints, right-bound reachability;
  * catch normalization bugs: common invariant cancellation, commutative
    products, repeated variables, split coefficients, zero factors;
  * catch hard semantic cases: invariant*induction terms, invariant parity/modulo
    no-cases, step=0 clarification cases, 50 distinct invariants,
    huge access sizes and maximum induction ranges;
  * catch robustness/performance bugs: many terms, many factors, large constants;
  * avoid relying only on hand-written examples: randomized and exhaustive-style
    exact-oracle tests are generated for invariant-free PS-forms with l/r within [-100, 100];
  * use small-world invariant enumeration to construct valid maybe tests with real
    yes/no witnesses, without treating the finite domain as a fake full oracle.

Default generated inputs are intended to stay inside the normal task contract.
The harness treats step=0 with start==end as an official clarified case.
Use --include-risky only for extra robustness tests that may be outside the
main statement wording, such as wrong-direction empty-loop-like ranges.

Usage examples:
  python3 psf_total_harness.py ./psf
  python3 psf_total_harness.py ./psf --profile deep --seed 42
  python3 psf_total_harness.py ./psf --only overlap,two_iteration,random_exact
  python3 psf_total_harness.py --dump-dir tests --profile deep
  python3 psf_total_harness.py --list-generators
"""

from __future__ import annotations

import argparse
import os
import random
import re
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Dict, Iterable, Iterator, List, Optional, Sequence, Tuple, Union

Factor = Union[int, str]
Assignment = Dict[str, int]


@dataclass(frozen=True)
class Case:
    kind: str
    name: str
    input_text: str
    expected: str
    reason: str


@dataclass(frozen=True)
class Expr:
    # Sum of products. A term [] is interpreted as 1, but generators normally
    # avoid empty terms and use [1] instead.
    terms: Tuple[Tuple[Factor, ...], ...]

    def __add__(self, other: "Expr") -> "Expr":
        return Expr(self.terms + other.terms)

    def neg(self) -> "Expr":
        return Expr(tuple(tuple([-1, *term]) for term in self.terms))

    def eval(self, assignment: Assignment) -> int:
        total = 0
        for term in self.terms:
            product = 1
            for factor in term:
                if isinstance(factor, int):
                    product *= factor
                else:
                    product *= assignment[factor]
            total += product
        return total

    def variables(self) -> set[str]:
        result: set[str] = set()
        for term in self.terms:
            for factor in term:
                if isinstance(factor, str):
                    result.add(factor)
        return result

    def render(self, rng: random.Random, style: str = "mixed") -> str:
        if not self.terms:
            return "0"

        pieces: List[str] = []
        for index, term in enumerate(self.terms):
            text = render_term(term, rng, style)
            if index == 0:
                pieces.append(text)
                continue

            # Sometimes render negative terms as '+ -N*x', sometimes as '- N*x'.
            if text.startswith("-") and rng.random() < 0.55:
                op = random_spaces(rng) + "-" + random_spaces(rng)
                pieces.append(op + text[1:].lstrip())
            else:
                op = random_spaces(rng) + "+" + random_spaces(rng)
                pieces.append(op + text)
        return "".join(pieces) if pieces else "0"


def expr(*terms: Sequence[Factor]) -> Expr:
    return Expr(tuple(tuple(term) for term in terms))


def const_expr(value: int) -> Expr:
    if value == 0:
        return Expr(tuple())
    return expr((value,))


def affine_expr(var: str, const: int, coef: int) -> Expr:
    terms: List[Tuple[Factor, ...]] = []
    if const != 0:
        terms.append((const,))
    if coef != 0:
        terms.append((coef, var))
    return Expr(tuple(terms))


def random_spaces(rng: random.Random) -> str:
    return " " * rng.randint(0, 4)


def render_factor(factor: Factor) -> str:
    return str(factor)


def render_term(term: Sequence[Factor], rng: random.Random, style: str) -> str:
    if not term:
        return "1"

    factors = list(term)
    if style in {"mixed", "shuffle"} and len(factors) > 1 and rng.random() < 0.55:
        rng.shuffle(factors)

    sep = random_spaces(rng) + "*" + random_spaces(rng)
    return sep.join(render_factor(f) for f in factors)


def make_input(var: str, left: int, right: int, step: int,
               size1: int, size2: int, psf1: str, psf2: str) -> str:
    return f"{var} {left} {right} {step}\n{size1} {size2}\n{psf1}\n{psf2}\n"


def iter_values(left: int, right: int, step: int) -> List[int]:
    if step == 0:
        return [left] if left == right else []

    values: List[int] = []
    if step > 0:
        value = left
        while value <= right:
            values.append(value)
            value += step
    else:
        value = left
        while value >= right:
            values.append(value)
            value += step
    return values


def ranges_intersect(addr1: int, size1: int, addr2: int, size2: int) -> bool:
    # [addr1, addr1 + size1 - 1] intersects [addr2, addr2 + size2 - 1]
    return addr1 <= addr2 + size2 - 1 and addr2 <= addr1 + size1 - 1


def exact_expr_expected(left: int, right: int, step: int,
                        size1: int, size2: int,
                        induction_var: str,
                        psf1: Expr, psf2: Expr,
                        fixed_assignment: Optional[Assignment] = None) -> str:
    values = iter_values(left, right, step)
    fixed_assignment = dict(fixed_assignment or {})

    for v1 in values:
        a1_assignment = dict(fixed_assignment)
        a1_assignment[induction_var] = v1
        addr1 = psf1.eval(a1_assignment)
        for v2 in values:
            a2_assignment = dict(fixed_assignment)
            a2_assignment[induction_var] = v2
            addr2 = psf2.eval(a2_assignment)
            if ranges_intersect(addr1, size1, addr2, size2):
                return "yes"
    return "no"


def linear_expected(left: int, right: int, step: int,
                    size1: int, size2: int,
                    c1: int, k1: int, c2: int, k2: int) -> str:
    return exact_expr_expected(left, right, step, size1, size2, "i",
                               affine_expr("i", c1, k1), affine_expr("i", c2, k2))


def shuffled_sum(rng: random.Random, terms: Sequence[str]) -> str:
    filtered = [term for term in terms if term and term != "0"]
    if not filtered:
        return "0"
    filtered = list(filtered)
    rng.shuffle(filtered)
    return (random_spaces(rng) + "+" + random_spaces(rng)).join(filtered)


def simple_expr_to_str(var: str, const: int, coef: int) -> str:
    return affine_expr(var, const, coef).render(random.Random(0), "plain")


# ---------------------------------------------------------------------------
# Fixed bug-targeted generators
# ---------------------------------------------------------------------------

def gen_official_examples(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "official", "official_yes_different_iterations",
        make_input("i", 0, 99, 1, 8, 8,
                   "A + 8000*x + 8*i",
                   "A + 8000*x + 8*i + 80"),
        "yes",
        "Official yes pattern: same invariant part, conflict across different iterations."
    )
    yield Case(
        "official", "official_no_step_range",
        make_input("j", -8, 8, 2, 1, 1,
                   "2*x + 2*y + j",
                   "19 + j + 2 * x + 2 * y"),
        "no",
        "Official no pattern: invariant part cancels, induction range cannot cover offset 19."
    )
    yield Case(
        "official", "official_maybe_unknown_invariant",
        make_input("k", 0, 100, 1, 4, 4,
                   "80 + 4*k",
                   "c + 80 + 4*k"),
        "maybe",
        "Official maybe pattern with smaller right bound; unknown c can create or remove dependence."
    )


def gen_overlap(_: random.Random, __: int) -> Iterator[Case]:
    cases = [
        ("same_size_overlap_at_last_byte", 4, 4, "100", "103", "yes",
         "[100..103] intersects [103..106], although base addresses differ."),
        ("same_size_adjacent_no_overlap", 4, 4, "100", "104", "no",
         "[100..103] and [104..107] are adjacent but not overlapping."),
        ("first_wide_second_inside_first", 8, 1, "100", "107", "yes",
         "Second operation touches the last byte of the first operation."),
        ("first_wide_second_after_first", 8, 1, "100", "108", "no",
         "Second operation starts immediately after the first operation."),
        ("second_wide_first_inside_second", 1, 8, "107", "100", "yes",
         "First operation touches the last byte of the second operation."),
        ("second_wide_first_after_second", 1, 8, "108", "100", "no",
         "First operation starts immediately after the second operation."),
        ("overlap_from_left_side", 8, 8, "100", "93", "yes",
         "Second interval [93..100] intersects first interval [100..107]."),
        ("huge_cell_overlap", 64, 64, "1000", "1063", "yes",
         "Large access sizes catch solutions that assume only 1/4/8-byte cells."),
        ("huge_cell_no_overlap", 64, 64, "1000", "1064", "no",
         "Boundary after a 64-byte access should not overlap."),
    ]
    for name, s1, s2, p1, p2, expected, reason in cases:
        yield Case("overlap", name, make_input("i", 0, 0, 1, s1, s2, p1, p2), expected, reason)


def gen_two_iteration(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "two_iteration", "conflict_only_on_different_iterations",
        make_input("i", 0, 20, 1, 1, 1, "8*i", "8*i + 40"),
        "yes",
        "Requires i1 - i2 = 5; checking only the same iteration gives no."
    )
    yield Case(
        "two_iteration", "no_because_offset_not_multiple",
        make_input("i", 0, 20, 1, 1, 1, "8*i", "8*i + 44"),
        "no",
        "Exact equality requires 8*(i1-i2)=44, impossible over integers."
    )
    yield Case(
        "two_iteration", "overlap_makes_near_miss_yes",
        make_input("i", 0, 20, 1, 4, 4, "8*i", "8*i + 6"),
        "yes",
        "Exact equality is impossible, but byte ranges overlap when i1-i2=1."
    )
    yield Case(
        "two_iteration", "different_iteration_with_negative_coef",
        make_input("i", -10, 10, 1, 1, 1, "-3*i", "-3*i + 9"),
        "yes",
        "Requires i1-i2=-3 because coefficient is negative."
    )


def gen_step_modulo(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "step_modulo", "even_step_exact_no",
        make_input("i", 0, 10, 2, 1, 1, "i", "i + 1"),
        "no",
        "All induction values are even; exact difference 1 is impossible."
    )
    yield Case(
        "step_modulo", "even_step_overlap_yes",
        make_input("i", 0, 10, 2, 2, 2, "i", "i + 1"),
        "yes",
        "Same base address does not occur, but size-2 ranges overlap."
    )
    yield Case(
        "step_modulo", "step_three_scaled_yes",
        make_input("i", -9, 9, 3, 1, 1, "2*i", "2*i + 6"),
        "yes",
        "i1-i2=3 is reachable; scaled difference becomes 6."
    )
    yield Case(
        "step_modulo", "step_three_scaled_no",
        make_input("i", -9, 9, 3, 1, 1, "2*i", "2*i + 2"),
        "no",
        "2*(i1-i2) is always divisible by 6, so offset 2 is impossible."
    )
    yield Case(
        "step_modulo", "right_bound_not_reached",
        make_input("i", 0, 10, 4, 1, 1, "i", "10"),
        "no",
        "Values are 0,4,8; the right bound 10 is not an actual induction value."
    )


def gen_parser(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "parser", "leading_minus_and_spaces",
        make_input("i", 0, 10, 1, 1, 1,
                   "   -8   *   i   +   10",
                   "10 - 8*i"),
        "yes",
        "Leading negative term and arbitrary spaces should parse correctly."
    )
    yield Case(
        "parser", "plus_negative_constant",
        make_input("i", 0, 10, 1, 1, 1,
                   "5 + -3*i",
                   "5 - 3*i"),
        "yes",
        "A negative constant may appear after '+'."
    )
    yield Case(
        "parser", "minus_negative_constant",
        make_input("i", 0, 10, 1, 1, 1,
                   "5 - -3*i",
                   "5 + 3*i"),
        "yes",
        "Tests '- -3' tokenization."
    )
    yield Case(
        "parser", "no_spaces_anywhere",
        make_input("i", 0, 20, 1, 4, 4,
                   "A+8000*x+8*i",
                   "A+8000*x+8*i+80"),
        "yes",
        "Parser must not rely on spaces around operators."
    )
    yield Case(
        "parser", "many_spaces_and_tabs_like_blanks",
        make_input("i", 0, 0, 1, 1, 1,
                   "  1    *    x    *    y   +    2  ",
                   "2 + y * x"),
        "yes",
        "Arbitrary spaces and factor order inside a product."
    )
    yield Case(
        "parser", "int_min_constant",
        make_input("i", -100, -100, 1, 1, 1,
                   "-2147483648",
                   "-2147483648"),
        "yes",
        "INT_MIN must be parsed without overflowing a positive int first."
    )
    yield Case(
        "parser", "int_max_with_negative_induction_coef",
        make_input("i", -100, 100, 1, 1, 1,
                   "2147483647 - i",
                   "2147483647 + -1*i"),
        "yes",
        "Equivalent forms with INT_MAX and a negative induction coefficient."
    )


def gen_normalization(_: random.Random, __: int) -> Iterator[Case]:
    fixed = [
        ("combine_like_linear_invariant_terms", "x + x + i", "2*x + i", "x+x and 2*x must normalize to the same monomial."),
        ("commutative_product_terms", "x*y + y*x + 3*i", "2*y*x + 3*i", "x*y and y*x are the same product."),
        ("repeated_variable_power_terms", "x*x + x*x + i", "2*x*x + i", "Repeated variables must not be collapsed into a set."),
        ("subtract_like_terms", "5*x - 2*x + i", "3*x + i", "Like terms with negative signs should combine."),
        ("cancel_to_zero", "x - x + i", "i", "Unknown invariant cancels completely; answer must not be maybe."),
        ("multiply_by_one_and_minus_one", "1*x + -1*y + i", "x - y + i", "1 and -1 factors should be handled."),
        ("zero_terms_do_not_create_maybe", "0*x + i", "i", "A zero coefficient should eliminate the unknown variable."),
        ("split_induction_coefficient", "3*i + 5*i + 7", "8*i + 7", "Split induction terms must combine."),
    ]
    for name, p1, p2, reason in fixed:
        yield Case("normalization", name, make_input("i", -10, 10, 1, 1, 1, p1, p2), "yes", reason)


def gen_maybe(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "maybe", "single_unknown_shift",
        make_input("i", 0, 100, 1, 4, 4,
                   "80 + 4*i",
                   "c + 80 + 4*i"),
        "maybe",
        "c=0 gives conflict; c=1000000 gives no conflict."
    )
    yield Case(
        "maybe", "unknown_base_address",
        make_input("i", 0, 10, 1, 1, 1,
                   "i",
                   "i + c"),
        "maybe",
        "Unknown c may be 0 or may separate the accesses."
    )
    yield Case(
        "maybe", "unknown_after_nonlinear_same_part",
        make_input("i", 0, 0, 1, 1, 1,
                   "x*x",
                   "x*x + c"),
        "maybe",
        "The x*x part cancels, but independent c remains unknown."
    )
    yield Case(
        "maybe", "not_maybe_after_unknown_cancels",
        make_input("i", 0, 0, 1, 1, 1,
                   "2*x",
                   "x + x"),
        "yes",
        "A solution that returns maybe merely because it sees x is too weak."
    )
    yield Case(
        "maybe", "unknown_product_shift",
        make_input("i", -5, 5, 1, 1, 1,
                   "i",
                   "i + x*y"),
        "maybe",
        "x*y can be 0 or very large."
    )
    yield Case(
        "maybe", "case_distinct_unknowns",
        make_input("i", 0, 0, 1, 1, 1,
                   "A",
                   "a"),
        "maybe",
        "A and a are different unknowns; they can be equal or not."
    )


def gen_case_sensitivity(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "case_sensitivity", "uppercase_and_lowercase_are_different",
        make_input("i", 0, 0, 1, 1, 1, "A", "a"),
        "maybe",
        "A and a are distinct invariant variables."
    )
    yield Case(
        "case_sensitivity", "induction_lowercase_vs_invariant_uppercase",
        make_input("a", 0, 0, 1, 1, 1, "A", "a"),
        "maybe",
        "a is induction, A is invariant; A may or may not equal 0."
    )
    yield Case(
        "case_sensitivity", "same_case_cancels",
        make_input("i", 0, 0, 1, 1, 1, "A + i", "A"),
        "yes",
        "Same uppercase variable cancels; i=0 gives exact equality."
    )
    yield Case(
        "case_sensitivity", "induction_uppercase",
        make_input("I", -3, 3, 1, 1, 1, "I + x", "x + 2"),
        "yes",
        "Uppercase induction variable name is valid and distinct from lowercase i."
    )


def gen_loop_edges(_: random.Random, __: int) -> Iterator[Case]:
    yield Case("loop_edges", "single_iteration_yes", make_input("i", 5, 5, 1, 1, 1, "i", "5"), "yes", "left == right means one induction value.")
    yield Case("loop_edges", "single_iteration_no", make_input("i", 5, 5, 1, 1, 1, "i", "6"), "no", "Single induction value 5 cannot equal 6.")
    yield Case("loop_edges", "negative_step_yes", make_input("i", 10, 0, -2, 1, 1, "i", "i - 4"), "yes", "Values 10,8,6,4,2,0 make difference 4 reachable.")
    yield Case("loop_edges", "negative_step_no", make_input("i", 10, 0, -2, 1, 1, "i", "i - 1"), "no", "Difference between two even values cannot be 1.")
    yield Case("loop_edges", "non_dividing_range_last_value_yes", make_input("i", 0, 10, 3, 1, 1, "i", "9"), "yes", "Values are 0,3,6,9; 9 is reached.")
    yield Case("loop_edges", "non_dividing_range_right_not_reached_no", make_input("i", 0, 10, 3, 1, 1, "i", "10"), "no", "Right bound 10 is not reached.")
    yield Case("loop_edges", "left_negative_right_positive", make_input("i", -5, 5, 2, 1, 1, "i", "1"), "yes", "Values -5,-3,-1,1,3,5 include 1.")
    yield Case("loop_edges", "left_negative_right_positive_gap", make_input("i", -5, 5, 2, 1, 1, "i", "0"), "no", "The sequence -5,-3,-1,1,3,5 skips 0.")


def gen_large_constants(_: random.Random, __: int) -> Iterator[Case]:
    yield Case("large_constants", "int_max_exact", make_input("i", 0, 0, 1, 1, 1, "2147483647", "2147483647"), "yes", "INT_MAX constant should be accepted.")
    yield Case("large_constants", "int_min_exact", make_input("i", 0, 0, 1, 1, 1, "-2147483648", "-2147483648"), "yes", "INT_MIN constant should be accepted.")
    yield Case("large_constants", "int_min_coef_induction_same", make_input("i", 1, 1, 1, 1, 1, "-2147483648*i", "-2147483648*i"), "yes", "INT_MIN coefficient must be parsed and multiplied without 32-bit overflow.")
    yield Case("large_constants", "int_min_coef_induction_plus_one_no", make_input("i", 1, 1, 1, 1, 1, "-2147483648*i", "-2147483648*i + 1"), "no", "INT_MIN coefficient product shifted by one byte should be independent for size 1.")

def gen_nonlinear_induction(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "nonlinear_induction", "square_same_expression",
        make_input("i", -10, 10, 1, 1, 1, "i*i + 3*i + 1", "i*i + 3*i + 1"),
        "yes",
        "Repeated induction factor should work at least when both sides are identical."
    )
    yield Case(
        "nonlinear_induction", "square_no_match",
        make_input("i", 0, 10, 1, 1, 1, "i*i", "i*i + 2*i + 2"),
        "no",
        "No pair in 0..10 makes i1^2 equal i2^2+2*i2+2."
    )
    yield Case(
        "nonlinear_induction", "square_different_iterations_yes",
        make_input("i", 0, 10, 1, 1, 1, "i*i", "i*i + 9"),
        "yes",
        "i1=3, i2=0 gives 9."
    )
    yield Case(
        "nonlinear_induction", "square_overlap_near_miss_yes",
        make_input("i", 0, 10, 1, 4, 4, "i*i", "i*i + 10"),
        "yes",
        "Exact difference 10 may be impossible for some pairs, but byte overlap can make it yes."
    )


def gen_mixed_induction_invariant(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "mixed_induction_invariant", "same_unknown_scaled_induction_identity",
        make_input("i", 0, 10, 1, 1, 1, "x*i + 7", "x*i + 7"),
        "yes",
        "A term containing both invariant x and induction i is legal; identical PSFs conflict on the same iteration."
    )
    yield Case(
        "mixed_induction_invariant", "must_not_syntactically_cancel_x_times_i",
        make_input("i", 0, 1, 1, 1, 1, "x*i", "x*i + 1"),
        "maybe",
        "x*i on two operations means x*i1 and x*i2, not the same value; x=1 gives yes, x=0 gives no."
    )
    yield Case(
        "mixed_induction_invariant", "unknown_scaled_reachable_difference_is_yes",
        make_input("i", 0, 1, 1, 1, 1, "x*i", "x*i + x"),
        "yes",
        "For every x, choose i1=1 and i2=0; x*i1 equals x*i2+x, including x=0."
    )
    yield Case(
        "mixed_induction_invariant", "unknown_scaled_unreachable_difference_is_maybe",
        make_input("i", 0, 1, 1, 1, 1, "x*i", "x*i + 2*x"),
        "maybe",
        "x=0 gives conflict, but x=1 would require i1-i2=2 over range {0,1}."
    )
    yield Case(
        "mixed_induction_invariant", "unknown_scaled_square_reachable_is_yes",
        make_input("i", 0, 2, 1, 1, 1, "x*i*i", "x*i*i + x"),
        "yes",
        "For every x, choose i1=1 and i2=0; square difference is 1."
    )
    yield Case(
        "mixed_induction_invariant", "unknown_scaled_square_unreachable_is_maybe",
        make_input("i", 0, 2, 1, 1, 1, "x*i*i", "x*i*i + 2*x"),
        "maybe",
        "x=0 gives conflict, but x=1 would require a square difference of 2, impossible for {0,1,4}."
    )
    yield Case(
        "mixed_induction_invariant", "same_invariant_and_induction_product_with_large_shift",
        make_input("i", 0, 5, 1, 1, 1, "x*i", "x*i + 7"),
        "maybe",
        "x=7 gives conflict with i1=1,i2=0; x=0 gives no conflict."
    )


def gen_invariant_modulo_no(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "invariant_modulo_no", "even_invariants_vs_odd_invariants",
        make_input("i", 0, 0, 1, 1, 1, "2*x", "2*y + 1"),
        "no",
        "2*x is always even and 2*y+1 is always odd; unknown invariants do not automatically imply maybe."
    )
    yield Case(
        "invariant_modulo_no", "even_with_induction_vs_odd",
        make_input("i", -10, 10, 2, 1, 1, "2*x + 4*i", "2*y + 1"),
        "no",
        "The first address is always even; the second is always odd."
    )
    yield Case(
        "invariant_modulo_no", "mod_four_classes_do_not_intersect",
        make_input("i", 0, 0, 1, 1, 1, "4*x + 2", "4*y"),
        "no",
        "Addresses are 2 mod 4 and 0 mod 4 respectively."
    )
    yield Case(
        "invariant_modulo_no", "product_even_vs_odd",
        make_input("i", 0, 0, 1, 1, 1, "2*x*y", "2*A*B + 1"),
        "no",
        "Products multiplied by 2 stay even; adding 1 makes the other side odd."
    )
    yield Case(
        "invariant_modulo_no", "overlap_turns_parity_no_into_maybe",
        make_input("i", 0, 0, 1, 2, 1, "2*x", "2*y + 1"),
        "maybe",
        "For x=y intervals overlap at the odd byte, but for far apart x,y they do not."
    )


def gen_factor_sign_zero(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "factor_sign_zero", "negative_constant_after_multiply",
        make_input("i", -10, 10, 1, 1, 1, "i*-3", "-3*i"),
        "yes",
        "A negative constant can appear as a factor after '*'."
    )
    yield Case(
        "factor_sign_zero", "negative_variable_term",
        make_input("i", 0, 0, 1, 1, 1, "-x", "-1*x"),
        "yes",
        "A unary minus before a variable should be equivalent to multiplying by -1."
    )
    yield Case(
        "factor_sign_zero", "zero_factor_with_unknowns_and_induction",
        make_input("i", -10, 10, 1, 1, 1, "0*x*y*i + 5", "5"),
        "yes",
        "A zero factor kills the whole term even if it contains unknown variables and induction."
    )
    yield Case(
        "factor_sign_zero", "zero_induction_product",
        make_input("i", -10, 10, 1, 1, 1, "i*0 + 1", "1"),
        "yes",
        "Zero factor may appear after the induction variable."
    )
    yield Case(
        "factor_sign_zero", "zero_product_no_overlap",
        make_input("i", 0, 0, 1, 1, 1, "0*x", "1"),
        "no",
        "0*x is exactly 0; with size 1 address 0 and 1 do not overlap."
    )
    yield Case(
        "factor_sign_zero", "negative_commutative_product",
        make_input("i", 0, 0, 1, 1, 1, "-1*x*y", "-y*x"),
        "yes",
        "Sign and commutative product normalization should work together."
    )


def gen_many_invariants(_: random.Random, __: int) -> Iterator[Case]:
    all_vars = [ch for ch in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ" if ch != "i"]
    vars50 = all_vars[:50]
    sum50 = " + ".join(vars50)
    rev_sum50 = " + ".join(reversed(vars50))
    product50 = "*".join(vars50)

    yield Case(
        "many_invariants", "exactly_50_distinct_invariants_sum_cancels",
        make_input("i", 0, 0, 1, 1, 1, sum50, rev_sum50),
        "yes",
        "The task allows up to 50 invariant variables; all of them should be recognized and matched."
    )
    yield Case(
        "many_invariants", "exactly_50_distinct_invariants_sum_plus_one_no",
        make_input("i", 0, 0, 1, 1, 1, sum50, rev_sum50 + " + 1"),
        "no",
        "After all 50 invariants cancel, the addresses differ by one byte."
    )
    yield Case(
        "many_invariants", "exactly_50_distinct_invariants_sum_vs_zero_maybe",
        make_input("i", 0, 0, 1, 1, 1, sum50, "0"),
        "maybe",
        "All invariants may sum to 0, but may also be far from 0."
    )
    yield Case(
        "many_invariants", "one_term_with_50_invariant_factors_same",
        make_input("i", 0, 0, 1, 1, 1, product50, product50),
        "yes",
        "A single term may contain many invariant factors; this is the max-factor shape without induction."
    )
    yield Case(
        "many_invariants", "one_term_with_50_invariant_factors_plus_one_no",
        make_input("i", 0, 0, 1, 1, 1, product50, product50 + " + 1"),
        "no",
        "The huge product cancels exactly; remaining difference is one byte."
    )




def gen_size_boundaries(_: random.Random, __: int) -> Iterator[Case]:
    max_i32 = 2147483647
    yield Case(
        "size_boundaries", "max_size_first_last_byte_overlap",
        make_input("i", 0, 0, 1, max_i32, 1, "0", str(max_i32 - 1)),
        "yes",
        "First interval [0..INT_MAX-1] overlaps with second address at the last byte."
    )
    yield Case(
        "size_boundaries", "max_size_first_adjacent_no_overlap",
        make_input("i", 0, 0, 1, max_i32, 1, "0", str(max_i32)),
        "no",
        "Second address starts immediately after the huge first interval."
    )
    yield Case(
        "size_boundaries", "max_size_second_last_byte_overlap",
        make_input("i", 0, 0, 1, 1, max_i32, str(max_i32 - 1), "0"),
        "yes",
        "First address touches the last byte of the huge second interval."
    )
    yield Case(
        "size_boundaries", "max_size_second_adjacent_no_overlap",
        make_input("i", 0, 0, 1, 1, max_i32, str(max_i32), "0"),
        "no",
        "First address starts immediately after the huge second interval."
    )
    yield Case(
        "size_boundaries", "both_max_size_boundary_overlap",
        make_input("i", 0, 0, 1, max_i32, max_i32, "0", str(max_i32 - 1)),
        "yes",
        "Two huge ranges overlap at one boundary byte."
    )
    yield Case(
        "size_boundaries", "both_max_size_adjacent_no_overlap",
        make_input("i", 0, 0, 1, max_i32, max_i32, "0", str(max_i32)),
        "no",
        "Two huge ranges are adjacent but non-overlapping."
    )


def gen_long_whitespace(_: random.Random, __: int) -> Iterator[Case]:
    spaces = " " * 5000
    yield Case(
        "long_whitespace", "very_long_spaces_between_tokens",
        make_input("i", 0, 10, 1, 1, 1,
                   f"A{spaces}+{spaces}8{spaces}*{spaces}i",
                   f"A{spaces}+{spaces}8{spaces}*{spaces}i"),
        "yes",
        "The statement allows arbitrary many spaces between terms/factors; this catches scanf-token and small-buffer parsers."
    )


def gen_complex_cancellation(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "complex_cancellation", "mixed_induction_term_cancels_inside_one_psf",
        make_input("i", 0, 10, 1, 1, 1,
                   "x*i + x - x*i",
                   "x"),
        "yes",
        "x*i and -x*i are in the same operation evaluation and must cancel before cross-iteration reasoning."
    )
    yield Case(
        "complex_cancellation", "commutative_repeated_product_combines",
        make_input("i", 0, 0, 1, 1, 1,
                   "x*x*y + x*y*x",
                   "2*x*x*y"),
        "yes",
        "Products are commutative and repeated variables represent powers; x*x*y + x*y*x = 2*x*x*y."
    )
    yield Case(
        "complex_cancellation", "split_unknown_scaled_induction",
        make_input("i", 0, 2, 1, 1, 1,
                   "x*i + x*i",
                   "2*x*i"),
        "yes",
        "Within each operation, split products with the same induction value are algebraically identical."
    )
    yield Case(
        "complex_cancellation", "large_cancellation_to_constant_no",
        make_input("i", 0, 0, 1, 1, 1,
                   "2147483647*x - 2147483646*x - x + 5",
                   "6"),
        "no",
        "The invariant part cancels to zero; addresses are exactly 5 and 6 with size 1."
    )
    yield Case(
        "complex_cancellation", "same_monomial_many_orders_and_signs",
        make_input("i", 0, 0, 1, 1, 1,
                   "x*y*z - z*x*y + A*B - B*A + 9",
                   "9"),
        "yes",
        "Canonicalization must include factor sorting/multiset matching across several invariant products."
    )


def gen_mixed_modulo_no(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "mixed_modulo_no", "even_unknown_scaled_induction_vs_odd_shift",
        make_input("i", 0, 1, 1, 1, 1,
                   "2*x*i",
                   "2*x*i + 1"),
        "no",
        "2*x*i1 - 2*x*i2 is always even; it cannot equal 1 for size-1 accesses."
    )
    yield Case(
        "mixed_modulo_no", "even_mixed_polynomial_vs_odd_mixed_polynomial",
        make_input("i", -5, 5, 1, 1, 1,
                   "2*x*i + 2*y*i*i + 2*A*B",
                   "2*c*i + 2*B*A + 1"),
        "no",
        "Both induction-dependent and invariant-only parts remain even on the left-minus-right equality check."
    )
    yield Case(
        "mixed_modulo_no", "size_overlap_turns_even_odd_no_into_yes",
        make_input("i", 0, 1, 1, 2, 1,
                   "2*x*i",
                   "2*x*i + 1"),
        "yes",
        "For the same iteration, the first 2-byte access covers address 2*x*i+1 for every x and i."
    )
    yield Case(
        "mixed_modulo_no", "mod_four_mixed_no",
        make_input("i", 0, 3, 1, 1, 1,
                   "4*x*i + 4*y + 2",
                   "4*A*i + 4*B"),
        "no",
        "One side is always 2 mod 4 and the other is always 0 mod 4."
    )


def gen_interval_modulo_boundaries(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "interval_modulo_boundaries", "mod_four_no_with_unit_sizes",
        make_input("i", 0, 0, 1, 1, 1,
                   "4*x",
                   "4*y + 2"),
        "no",
        "With unit accesses, a 2 mod 4 difference can never be zero."
    )
    yield Case(
        "interval_modulo_boundaries", "same_addresses_mod_four_becomes_maybe_due_to_size1",
        make_input("i", 0, 0, 1, 3, 1,
                   "4*x",
                   "4*y + 2"),
        "maybe",
        "x=y gives byte-range overlap, but x far from y gives no overlap."
    )
    yield Case(
        "interval_modulo_boundaries", "same_addresses_mod_four_becomes_maybe_due_to_size2",
        make_input("i", 0, 0, 1, 1, 3,
                   "4*x + 2",
                   "4*y"),
        "maybe",
        "y=x gives overlap through the second 3-byte access, but far apart variables do not overlap."
    )
    yield Case(
        "interval_modulo_boundaries", "boundary_minus_one_no",
        make_input("i", 0, 0, 1, 4, 4,
                   "0",
                   "4"),
        "no",
        "[0..3] and [4..7] are adjacent; catches <= vs < interval bugs."
    )
    yield Case(
        "interval_modulo_boundaries", "boundary_exact_yes",
        make_input("i", 0, 0, 1, 4, 4,
                   "0",
                   "3"),
        "yes",
        "[0..3] and [3..6] overlap at exactly one byte."
    )


def gen_stress(_: random.Random, __: int) -> Iterator[Case]:
    # 100 terms, each with many factors. Same on both sides => definitely yes.
    many_terms: List[str] = []
    vars_cycle = ["x", "y", "A", "B", "c"]
    for t in range(100):
        factors = [str((t % 7) + 1)]
        # 50 factors total: 1 numeric + 49 variables.
        for j in range(49):
            factors.append(vars_cycle[(t + j) % len(vars_cycle)])
        many_terms.append("*".join(factors))
    big_psf = " + ".join(many_terms)
    yield Case(
        "stress", "max_terms_max_factors_same_expression",
        make_input("i", 0, 1, 1, 1, 1, big_psf, big_psf),
        "yes",
        "Near-max PSF shape: 100 terms and 50 factors per term; same expression must conflict."
    )

    # Many constant terms with known difference.
    left_terms = ["1" for _ in range(100)]
    right_terms = ["1" for _ in range(99)] + ["2"]
    yield Case(
        "stress", "many_constant_terms_no",
        make_input("i", 0, 0, 1, 1, 1, " + ".join(left_terms), " + ".join(right_terms)),
        "no",
        "100 vs 101 with size 1: catches bad constant folding over many terms."
    )

    # Many terms that cancel to the induction variable.
    cancel_terms = []
    for n in range(1, 50):
        cancel_terms.append(f"{n}*x")
        cancel_terms.append(f"-{n}*x")
    yield Case(
        "stress", "many_invariant_terms_cancel_to_induction",
        make_input("i", 7, 7, 1, 1, 1, " + ".join(cancel_terms + ["i"]), "7"),
        "yes",
        "Many invariant terms cancel; solution should not return maybe or overflow temporary structures."
    )


def gen_full_analysis_stress(_: random.Random, __: int) -> Iterator[Case]:
    """Extra high-value stress/regression cases for full solver analysis.

    This group is intentionally small and mostly fast, so it can stay enabled
    in normal profiles. Heavier boundary cases are in gen_tl_full_analysis_stress
    and require --include-tl.
    """
    yield Case(
        "full_analysis_stress", "parser_sign_cancel_to_square_yes",
        make_input("i", 0, 100, 1, 1, 1,
                   "-6*x + 6*x + i*i",
                   "i*i"),
        "yes",
        "Signed invariant terms cancel completely; the remaining nonlinear induction expression is identical."
    )
    yield Case(
        "full_analysis_stress", "duplicate_terms_full_cancel_yes",
        make_input("i", 0, 1000000, 1, 1, 1,
                   "x + x - 2*x + y*y - y*y + i*i",
                   "i*i"),
        "yes",
        "Duplicate and commutative invariant terms cancel; solver must not return maybe merely because it saw unknown variables."
    )
    yield Case(
        "full_analysis_stress", "common_reversed_large_sum_plus_one_no",
        make_input("i", 0, 0, 1, 1, 1,
                   "2*a + 3*b + 4*c + 5*d + 6*e + 7*f + 8*g + 9*h + 10*j + 11*k + 12*l + 13*m + 14*n + 15*o + 16*p + 17*q + 18*r + 19*s + 20*t + 21*u + 22*v + 23*w + 24*x + 25*y + 26*z + i*i",
                   "26*z + 25*y + 24*x + 23*w + 22*v + 21*u + 20*t + 19*s + 18*r + 17*q + 16*p + 15*o + 14*n + 13*m + 12*l + 11*k + 10*j + 9*h + 8*g + 7*f + 6*e + 5*d + 4*c + 3*b + 2*a + i*i + 1"),
        "no",
        "Large common invariant sum is reversed on the right; after cancellation addresses differ by exactly one byte."
    )
    yield Case(
        "full_analysis_stress", "affine_negative_step_yes",
        make_input("i", 100, 0, -1, 1, 1,
                   "2*i + 3",
                   "3*i + 1"),
        "yes",
        "Affine solver should work with descending induction; witness exists at i1=i2=2."
    )
    yield Case(
        "full_analysis_stress", "gcd_unknown_even_odd_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "2*x*i*i",
                   "2*x*i*i + 1"),
        "no",
        "The difference is always odd for unit-size equality; this should be proved by gcd/residue reasoning."
    )
    yield Case(
        "full_analysis_stress", "gcd_unknown_square_diff_two_maybe",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "x*i*i",
                   "x*i*i + 2*x"),
        "maybe",
        "x=0 gives conflict; x=1 asks for a square difference of 2, impossible. This is a real maybe."
    )
    yield Case(
        "full_analysis_stress", "guesser_difference_of_squares_yes",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "x*i*i",
                   "x*i*i + 171*x"),
        "yes",
        "Witness requires difference of squares: i1=14, i2=5, because 14^2-5^2=171."
    )
    yield Case(
        "full_analysis_stress", "guesser_ap_residue_blocks_171_maybe",
        make_input("i", 1, 2147483647, 3, 1, 1,
                   "x*i*i",
                   "x*i*i + 171*x"),
        "maybe",
        "The standard witness 14,5 is not reachable when all induction values are 1 mod 3; x=0 still gives conflict."
    )
    yield Case(
        "full_analysis_stress", "zero_factor_kills_nonlinear_unknown_plus_one_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "0*x*i*i*i",
                   "1"),
        "no",
        "Zero factor must eliminate the nonlinear mixed term before any expensive or unsafe power evaluation."
    )
    yield Case(
        "full_analysis_stress", "single_iteration_large_power_no_unsigned_wrap",
        make_input("i", 65536, 65536, 1, 1, 1,
                   "i*i*i*i",
                   "0"),
        "no",
        "65536^4 is 2^64 mathematically, not 0; catches accidental unsigned-64 wraparound semantics."
    )
    yield Case(
        "full_analysis_stress", "zero_step_unknown_shift_maybe",
        make_input("i", 42, 42, 0, 1, 1,
                   "i",
                   "i + c"),
        "maybe",
        "With step=0 and a fixed induction value, unknown c=0 gives conflict while large c separates accesses."
    )
    yield Case(
        "full_analysis_stress", "max_size_boundary_overlap_yes",
        make_input("i", 0, 0, 1, 2147483647, 1,
                   "0",
                   "2147483646"),
        "yes",
        "The last byte of the max-size first access is touched by the second access."
    )


def gen_tl_full_analysis_stress(_: random.Random, __: int) -> Iterator[Case]:
    """Heavier stress cases for --include-tl.

    These cases target the slow paths near their intended budgets: n-scan,
    n^2 fallback, and guesser exhaustion. Keep them out of default runs.
    """
    yield Case(
        "tl_full_analysis_stress", "n_scan_max_ratio_sqrt2_no",
        make_input("i", 1, 781250, 1, 1, 1,
                   "2*i*i",
                   "4*i*i"),
        "no",
        "Near the n-scan budget for terms=2. Equality would require i1^2=2*i2^2 for positive integers."
    )
    yield Case(
        "tl_full_analysis_stress", "n_scan_square_plus_two_no",
        make_input("i", 0, 347221, 1, 1, 1,
                   "i*i",
                   "i*i + 2"),
        "no",
        "Near the n-scan budget for terms=3. Difference of two squares cannot be 2."
    )
    yield Case(
        "tl_full_analysis_stress", "n2_max_unknown_square_diff_two_maybe",
        make_input("i", 0, 1824, 1, 1, 1,
                   "x*i*i",
                   "x*i*i + 2*x"),
        "maybe",
        "Near the n^2 budget: x=0 gives conflict, x=1 has no square-difference-2 witness."
    )
    yield Case(
        "tl_full_analysis_stress", "n2_numeric_nonmonotonic_no",
        make_input("i", 0, 1094, 1, 1, 1,
                   "i*i - 1000*i",
                   "i*i - 1000*i + 2"),
        "no",
        "Non-monotonic numeric polynomial should fall to exact n^2; equation factors into same-parity factors and cannot equal 2."
    )
    yield Case(
        "tl_full_analysis_stress", "guesser_ratio_sqrt2_maybe",
        make_input("i", 1, 2147483647, 1, 1, 1,
                   "1000000*x*i*i",
                   "2000000*x*i*i"),
        "maybe",
        "For x=1 equality requires i1^2=2*i2^2, impossible for positive integers; x=0 gives conflict."
    )
    yield Case(
        "tl_full_analysis_stress", "guesser_many_unknown_coeffs_maybe",
        make_input("i", 1, 2147483647, 1, 1, 1,
                   "1000000*a*i*i + 3000000*b*i*i + 7000000*c*i*i + 13000000*d*i*i",
                   "2000000*a*i*i + 5000000*b*i*i + 11000000*c*i*i + 17000000*d*i*i"),
        "maybe",
        "Many independent unknown coefficients increase one-check cost; all-zero invariants give conflict, a=1 gives a sqrt(2) no-case."
    )
    common = " + ".join(f"{k}*A" for k in range(2, 92))
    yield Case(
        "tl_full_analysis_stress", "many_common_distractors_square_witness_50_yes",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   f"{common} + x*i*i",
                   f"{common} + x*i*i + 2500*x"),
        "yes",
        "Ninety common distractor coefficients should not hide the true witness i1=50,i2=0."
    )
    yield Case(
        "tl_full_analysis_stress", "descending_step_difference_of_squares_yes",
        make_input("i", 2147483645, 5, -3, 1, 1,
                   "x*i*i",
                   "x*i*i + 171*x"),
        "yes",
        "Descending AP still contains 14 and 5; witness 14^2-5^2=171."
    )




def gen_modular_residue_filter_hard(_: random.Random, __: int) -> Iterator[Case]:
    """Deterministic tests for small-modulus residue reasoning.

    These cases are valid official inputs and mostly target a dangerous pattern:
    returning "maybe" on large invariant-free nonlinear expressions just because
    exhaustive iteration is too expensive. A correct modular filter can prove
    several of them as "no" by checking residues modulo 4, 8, 9, 16, etc.
    """
    yield Case(
        "modular_residue_filter_hard",
        "huge_square_difference_two_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "i*i",
                   "i*i + 2"),
        "no",
        "Difference of two squares is never 2: modulo 4, square residues are only 0 or 1."
    )
    yield Case(
        "modular_residue_filter_hard",
        "huge_square_difference_two_after_common_invariant_cancel_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "A + x*y + i*i",
                   "A + y*x + i*i + 2"),
        "no",
        "The common invariant part cancels; the remaining square-difference-2 case is impossible modulo 4."
    )
    yield Case(
        "modular_residue_filter_hard",
        "huge_cube_difference_three_no",
        make_input("i", -2147483648, 2147483647, 1, 1, 1,
                   "i*i*i",
                   "i*i*i + 3"),
        "no",
        "Cubes modulo 9 are only 0, 1, and 8; a difference of two cubes can never be 3 modulo 9."
    )
    yield Case(
        "modular_residue_filter_hard",
        "huge_fourth_power_difference_two_no",
        make_input("i", -2147483648, 2147483647, 1, 1, 1,
                   "i*i*i*i",
                   "i*i*i*i + 2"),
        "no",
        "Fourth powers modulo 16 are only 0 or 1, so their difference cannot be 2."
    )
    yield Case(
        "modular_residue_filter_hard",
        "byte_window_turns_square_diff_two_into_yes",
        make_input("i", 0, 2147483647, 1, 3, 1,
                   "i*i",
                   "i*i + 2"),
        "yes",
        "Same iteration: the first 3-byte access [i^2..i^2+2] reaches the second address i^2+2."
    )
    yield Case(
        "modular_residue_filter_hard",
        "huge_even_square_plus_one_vs_even_square_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "2*i*i + 1",
                   "2*i*i"),
        "no",
        "Left address is always odd and right address is always even for unit-size accesses."
    )
    yield Case(
        "modular_residue_filter_hard",
        "nonzero_start_ap_square_difference_ten_no",
        make_input("i", 5, 2147483647, 3, 1, 1,
                   "i*i",
                   "i*i + 10"),
        "no",
        "All reachable induction values are 2 mod 3; square differences are 0 mod 3, but 10 is 1 mod 3."
    )
    yield Case(
        "modular_residue_filter_hard",
        "nonzero_start_ap_square_difference_171_yes",
        make_input("i", 5, 2147483647, 3, 1, 1,
                   "i*i",
                   "i*i + 171"),
        "yes",
        "Reachable witness exists: 14 and 5 are both 2 mod 3, and 14^2 - 5^2 = 171."
    )


def gen_unknown_residue_subgroup_hard(_: random.Random, __: int) -> Iterator[Case]:
    """Cases where unknown invariants remain, but residues still prove no.

    A weak solver often returns maybe as soon as it sees unknown variables. These
    tests check that impossible residue classes are still recognized soundly.
    """
    yield Case(
        "unknown_residue_subgroup_hard",
        "mixed_unknown_even_vs_odd_no",
        make_input("i", -1000000, 1000000, 1, 1, 1,
                   "2*x*i*i + 4*y*i + 6*A*B",
                   "2*c*i*i + 4*B*A + 1"),
        "no",
        "Every variable-dependent contribution to addr1-addr2 is even, but unit-size equality would require zero."
    )
    yield Case(
        "unknown_residue_subgroup_hard",
        "mixed_unknown_mod_six_plus_three_no",
        make_input("i", -2147483648, 2147483647, 1, 1, 1,
                   "6*x*i*i + 12*y*i + 18*A*B + 3",
                   "6*c*i*i + 12*d*i + 18*B*A"),
        "no",
        "The difference is always 3 modulo 6, so it cannot hit the unit-size zero interval."
    )
    yield Case(
        "unknown_residue_subgroup_hard",
        "mixed_unknown_mod_four_classes_no",
        make_input("i", -5000, 5000, 1, 1, 1,
                   "4*x*i*i + 4*y*i + 2",
                   "4*A*i*i + 4*B"),
        "no",
        "The first-minus-second difference is always 2 modulo 4; exact unit-size equality is impossible."
    )
    yield Case(
        "unknown_residue_subgroup_hard",
        "byte_window_makes_mod_four_class_maybe",
        make_input("i", 1, 1, 1, 3, 1,
                   "4*x*i*i",
                   "4*y*i*i + 2"),
        "maybe",
        "x=y gives overlap through the 3-byte first access, while far-apart x,y values are independent."
    )
    yield Case(
        "unknown_residue_subgroup_hard",
        "step_power_strengthens_unknown_gcd_no",
        make_input("i", 0, 2147483646, 2, 1, 1,
                   "x*i*i*i",
                   "x*i*i*i + 4"),
        "no",
        "For even i, i^3 is divisible by 8; the difference x*(i1^3-i2^3)-4 is always 4 mod 8, never 0."
    )
    yield Case(
        "unknown_residue_subgroup_hard",
        "step_power_reachable_unknown_shift_yes",
        make_input("i", 0, 2147483646, 2, 1, 1,
                   "x*i*i*i",
                   "x*i*i*i + 8*x"),
        "yes",
        "For every x choose i1=2,i2=0; 2^3-0^3=8, so the unknown-scaled shift is always matched."
    )


def gen_quadratic_special_solver_hard(_: random.Random, __: int) -> Iterator[Case]:
    """Difference-of-squares style tests for exact or modular nonlinear solvers."""
    yield Case(
        "quadratic_special_solver_hard",
        "large_square_witness_99_yes",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "i*i",
                   "i*i + 9801"),
        "yes",
        "Witness exists at i1=99,i2=0; a solver should not need a full scan of the huge range."
    )
    yield Case(
        "quadratic_special_solver_hard",
        "scaled_square_difference_eight_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "4*i*i",
                   "4*i*i + 8"),
        "no",
        "Would require a difference of two squares equal to 2, which is impossible."
    )
    yield Case(
        "quadratic_special_solver_hard",
        "scaled_square_difference_twelve_yes",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "4*i*i",
                   "4*i*i + 12"),
        "yes",
        "Witness exists: 2^2 - 1^2 = 3, so 4*(2^2-1^2)=12."
    )
    yield Case(
        "quadratic_special_solver_hard",
        "descending_ap_square_witness_yes",
        make_input("i", 2147483647, 0, -1, 1, 1,
                   "i*i",
                   "i*i + 9801"),
        "yes",
        "Descending huge range still contains 99 and 0; witness 99^2-0^2=9801."
    )
    yield Case(
        "quadratic_special_solver_hard",
        "descending_ap_square_diff_two_no",
        make_input("i", 2147483647, 0, -1, 1, 1,
                   "i*i",
                   "i*i + 2"),
        "no",
        "Same difference-of-squares modulo-4 impossibility, but with a negative induction step."
    )


def gen_zero_and_identity_structural_hard(_: random.Random, __: int) -> Iterator[Case]:
    """Structural yes/no cases that should be solved before expensive scans."""
    yield Case(
        "zero_identity_structural_hard",
        "huge_identical_cubic_with_common_unknown_yes",
        make_input("i", -2147483648, 2147483647, 1, 1, 1,
                   "A + x*y + i*i*i",
                   "y*x + A + i*i*i"),
        "yes",
        "Identical PSFs after commutative normalization must conflict on the same iteration, even over 2^32 values."
    )
    yield Case(
        "zero_identity_structural_hard",
        "huge_zero_cancellation_then_constant_no",
        make_input("i", -2147483648, 2147483647, 1, 1, 1,
                   "x*i*i - x*i*i + 0*y*i*i*i + 5",
                   "6"),
        "no",
        "All nonlinear unknown terms cancel or are killed by zero; only constants 5 and 6 remain."
    )
    yield Case(
        "zero_identity_structural_hard",
        "huge_same_iteration_byte_overlap_for_cubic_yes",
        make_input("i", -2147483648, 2147483647, 1, 8, 1,
                   "x*i*i*i + 100",
                   "x*i*i*i + 107"),
        "yes",
        "Same iteration: the first 8-byte access covers the second address for every invariant value."
    )

# ---------------------------------------------------------------------------
# Random exact-oracle and metamorphic generators
# ---------------------------------------------------------------------------

def random_loop(rng: random.Random, allow_negative_step: bool = True) -> Tuple[int, int, int]:
    if allow_negative_step and rng.random() < 0.25:
        right = rng.randint(-100, 100)
        left = rng.randint(right, 100)
        step = -rng.randint(1, 12)
        return left, right, step
    left = rng.randint(-100, 100)
    right = rng.randint(left, 100)
    step = rng.randint(1, 12)
    if rng.random() < 0.08:
        right = left
    return left, right, step


def random_induction_expr(rng: random.Random, var: str, max_terms: int = 5) -> Expr:
    terms: List[Tuple[Factor, ...]] = []
    term_count = rng.randint(1, max_terms)
    for _ in range(term_count):
        kind = rng.choice(["const", "linear", "linear", "square", "cube"])
        coef = rng.randint(-12, 12)
        if coef == 0:
            coef = rng.choice([-1, 1])
        if kind == "const":
            terms.append((rng.randint(-80, 80),))
        elif kind == "linear":
            terms.append((coef, var))
        elif kind == "square":
            terms.append((coef, var, var))
        else:
            # Keep cubic coefficients small enough for readable numbers.
            terms.append((rng.choice([-2, -1, 1, 2]), var, var, var))
    return Expr(tuple(terms))


def random_invariant_expr(rng: random.Random, exclude: str, max_terms: int = 4) -> Expr:
    names = [v for v in list("xyzabcABCQpq") if v != exclude]
    terms: List[Tuple[Factor, ...]] = []
    for _ in range(rng.randint(1, max_terms)):
        degree = rng.randint(1, 4)
        coef = rng.randint(-5, 5)
        if coef == 0:
            coef = rng.choice([-1, 1])
        factors: List[Factor] = [coef]
        for _ in range(degree):
            factors.append(rng.choice(names))
        terms.append(tuple(factors))
    return Expr(tuple(terms))


def small_assignment_space(variables: Sequence[str], radius: int) -> Iterator[Assignment]:
    variables = list(variables)
    values = list(range(-radius, radius + 1))
    if not variables:
        yield {}
        return

    def rec(index: int, current: Assignment) -> Iterator[Assignment]:
        if index == len(variables):
            yield dict(current)
            return
        name = variables[index]
        for value in values:
            current[name] = value
            yield from rec(index + 1, current)
        current.pop(name, None)

    yield from rec(0, {})


def has_conflict_for_assignment(left: int, right: int, step: int,
                                size1: int, size2: int,
                                induction_var: str,
                                psf1: Expr, psf2: Expr,
                                assignment: Assignment) -> bool:
    return exact_expr_expected(left, right, step, size1, size2,
                               induction_var, psf1, psf2,
                               fixed_assignment=assignment) == "yes"


def classify_small_world(left: int, right: int, step: int,
                         size1: int, size2: int,
                         induction_var: str,
                         psf1: Expr, psf2: Expr,
                         invariant_variables: Sequence[str],
                         radius: int) -> Tuple[bool, bool, Optional[Assignment], Optional[Assignment]]:
    saw_yes = False
    saw_no = False
    yes_assignment: Optional[Assignment] = None
    no_assignment: Optional[Assignment] = None
    for assignment in small_assignment_space(invariant_variables, radius):
        conflict = has_conflict_for_assignment(left, right, step, size1, size2,
                                               induction_var, psf1, psf2, assignment)
        if conflict:
            saw_yes = True
            if yes_assignment is None:
                yes_assignment = dict(assignment)
        else:
            saw_no = True
            if no_assignment is None:
                no_assignment = dict(assignment)
        if saw_yes and saw_no:
            break
    return saw_yes, saw_no, yes_assignment, no_assignment


def random_small_mixed_expr(rng: random.Random, induction_var: str,
                            invariant_names: Sequence[str], max_terms: int = 4) -> Expr:
    terms: List[Tuple[Factor, ...]] = []
    for _ in range(rng.randint(1, max_terms)):
        coef = rng.randint(-4, 4)
        if coef == 0:
            coef = rng.choice([-1, 1])
        factors: List[Factor] = [coef]
        shape = rng.choice([
            "const", "i", "i2", "x", "xy", "xi", "xii", "xyi", "x2", "x2i"
        ])
        if shape == "const":
            factors = [rng.randint(-6, 6)]
        elif shape == "i":
            factors.append(induction_var)
        elif shape == "i2":
            factors.extend([induction_var, induction_var])
        elif shape == "x":
            factors.append(rng.choice(invariant_names))
        elif shape == "xy":
            factors.extend([rng.choice(invariant_names), rng.choice(invariant_names)])
        elif shape == "xi":
            factors.extend([rng.choice(invariant_names), induction_var])
        elif shape == "xii":
            factors.extend([rng.choice(invariant_names), induction_var, induction_var])
        elif shape == "xyi":
            factors.extend([rng.choice(invariant_names), rng.choice(invariant_names), induction_var])
        elif shape == "x2":
            v = rng.choice(invariant_names)
            factors.extend([v, v])
        elif shape == "x2i":
            v = rng.choice(invariant_names)
            factors.extend([v, v, induction_var])
        terms.append(tuple(factors))
    return Expr(tuple(terms))


def gen_exhaustive_affine_small(rng: random.Random, count: int) -> Iterator[Case]:
    loops = [
        (-3, 3, 1), (-3, 3, 2), (-3, 3, 3),
        (3, -3, -1), (3, -3, -2), (0, 0, 1),
        (-2, 5, 2), (5, -2, -3), (-100, 100, 25),
    ]
    constants = list(range(-5, 6))
    coefs = list(range(-6, 7))
    produced = 0
    attempts = 0
    # Randomized exhaustive-style sweep over a compact complete domain. It is
    # intentionally systematic in value ranges but capped by count for speed.
    while produced < count and attempts < count * 30:
        attempts += 1
        left, right, step = rng.choice(loops)
        size1 = rng.randint(1, 6)
        size2 = rng.randint(1, 6)
        c1 = rng.choice(constants)
        c2 = rng.choice(constants)
        k1 = rng.choice(coefs)
        k2 = rng.choice(coefs)
        psf1 = affine_expr("i", c1, k1)
        psf2 = affine_expr("i", c2, k2)
        expected = exact_expr_expected(left, right, step, size1, size2, "i", psf1, psf2)
        produced += 1
        yield Case(
            "exhaustive_affine_small", f"affine_small_{produced:05d}",
            make_input("i", left, right, step, size1, size2,
                       psf1.render(rng, "mixed"), psf2.render(rng, "mixed")),
            expected,
            "Systematic small-domain affine case with exact pair-of-iterations oracle."
        )


def gen_exhaustive_polynomial_small(rng: random.Random, count: int) -> Iterator[Case]:
    loops = [(-3, 3, 1), (-3, 3, 2), (3, -3, -1), (0, 4, 1), (-4, 0, 1), (0, 0, 1)]
    produced = 0
    while produced < count:
        left, right, step = rng.choice(loops)
        size1 = rng.randint(1, 5)
        size2 = rng.randint(1, 5)
        # Dense polynomial in i up to degree 4 with small coefficients.
        def poly() -> Expr:
            terms: List[Tuple[Factor, ...]] = []
            for degree in range(0, 5):
                coef = rng.randint(-3, 3)
                if coef == 0:
                    continue
                if degree == 0:
                    terms.append((coef,))
                else:
                    terms.append(tuple([coef] + ["i"] * degree))
            if not terms:
                terms.append((0,))
            return Expr(tuple(terms))
        psf1 = poly()
        psf2 = poly()
        expected = exact_expr_expected(left, right, step, size1, size2, "i", psf1, psf2)
        produced += 1
        yield Case(
            "exhaustive_polynomial_small", f"poly_small_{produced:05d}",
            make_input("i", left, right, step, size1, size2,
                       psf1.render(rng, "mixed"), psf2.render(rng, "mixed")),
            expected,
            "Small polynomial induction-only case with exact exhaustive oracle over all iteration pairs."
        )


def gen_small_world_invariant_maybe(rng: random.Random, count: int) -> Iterator[Case]:
    produced = 0
    attempts = 0
    invariant_names = ["x", "y", "A"]
    while produced < count and attempts < count * 250:
        attempts += 1
        var = "i"
        left, right, step = rng.choice([(-2, 2, 1), (0, 2, 1), (0, 3, 1), (-3, 3, 2)])
        size1 = rng.randint(1, 3)
        size2 = rng.randint(1, 3)
        psf1 = random_small_mixed_expr(rng, var, invariant_names, max_terms=4)
        psf2 = random_small_mixed_expr(rng, var, invariant_names, max_terms=4)
        used_vars = sorted((psf1.variables() | psf2.variables()) - {var})
        if not used_vars or len(used_vars) > 3:
            continue
        saw_yes, saw_no, yes_asg, no_asg = classify_small_world(
            left, right, step, size1, size2, var, psf1, psf2, used_vars, radius=2
        )
        if not (saw_yes and saw_no):
            continue
        produced += 1
        yield Case(
            "small_world_invariant_maybe", f"small_maybe_{produced:05d}",
            make_input(var, left, right, step, size1, size2,
                       psf1.render(rng, "mixed"), psf2.render(rng, "mixed")),
            "maybe",
            f"Finite search found both outcomes: yes assignment {yes_asg}, no assignment {no_asg}; both are valid int32 witnesses."
        )


def gen_random_modular_no(rng: random.Random, count: int) -> Iterator[Case]:
    vars_pool = ["x", "y", "A", "B", "c"]
    produced = 0
    while produced < count:
        var = "i"
        left, right, step = random_loop(rng, allow_negative_step=True)
        modulus = rng.choice([2, 3, 4, 5, 6, 8])
        r1 = rng.randrange(modulus)
        r2 = rng.randrange(modulus)
        if r1 == r2:
            r2 = (r2 + 1) % modulus

        def multiple_of_mod_expr(max_terms: int) -> Expr:
            terms: List[Tuple[Factor, ...]] = []
            for _ in range(rng.randint(1, max_terms)):
                coef = modulus * rng.randint(-4, 4)
                if coef == 0:
                    coef = modulus
                factors: List[Factor] = [coef]
                shape = rng.choice(["x", "xi", "xy", "i", "i2", "const"])
                if shape == "x":
                    factors.append(rng.choice(vars_pool))
                elif shape == "xi":
                    factors.extend([rng.choice(vars_pool), var])
                elif shape == "xy":
                    factors.extend([rng.choice(vars_pool), rng.choice(vars_pool)])
                elif shape == "i":
                    factors.append(var)
                elif shape == "i2":
                    factors.extend([var, var])
                elif shape == "const":
                    factors = [coef]
                terms.append(tuple(factors))
            return Expr(tuple(terms))

        psf1 = multiple_of_mod_expr(4) + const_expr(r1)
        psf2 = multiple_of_mod_expr(4) + const_expr(r2)
        produced += 1
        yield Case(
            "random_modular_no", f"modular_no_{produced:05d}",
            make_input(var, left, right, step, 1, 1,
                       psf1.render(rng, "mixed"), psf2.render(rng, "mixed")),
            "no",
            f"All variable-dependent terms are multiples of {modulus}, but residues {r1} and {r2} differ; unit-size equality is impossible."
        )


def gen_random_exact(rng: random.Random, count: int) -> Iterator[Case]:
    for idx in range(count):
        var = rng.choice(list("ijkmnI"))
        left, right, step = random_loop(rng, allow_negative_step=True)
        size1 = rng.randint(1, 16)
        size2 = rng.randint(1, 16)
        psf1 = random_induction_expr(rng, var, max_terms=5)
        psf2 = random_induction_expr(rng, var, max_terms=5)
        expected = exact_expr_expected(left, right, step, size1, size2, var, psf1, psf2)
        yield Case(
            "random_exact", f"exact_{idx:05d}",
            make_input(var, left, right, step, size1, size2,
                       psf1.render(rng, "mixed"), psf2.render(rng, "mixed")),
            expected,
            "Random invariant-free PSFs, including nonlinear induction terms; expected by exhaustive pair oracle."
        )


def gen_random_linear_dense(rng: random.Random, count: int) -> Iterator[Case]:
    for idx in range(count):
        var = rng.choice(list("ijkmn"))
        left, right, step = random_loop(rng, allow_negative_step=True)
        size1 = rng.randint(1, 24)
        size2 = rng.randint(1, 24)
        c1 = rng.randint(-200, 200)
        c2 = rng.randint(-200, 200)
        k1 = rng.randint(-30, 30)
        k2 = rng.randint(-30, 30)
        psf1 = affine_expr(var, c1, k1)
        psf2 = affine_expr(var, c2, k2)
        expected = exact_expr_expected(left, right, step, size1, size2, var, psf1, psf2)
        yield Case(
            "random_linear_dense", f"linear_{idx:05d}",
            make_input(var, left, right, step, size1, size2,
                       psf1.render(rng, "mixed"), psf2.render(rng, "mixed")),
            expected,
            "Random affine invariant-free case; catches step/gcd/overlap mistakes."
        )


def gen_random_common_invariant(rng: random.Random, count: int) -> Iterator[Case]:
    for idx in range(count):
        var = rng.choice(list("ijk"))
        left, right, step = random_loop(rng, allow_negative_step=True)
        size1 = rng.randint(1, 12)
        size2 = rng.randint(1, 12)
        core1 = random_induction_expr(rng, var, max_terms=4)
        core2 = random_induction_expr(rng, var, max_terms=4)
        common = random_invariant_expr(rng, exclude=var, max_terms=5)
        psf1 = common + core1
        psf2 = common + core2
        expected = exact_expr_expected(left, right, step, size1, size2, var, core1, core2)
        yield Case(
            "random_common_invariant", f"common_{idx:05d}",
            make_input(var, left, right, step, size1, size2,
                       psf1.render(rng, "mixed"), psf2.render(rng, "mixed")),
            expected,
            "Unknown invariant polynomial is identical on both sides and must cancel before exact induction analysis."
        )


def gen_random_equivalent(rng: random.Random, count: int) -> Iterator[Case]:
    for idx in range(count):
        var = rng.choice(list("ijk"))
        left, right, step = random_loop(rng, allow_negative_step=True)
        size1 = rng.randint(1, 8)
        size2 = rng.randint(1, 8)
        base = random_induction_expr(rng, var, max_terms=3) + random_invariant_expr(rng, exclude=var, max_terms=3)
        # Add terms that are algebraically zero, but not syntactically trivial.
        zero_noise = Expr(((1, "x"), (-1, "x"), (2, "y", "z"), (-2, "z", "y")))
        psf1 = base + zero_noise
        psf2 = base
        yield Case(
            "random_equivalent", f"equiv_{idx:05d}",
            make_input(var, left, right, step, size1, size2,
                       psf1.render(rng, "mixed"), psf2.render(rng, "mixed")),
            "yes",
            "Algebraically equivalent PSFs with invariant cancellation and product commutativity must conflict on same iteration."
        )


def gen_random_maybe(rng: random.Random, count: int) -> Iterator[Case]:
    # Constructive maybe: with unknown u=0 there is a conflict, with u=1_000_000
    # and small core coefficients there is no conflict.
    for idx in range(count):
        var = rng.choice(list("ijk"))
        left, right, step = random_loop(rng, allow_negative_step=True)
        size1 = rng.randint(1, 8)
        size2 = rng.randint(1, 8)
        c = rng.randint(-50, 50)
        k = rng.randint(-5, 5)
        core = affine_expr(var, c, k)
        common = random_invariant_expr(rng, exclude=var, max_terms=2)
        unknown = rng.choice(["u", "Q", "z"])
        psf1 = common + core
        psf2 = common + core + expr((1, unknown))
        yield Case(
            "random_maybe", f"maybe_{idx:05d}",
            make_input(var, left, right, step, size1, size2,
                       psf1.render(rng, "mixed"), psf2.render(rng, "mixed")),
            "maybe",
            "Constructive maybe: unknown=0 gives yes; unknown=1000000 gives no for these small loop bounds/coefs."
        )


def gen_random_near_overlap(rng: random.Random, count: int) -> Iterator[Case]:
    # Target exact boundary values around [1-size1, size2-1].
    for idx in range(count):
        var = "i"
        left, right, step = random_loop(rng, allow_negative_step=True)
        size1 = rng.randint(1, 32)
        size2 = rng.randint(1, 32)
        values = iter_values(left, right, step)
        if not values:
            continue
        v1 = rng.choice(values)
        v2 = rng.choice(values)
        k1 = rng.randint(-10, 10) or 1
        k2 = rng.randint(-10, 10) or -1
        base_diff = k1 * v1 - k2 * v2
        boundary = rng.choice([1 - size1 - 1, 1 - size1, size2 - 1, size2])
        # Need c1-c2 + base_diff = boundary. Let c2=0.
        c1 = boundary - base_diff
        psf1 = affine_expr(var, c1, k1)
        psf2 = affine_expr(var, 0, k2)
        expected = exact_expr_expected(left, right, step, size1, size2, var, psf1, psf2)
        yield Case(
            "random_near_overlap", f"near_{idx:05d}",
            make_input(var, left, right, step, size1, size2,
                       psf1.render(rng, "mixed"), psf2.render(rng, "mixed")),
            expected,
            "Random case aimed at exact overlap interval boundaries."
        )


def gen_submission_blockers(_: random.Random, __: int) -> Iterator[Case]:
    # These are small syntactically, but they expose the most dangerous
    # fake-maybe pattern: returning maybe only because the solver refused to
    # reason about many induction values. Under the task semantics, maybe is
    # reserved for genuine dependence on unknown invariant values.
    yield Case(
        "submission_blockers", "large_unknown_scaled_same_expression_yes",
        make_input("i", 0, 5000, 1, 1, 1, "x*i", "x*i"),
        "yes",
        "For every x, choose the same iteration; identical mixed terms must conflict, even for >2000 induction values."
    )
    yield Case(
        "submission_blockers", "large_unknown_scaled_square_reachable_yes",
        make_input("i", 0, 5000, 1, 1, 1, "x*i*i", "x*i*i + x"),
        "yes",
        "For every x, choose i1=1 and i2=0; the square difference is exactly 1."
    )
    yield Case(
        "submission_blockers", "large_unknown_scaled_even_odd_no",
        make_input("i", 0, 5000, 1, 1, 1, "2*x*i", "2*x*i + 1"),
        "no",
        "The difference 2*x*(i1-i2)-1 is always odd, so unit-size equality is impossible."
    )
    yield Case(
        "submission_blockers", "large_same_iteration_overlap_for_all_unknowns_yes",
        make_input("i", 0, 5000, 1, 4, 1, "x*i", "x*i + 3"),
        "yes",
        "For the same iteration, the first 4-byte access always covers the second address."
    )



def gen_nearest_induction_witness(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "nearest_induction_witness",
        "nonzero_start_same_mixed_expression_yes",
        make_input("i", 5, 20, 3, 1, 1,
                   "x*i",
                   "x*i"),
        "yes",
        "Same mixed expression must conflict. Catches nearest-value bugs when start is not congruent to 0 modulo step."
    )
    yield Case(
        "nearest_induction_witness",
        "nonzero_start_reachable_shift_yes",
        make_input("i", 5, 20, 3, 1, 1,
                   "x*i",
                   "x*i + 3*x"),
        "yes",
        "For every x choose i1=i2+3, for example i1=8,i2=5. Catches arithmetic-progression residue handling."
    )
    yield Case(
        "nearest_induction_witness",
        "nonzero_start_unreachable_shift_maybe",
        make_input("i", 5, 20, 3, 1, 1,
                   "x*i",
                   "x*i + x"),
        "maybe",
        "x=0 gives conflict, but x=1 would require i1-i2=1, impossible in this arithmetic progression."
    )
    yield Case(
        "nearest_induction_witness",
        "negative_step_same_mixed_expression_yes",
        make_input("i", 20, 5, -3, 1, 1,
                   "x*i",
                   "x*i"),
        "yes",
        "Same expression must conflict also for descending induction values."
    )
    yield Case(
        "nearest_induction_witness",
        "negative_step_reachable_shift_yes",
        make_input("i", 20, 5, -3, 1, 1,
                   "x*i",
                   "x*i + 3*x"),
        "yes",
        "The value set is still {5,8,11,14,17,20}; reachable difference 3 must be handled for negative step."
    )


def gen_witness_candidate_quality(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "witness_candidate_quality",
        "coefficient_five_but_witness_needs_zero_and_one_yes",
        make_input("i", 0, 5000, 1, 1, 1,
                   "5*x*i",
                   "5*x*i + 5*x"),
        "yes",
        "For every x choose i1=1,i2=0. Coefficients are 5, so coefficient-only guessing may miss the witness."
    )
    yield Case(
        "witness_candidate_quality",
        "square_coefficient_seven_witness_needs_one_zero_yes",
        make_input("i", 0, 5000, 1, 1, 1,
                   "7*x*i*i",
                   "7*x*i*i + 7*x"),
        "yes",
        "For every x choose i1=1,i2=0. Tests that small induction values are always probed."
    )
    yield Case(
        "witness_candidate_quality",
        "square_witness_needs_five_zero_yes",
        make_input("i", 0, 5000, 1, 1, 1,
                   "x*i*i",
                   "x*i*i + 25*x"),
        "yes",
        "For every x choose i1=5,i2=0. Requires probing more than just 0 and 1."
    )
    yield Case(
        "witness_candidate_quality",
        "square_unreachable_difference_maybe",
        make_input("i", 0, 5000, 1, 1, 1,
                   "x*i*i",
                   "x*i*i + 10*x"),
        "maybe",
        "x=0 gives conflict, but x=1 asks for square difference 10, impossible over integer induction values."
    )


def gen_global_gcd_no_hard(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "global_gcd_no_hard",
        "nonzero_start_even_odd_mixed_no",
        make_input("i", 5, 5000, 3, 1, 1,
                   "2*x*i",
                   "2*x*i + 1"),
        "no",
        "2*x*(i1-i2)-1 is always odd; nonzero start and step 3 must not break gcd reasoning."
    )
    yield Case(
        "global_gcd_no_hard",
        "negative_step_even_odd_mixed_no",
        make_input("i", 5000, 5, -3, 1, 1,
                   "2*x*i",
                   "2*x*i + 1"),
        "no",
        "Same parity proof, but with descending induction."
    )
    yield Case(
        "global_gcd_no_hard",
        "mixed_polynomial_all_even_vs_odd_no",
        make_input("i", -100, 100, 1, 1, 1,
                   "2*x*i + 4*y*i*i + 6*A*B",
                   "2*c*i + 4*B*A + 1"),
        "no",
        "Every variable-dependent part is even; unit-size equality against odd shift is impossible."
    )
    yield Case(
        "global_gcd_no_hard",
        "mod_four_mixed_classes_no",
        make_input("i", -100, 100, 1, 1, 1,
                   "4*x*i + 4*y + 2",
                   "4*A*i + 4*B"),
        "no",
        "Left-minus-right is always 2 modulo 4, so zero is impossible."
    )


def gen_solver_order_blockers(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "solver_order_blockers",
        "large_mixed_witness_before_fallback_yes",
        make_input("i", 0, 1000000, 1, 1, 1,
                   "x*i*i",
                   "x*i*i + x"),
        "yes",
        "Must be solved by witness search before any artificial n^2 limit returns maybe."
    )
    yield Case(
        "solver_order_blockers",
        "large_mixed_same_expression_before_fallback_yes",
        make_input("i", 0, 1000000, 1, 1, 1,
                   "x*i + y*i*i + 7",
                   "x*i + y*i*i + 7"),
        "yes",
        "Identical mixed nonlinear PSFs must be yes, not maybe due to fallback limit."
    )
    yield Case(
        "solver_order_blockers",
        "large_same_iteration_byte_overlap_yes",
        make_input("i", 0, 1000000, 1, 4, 1,
                   "x*i*i + 100",
                   "x*i*i + 103"),
        "yes",
        "Same iteration always overlaps by byte range; unknown mixed nonlinear part cancels."
    )

def gen_zero_step_official(_: random.Random, __: int) -> Iterator[Case]:
    # Based on the clarification that step=0 is finite for this task.  To avoid
    # over-encoding an ambiguous wrong-direction convention, official cases here
    # use start==end, so the effective induction set is unambiguously {start}.
    yield Case(
        "zero_step", "zero_step_single_value_yes",
        make_input("i", 7, 7, 0, 1, 1, "i", "7"),
        "yes",
        "step=0 with start==end has one effective induction value: 7."
    )
    yield Case(
        "zero_step", "zero_step_single_value_no",
        make_input("i", 7, 7, 0, 1, 1, "i", "8"),
        "no",
        "The only effective induction value is 7; unit-size address 8 is not touched."
    )
    yield Case(
        "zero_step", "zero_step_common_unknown_cancels_yes",
        make_input("i", 7, 7, 0, 1, 1, "x + i", "x + 7"),
        "yes",
        "Unknown invariant x cancels; the fixed induction value proves equality."
    )
    yield Case(
        "zero_step", "zero_step_unknown_shift_maybe",
        make_input("i", 7, 7, 0, 1, 1, "i", "i + c"),
        "maybe",
        "c=0 gives conflict, while a large c separates the unit-size accesses."
    )
    yield Case(
        "zero_step", "zero_step_parity_no",
        make_input("i", 7, 7, 0, 1, 1, "2*x", "2*y + 1"),
        "no",
        "Even and odd residue classes cannot intersect, even when the induction value is fixed."
    )



def gen_n2_and_solver_contract_edges(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "n2_solver_contract_edges",
        "large_unknown_scaled_unreachable_delta_maybe",
        make_input("i", 0, 5000, 3, 1, 1,
                   "x*i",
                   "x*i + 2*x"),
        "maybe",
        "Regression for solver success/result separation: n^2 is above its exact limit. x=0 gives a conflict, but x=1 would require i1-i2=2, impossible when all reached values are multiples of 3."
    )
    yield Case(
        "n2_solver_contract_edges",
        "n2_exact_limit_square_witness_yes",
        make_input("i", 0, 1999, 1, 1, 1,
                   "x*i*i",
                   "x*i*i + x"),
        "yes",
        "Exactly 2000 effective values: the exact n^2 fallback is still allowed, and the witness i1=1,i2=0 proves yes."
    )
    yield Case(
        "n2_solver_contract_edges",
        "n2_over_limit_square_witness_yes",
        make_input("i", 0, 2000, 1, 1, 1,
                   "x*i*i",
                   "x*i*i + x"),
        "yes",
        "2001 effective values: exact n^2 fallback must not be required; witness search should still prove yes."
    )
    yield Case(
        "n2_solver_contract_edges",
        "n2_over_limit_even_odd_no",
        make_input("i", 0, 2000, 1, 1, 1,
                   "2*x*i*i",
                   "2*x*i*i + 1"),
        "no",
        "2001 effective values: every variable-dependent part is even, so unit-size equality against +1 is impossible without n^2."
    )


def gen_guess_boundary_edges(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "guess_boundary_edges",
        "guess_large_linear_delta_yes",
        make_input("i", 0, 5000, 1, 1, 1,
                   "x*i",
                   "x*i + 3999*x"),
        "yes",
        "Witness requires a large but explicit delta: i1=3999,i2=0. This catches guessers that only probe {-1,0,1}."
    )
    yield Case(
        "guess_boundary_edges",
        "guess_large_square_delta_yes",
        make_input("i", 0, 5000, 1, 1, 1,
                   "x*i*i",
                   "x*i*i + 1024*x"),
        "yes",
        "Witness requires i1=32,i2=0. This checks whether coefficient-derived candidates reach square witnesses."
    )
    yield Case(
        "guess_boundary_edges",
        "guess_nonzero_start_reachable_big_delta_yes",
        make_input("i", 5, 20000, 3, 1, 1,
                   "x*i",
                   "x*i + 3999*x"),
        "yes",
        "AP start is not zero and step is 3; delta 3999 is reachable, e.g. i1=4004,i2=5."
    )
    yield Case(
        "guess_boundary_edges",
        "guess_negative_step_reachable_big_delta_yes",
        make_input("i", 20000, 5, -3, 1, 1,
                   "x*i",
                   "x*i + 3999*x"),
        "yes",
        "Same value set as ascending by 3, but descending. A nearest-value helper must handle negative step."
    )
    distractors = " + ".join(f"{k}*A" for k in range(2, 52))
    yield Case(
        "guess_boundary_edges",
        "guess_many_coefficients_one_real_witness_yes",
        make_input("i", 0, 5000, 1, 1, 1,
                   f"{distractors} + x*i*i",
                   f"{distractors} + x*i*i + 1024*x"),
        "yes",
        "Many coefficient distractors should not hide the real witness i1=32,i2=0."
    )


def gen_empty_and_zero_psf_edges(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "empty_zero_psf_edges",
        "zero_vs_zero_huge_range_yes",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "0",
                   "0"),
        "yes",
        "Both PSFs simplify to an empty term list; the solver must not divide by zero in guess or rely on non-empty lists."
    )
    yield Case(
        "empty_zero_psf_edges",
        "cancel_to_zero_vs_one_huge_range_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "x - x",
                   "1"),
        "no",
        "The first PSF simplifies to 0; unit-size addresses 0 and 1 are independent for all iterations."
    )
    yield Case(
        "empty_zero_psf_edges",
        "zero_factor_kills_nonlinear_unknown_yes",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "0*x*i*i*i",
                   "0"),
        "yes",
        "A zero factor must eliminate a nonlinear mixed term before any expensive or unsafe power evaluation."
    )
    yield Case(
        "empty_zero_psf_edges",
        "zero_factor_kills_nonlinear_unknown_plus_one_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "0*x*i*i*i",
                   "1"),
        "no",
        "After zero-factor simplification the addresses are exactly 0 and 1."
    )


def gen_monotonic_threshold_edges(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "monotonic_threshold_edges",
        "four_million_identity_yes",
        make_input("i", 0, 3999999, 1, 1, 1,
                   "i",
                   "i"),
        "yes",
        "Exactly 4,000,000 effective values: must be handled quickly, not by quadratic fallback."
    )
    yield Case(
        "monotonic_threshold_edges",
        "four_million_plus_one_identity_yes",
        make_input("i", 0, 4000000, 1, 1, 1,
                   "i",
                   "i"),
        "yes",
        "Just above the 4e6 monotonic limit: affine/range reasoning must still return yes, not maybe/TL."
    )
    yield Case(
        "monotonic_threshold_edges",
        "four_million_even_step_parity_no",
        make_input("i", 0, 7999998, 2, 1, 1,
                   "i",
                   "i + 1"),
        "no",
        "4,000,000 even induction values; unit-size equality with odd offset is impossible."
    )
    yield Case(
        "monotonic_threshold_edges",
        "four_million_plus_one_even_step_parity_no",
        make_input("i", 0, 8000000, 2, 1, 1,
                   "i",
                   "i + 1"),
        "no",
        "4,000,001 even induction values; should still be solved by modular/affine reasoning, not full scanning."
    )


def make_common_distractors(count: int, variable: str = "A", first_coef: int = 2) -> str:
    return " + ".join(f"{first_coef + k}*{variable}" for k in range(count))


def gen_tl_guess_adversarial(_: random.Random, __: int) -> Iterator[Case]:
    # These cases are intentionally valid official inputs, but they are shaped to
    # punish an overly broad or badly budgeted witness search. The correct result
    # should be obtained by deterministic witness candidates and/or structural
    # gcd proofs, not by scanning the whole induction space.
    yield Case(
        "tl_guess_adversarial",
        "square_witness_64_huge_range_yes",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "x*i*i",
                   "x*i*i + 4096*x"),
        "yes",
        "Witness is i1=64,i2=0. This catches guessers that only test tiny induction values."
    )
    yield Case(
        "tl_guess_adversarial",
        "square_witness_nonzero_start_step_three_yes",
        make_input("i", 5, 2147483647, 3, 1, 1,
                   "x*i*i",
                   "x*i*i + 171*x"),
        "yes",
        "Witness is i1=14,i2=5 because 14^2-5^2=171; tests AP-aware nearest candidate logic."
    )
    yield Case(
        "tl_guess_adversarial",
        "square_witness_descending_step_three_yes",
        make_input("i", 2147483645, 5, -3, 1, 1,
                   "x*i*i",
                   "x*i*i + 171*x"),
        "yes",
        "Same reachable values as the ascending AP modulo 3, but descending; witness i1=14,i2=5."
    )

    distractors = make_common_distractors(90, "A", 2)
    yield Case(
        "tl_guess_adversarial",
        "many_common_distractors_square_witness_50_yes",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   f"{distractors} + x*i*i",
                   f"{distractors} + x*i*i + 2500*x"),
        "yes",
        "Ninety common distractor terms plus a true witness i1=50,i2=0; guess must stay budgeted and not miss the useful coefficient."
    )

    even_terms = " + ".join(f"{2 * (k + 1)}*x*i*i" for k in range(95))
    yield Case(
        "tl_guess_adversarial",
        "many_even_nonlinear_terms_plus_one_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   even_terms,
                   even_terms + " + 1"),
        "no",
        "All variable-dependent terms are even; unit-size equality against +1 is impossible. This should be a gcd no-case, not guess/TL."
    )


def gen_tl_nonlinear_gcd_hard(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "tl_nonlinear_gcd_hard",
        "huge_square_even_odd_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "2*x*i*i",
                   "2*x*i*i + 1"),
        "no",
        "For all i1,i2,x, the difference is 2*x*(i1^2-i2^2)-1, always odd; zero is impossible."
    )
    yield Case(
        "tl_nonlinear_gcd_hard",
        "huge_mixed_all_multiples_of_six_no",
        make_input("i", -2147483648, 2147483647, 1, 1, 1,
                   "6*x*i*i + 12*y*i + 18*A*B + 3",
                   "6*c*i*i + 12*d*i + 18*B*A"),
        "no",
        "Left-minus-right is always 3 modulo 6, so it can never hit the unit-size zero interval."
    )
    yield Case(
        "tl_nonlinear_gcd_hard",
        "huge_mod_four_interval_still_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "4*x*i*i + 4*y*i + 2",
                   "4*A*i*i + 4*B"),
        "no",
        "The difference is always 2 modulo 4; unit-size equality requires 0."
    )
    yield Case(
        "tl_nonlinear_gcd_hard",
        "same_shape_size_overlap_turns_gcd_no_into_yes",
        make_input("i", 0, 2147483647, 1, 3, 1,
                   "4*x*i*i",
                   "4*x*i*i + 2"),
        "yes",
        "Same iteration overlaps through the 3-byte first access; gcd-only no logic must respect the byte interval."
    )


def gen_tl_monotonic_scan_adversarial(_: random.Random, __: int) -> Iterator[Case]:
    # These are deliberately simple semantically but bad for code that calls a
    # full monotonicity scan over millions of values before recognizing identity,
    # parity, or a trivial witness.
    yield Case(
        "tl_monotonic_scan_adversarial",
        "four_million_quadratic_identity_yes",
        make_input("i", 0, 3999999, 1, 1, 1,
                   "i*i",
                   "i*i"),
        "yes",
        "Exactly 4,000,000 effective values; identical nonlinear numeric PSFs must not require a multi-million monotonic scan."
    )
    yield Case(
        "tl_monotonic_scan_adversarial",
        "four_million_plus_one_quadratic_identity_yes",
        make_input("i", 0, 4000000, 1, 1, 1,
                   "i*i",
                   "i*i"),
        "yes",
        "Just above the 4e6 threshold; identity should be handled structurally, not by returning maybe."
    )
    yield Case(
        "tl_monotonic_scan_adversarial",
        "four_million_quadratic_parity_no",
        make_input("i", 0, 3999999, 1, 1, 1,
                   "2*i*i",
                   "2*i*i + 1"),
        "no",
        "Pure numeric nonlinear parity no-case at the 4e6 boundary; should be structural or modular, not a slow scan."
    )
    yield Case(
        "tl_monotonic_scan_adversarial",
        "large_quadratic_far_range_disjoint_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   "2*i*i + 1",
                   "2*i*i"),
        "no",
        "Parity proves no for all pairs: 2*i1^2+1 can never equal 2*i2^2 for unit-size accesses."
    )


def gen_tl_psf_max_valid_adversarial(_: random.Random, __: int) -> Iterator[Case]:
    vars_cycle = ["x", "y", "A", "B", "c", "d", "E", "F", "G", "H"]

    # 99 common terms + one real mixed nonlinear witness term = exactly 100 terms.
    common_terms: List[str] = []
    for t in range(98):
        coef = (t % 17) + 2
        factors = [str(coef)]
        for j in range(8):
            factors.append(vars_cycle[(t + j) % len(vars_cycle)])
        common_terms.append("*".join(factors))
    common = " + ".join(common_terms)

    yield Case(
        "tl_psf_max_valid_adversarial",
        "hundred_terms_common_plus_square_witness_yes",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   f"{common} + x*i*i",
                   f"{common} + x*i*i + 4096*x"),
        "yes",
        "Up to 100 terms per PSF; common heavy part cancels and witness i1=64,i2=0 proves yes."
    )

    even_common = " + ".join(f"{2 * (t + 1)}*{vars_cycle[t % len(vars_cycle)]}*i*i" for t in range(99))
    yield Case(
        "tl_psf_max_valid_adversarial",
        "hundred_even_mixed_terms_plus_one_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   even_common,
                   even_common + " + 1"),
        "no",
        "Exactly 100 terms with nonlinear mixed even coefficients; global residue reasoning should prove no quickly."
    )


def gen_risky_ub_sanitizer(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "risky_ub_sanitizer",
        "int128_power_overflow_identity_single_iteration",
        make_input("i", 2147483647, 2147483647, 1, 1, 1,
                   "i*i*i*i*i*i*i*i",
                   "i*i*i*i*i*i*i*i"),
        "yes",
        "Risky sanitizer-only case: mathematically identical, but unsafe exact __int128 exponentiation may overflow before cancellation."
    )
    yield Case(
        "risky_ub_sanitizer",
        "int128_power_overflow_zero_factor_should_cancel",
        make_input("i", 2147483647, 2147483647, 1, 1, 1,
                   "0*i*i*i*i*i*i*i*i",
                   "0"),
        "yes",
        "Risky sanitizer-only case: zero factor should avoid/neutralize huge-power evaluation."
    )
    yield Case(
        "risky_ub_sanitizer",
        "sqrt_i64_large_guard_shape",
        make_input("i", 0, 5000, 1, 1, 1,
                   "2147483647*x*i*i",
                   "2147483647*x*i*i + 2147483647*x"),
        "yes",
        "Risky sanitizer-oriented guess case with large coefficients; catches signed intermediate overflows in witness generation."
    )

def gen_risky_contract(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "risky_contract", "wrong_direction_empty_loop",
        make_input("i", 10, 0, 1, 1, 1, "i", "i"),
        "no",
        "Robustness only: positive step with left>right can be treated as no iterations."
    )
    # Do not include step=0 with start!=end here: the clarification says
    # step=0 is finite, but does not give a fully explicit start/end convention.
    # Keeping such a case as a scored expected-answer test creates false failures.


# ---------------------------------------------------------------------------
# Contract validation and TL/performance generators
# ---------------------------------------------------------------------------

INT32_MIN = -2147483648
INT32_MAX = 2147483647
IBOUND_MIN = -2147483648
IBOUND_MAX = 2147483648
MAX_TERMS = 100
MAX_FACTORS_PER_TERM = 50
MAX_INVARIANTS = 50


def is_int32(value: int) -> bool:
    return INT32_MIN <= value <= INT32_MAX


def is_ibound(value: int) -> bool:
    # Clarified induction bound: start/end/step may reach +2^31, while
    # PSF constants and memory access sizes stay signed 32-bit positive.
    return IBOUND_MIN <= value <= IBOUND_MAX


def split_psf_terms_for_validation(text: str) -> List[str]:
    """Best-effort splitter for generated PSF contract validation.

    It intentionally accepts more than the strict statement grammar because some
    robustness generators use forms such as '+ -3*i'. The validator is meant to
    catch accidental out-of-contract generated tests, not to be a second parser
    for contestants' programs.
    """
    terms: List[str] = []
    current: List[str] = []
    current_has_non_space = False
    prev_non_space = ""

    for ch in text:
        is_binary_delim = (
                ch in "+-"
                and current_has_non_space
                and prev_non_space != "*"
                and "".join(current).strip() not in {"", "+", "-"}
        )
        if is_binary_delim:
            term = "".join(current).strip()
            if term:
                terms.append(term)
            current = [ch] if ch == "-" else []
            current_has_non_space = ch == "-"
            prev_non_space = ch if not ch.isspace() else prev_non_space
            continue

        current.append(ch)
        if not ch.isspace():
            current_has_non_space = True
            prev_non_space = ch

    term = "".join(current).strip()
    if term:
        terms.append(term)
    return terms


def normalize_first_factor_sign(factor: str, is_first: bool) -> str:
    factor = factor.strip()
    compact = factor.replace(" ", "")
    if is_first and len(compact) >= 2 and compact[0] in "+-" and re.fullmatch(r"[+-]?[A-Za-z]", compact):
        return compact[1:]
    return compact


def parse_signed_int_factor(token: str) -> Optional[int]:
    compact = token.replace(" ", "")
    if not re.fullmatch(r"[+-]*\d+", compact):
        return None
    sign = -1 if compact[:-len(compact.lstrip("+-"))].count("-") % 2 else 1
    digits = compact.lstrip("+-")
    return sign * int(digits)


def validate_psf_contract(text: str, induction_var: str) -> List[str]:
    errors: List[str] = []
    terms = split_psf_terms_for_validation(text)
    if not terms:
        # The statement does not explicitly discuss an empty PSF, but generated
        # zero expressions render as '0', so empty input is never intentional.
        errors.append("PSF has no terms")
        return errors
    if len(terms) > MAX_TERMS:
        errors.append(f"PSF has {len(terms)} terms, max is {MAX_TERMS}")

    invariant_vars: set[str] = set()
    for term_index, term in enumerate(terms, 1):
        raw_factors = [part.strip() for part in term.split("*")]
        factors = [part for part in raw_factors if part]
        if not factors:
            errors.append(f"term #{term_index} has no factors")
            continue
        if len(factors) > MAX_FACTORS_PER_TERM:
            errors.append(
                f"term #{term_index} has {len(factors)} factors, "
                f"max is {MAX_FACTORS_PER_TERM}"
            )

        constants_in_term = 0
        induction_in_term = 0
        for factor_index, factor in enumerate(factors):
            token = normalize_first_factor_sign(factor, factor_index == 0)
            if not token:
                errors.append(f"term #{term_index}, factor #{factor_index + 1}: empty factor")
                continue
            int_value = parse_signed_int_factor(token)
            if int_value is not None:
                constants_in_term += 1
                if not is_int32(int_value):
                    errors.append(
                        f"term #{term_index}, factor #{factor_index + 1}: "
                        f"constant {int_value} is outside int32"
                    )
                continue
            if re.fullmatch(r"[A-Za-z]", token):
                if token == induction_var:
                    induction_in_term += 1
                else:
                    invariant_vars.add(token)
                continue
            errors.append(
                f"term #{term_index}, factor #{factor_index + 1}: "
                f"unsupported factor token {factor!r}"
            )

        # The wording says each term may contain one constant and one induction.
        # Repeated variables are allowed, so we do not reject repeated induction
        # factors by default; many task examples model powers via i*i.
        if constants_in_term > 1:
            errors.append(f"term #{term_index} contains {constants_in_term} constants")

    if len(invariant_vars) > MAX_INVARIANTS:
        errors.append(f"PSF uses {len(invariant_vars)} invariant variables, max is {MAX_INVARIANTS}")
    return errors


def collect_invariant_vars_from_psf(text: str, induction_var: str) -> set[str]:
    # This mirrors the validator tokenizer. It is deliberately conservative:
    # unsupported tokens are ignored here because validate_psf_contract already
    # reports them; this helper is only for the combined 50-invariant limit.
    result: set[str] = set()
    for term in split_psf_terms_for_validation(text):
        factors = [part.strip() for part in term.split("*") if part.strip()]
        for factor_index, factor in enumerate(factors):
            token = normalize_first_factor_sign(factor, factor_index == 0)
            if re.fullmatch(r"[A-Za-z]", token) and token != induction_var:
                result.add(token)
    return result


def validate_case_contract(case: Case, allow_risky: bool) -> List[str]:
    errors: List[str] = []
    lines = case.input_text.splitlines()
    if len(lines) != 4:
        return [f"case must contain exactly 4 lines, got {len(lines)}"]

    first = lines[0].split()
    if len(first) != 4:
        errors.append("first line must contain induction name, start, end, step")
        return errors
    var = first[0]
    if not re.fullmatch(r"[A-Za-z]", var):
        errors.append(f"invalid induction variable {var!r}")
    for label, token in zip(["start", "end", "step"], first[1:]):
        if not re.fullmatch(r"[+-]?\d+", token):
            errors.append(f"{label} is not an integer: {token!r}")
            continue
        value = int(token)
        if not is_ibound(value):
            errors.append(f"{label}={value} is outside induction bound [{IBOUND_MIN}; {IBOUND_MAX}]")

    second = lines[1].split()
    if len(second) != 2:
        errors.append("second line must contain two memory access sizes")
    else:
        for label, token in zip(["size1", "size2"], second):
            if not re.fullmatch(r"[+-]?\d+", token):
                errors.append(f"{label} is not an integer: {token!r}")
                continue
            value = int(token)
            if value <= 0:
                errors.append(f"{label} must be positive, got {value}")
            if not is_int32(value):
                errors.append(f"{label}={value} is outside int32")

    errors.extend(f"line 3: {err}" for err in validate_psf_contract(lines[2], var))
    errors.extend(f"line 4: {err}" for err in validate_psf_contract(lines[3], var))

    invariant_vars = (
            collect_invariant_vars_from_psf(lines[2], var)
            | collect_invariant_vars_from_psf(lines[3], var)
    )
    if len(invariant_vars) > MAX_INVARIANTS:
        errors.append(
            f"case uses {len(invariant_vars)} distinct invariant variables across both PSFs, "
            f"max is {MAX_INVARIANTS}"
        )

    return errors


def gen_tl_large_iteration_ranges(_: random.Random, __: int) -> Iterator[Case]:
    # These cases are tiny syntactically but have enormous iteration spaces.
    # They catch O(number_of_iterations^2) fallback solvers.
    yield Case(
        "tl_iteration", "huge_linear_yes_without_enumeration",
        make_input("i", 0, 2000000000, 1, 1, 1, "i", "i + 1999999999"),
        "yes",
        "Requires reasoning about a huge loop range; brute-force pair enumeration should time out."
    )
    yield Case(
        "tl_iteration", "huge_even_step_parity_no",
        make_input("i", 0, 2000000000, 2, 1, 1, "i", "i + 1"),
        "no",
        "All reached values are even; exact unit-size equality with i+1 is impossible."
    )
    yield Case(
        "tl_iteration", "huge_even_step_overlap_yes",
        make_input("i", 0, 2000000000, 2, 2, 1, "i", "i + 1"),
        "yes",
        "Same iteration overlaps because the first access has size 2."
    )
    yield Case(
        "tl_iteration", "huge_right_bound_not_reached_no",
        make_input("i", 0, 2147483647, 3, 1, 1, "i", "2147483647"),
        "no",
        "The right bound is inside int32 but is not reached by step 3 from zero."
    )
    yield Case(
        "tl_iteration", "huge_negative_step_yes",
        make_input("i", 2000000000, 0, -1, 1, 1, "i", "i - 1999999999"),
        "yes",
        "Huge descending loop; i1=0 and i2=1999999999 give the same address."
    )
    yield Case(
        "tl_iteration", "max_effective_values_identity_yes",
        make_input("i", -2147483648, 2147483647, 1, 1, 1, "i", "i"),
        "yes",
        "Exactly 2^32 effective induction values; same-iteration equality must be proved without enumeration."
    )
    yield Case(
        "tl_iteration", "ibound_plus_2_31_endpoint_reached_yes",
        make_input("i", -2147483647, 2147483648, 1, 1, 1, "i", "2147483647"),
        "yes",
        "Induction end may be +2^31 by clarification; the int32 PSF constant 2147483647 is reached."
    )
    yield Case(
        "tl_iteration", "max_range_even_step_parity_no",
        make_input("i", -2147483648, 2147483646, 2, 1, 1, "i", "i + 1"),
        "no",
        "Both induction values are even, so a unit-size offset of 1 cannot be matched."
    )


def gen_tl_max_psf_shape(_: random.Random, __: int) -> Iterator[Case]:
    # Maximum-size syntactic shapes within the stated approximate limits:
    # about 100 terms and 50 factors per term.
    vars_cycle = ["x", "y", "A", "B", "c", "d", "E"]

    terms: List[str] = []
    reversed_terms: List[str] = []
    for t in range(100):
        factors = [str((t % 7) + 1)]
        for j in range(49):
            factors.append(vars_cycle[(t + j) % len(vars_cycle)])
        terms.append("*".join(factors))
        reversed_terms.append("*".join(reversed(factors)))

    big_psf = " + ".join(terms)
    big_psf_reversed_factors = " + ".join(reversed_terms)
    yield Case(
        "tl_psf_shape", "max_terms_max_factors_same_expression",
        make_input("i", 0, 1, 1, 1, 1, big_psf, big_psf),
        "yes",
        "Near-max PSF shape with identical expressions; catches slow parsing/simplification."
    )
    yield Case(
        "tl_psf_shape", "max_terms_max_factors_commuted_expression",
        make_input("i", 0, 1, 1, 1, 1, big_psf, big_psf_reversed_factors),
        "yes",
        "Same monomials with reversed factor order; catches expensive or missing canonicalization."
    )

    cancel_left: List[str] = []
    for n in range(1, 50):
        cancel_left.append(f"{n}*x*y*A")
        cancel_left.append(f"-{n}*A*y*x")
    yield Case(
        "tl_psf_shape", "hundred_terms_cancel_to_constant_no",
        make_input("i", 0, 0, 1, 1, 1, " + ".join(cancel_left + ["5"]), "6"),
        "no",
        "Many invariant terms cancel; remaining addresses are 5 and 6 with unit sizes."
    )


# ---------------------------------------------------------------------------
# Exact large affine / geometry oracle and TL generators
# ---------------------------------------------------------------------------

def fast_iteration_count(left: int, right: int, step: int) -> int:
    if step == 0:
        return 1 if left == right else 0
    if step > 0 and left > right:
        return 0
    if step < 0 and left < right:
        return 0
    return abs(right - left) // abs(step) + 1


def floor_sum_nonnegative_py(n: int, m: int, a: int, b: int) -> int:
    """sum_{i=0}^{n-1} floor((a*i+b)/m), for n>=0, m>0, a,b>=0."""
    assert n >= 0
    assert m > 0
    assert a >= 0
    assert b >= 0

    answer = 0
    while True:
        if a >= m:
            answer += (n - 1) * n * (a // m) // 2
            a %= m
        if b >= m:
            answer += n * (b // m)
            b %= m

        y_max = a * n + b
        if y_max < m:
            return answer

        n = y_max // m
        b = y_max % m
        a, m = m, a


def count_positive_under_line_py(a: int, b: int, n: int, t: int) -> int:
    """Count integer points 0<=x,y<=n with a*x+b*y<=t, a,b>=0."""
    assert a >= 0
    assert b >= 0
    assert n >= 0

    if t < 0:
        return 0
    if a == 0 and b == 0:
        return (n + 1) * (n + 1)
    if a == 0:
        max_y = min(n, t // b)
        return (max_y + 1) * (n + 1)
    if b == 0:
        max_x = min(n, t // a)
        return (max_x + 1) * (n + 1)
    if t >= (a + b) * n:
        return (n + 1) * (n + 1)

    full_last_x = min(n, (t - b * n) // a)
    full_count = max(0, full_last_x + 1)
    result = full_count * (n + 1)

    x_left = full_count
    x_right = min(n, t // a)
    if x_left > x_right:
        return result

    length = x_right - x_left + 1
    result += length
    result += floor_sum_nonnegative_py(length, b, a, t - a * x_right)
    return result


def count_under_line_py(c: int, p: int, q: int, t: int, min_index: int, max_index: int) -> int:
    """Count points min_index<=x,y<=max_index with c+p*x+q*y<=t."""
    if min_index > max_index:
        return 0

    t -= c
    n = max_index - min_index

    base = 0
    a = p
    b = q

    if a >= 0:
        base += a * min_index
    else:
        base += a * max_index
        a = -a

    if b >= 0:
        base += b * min_index
    else:
        base += b * max_index
        b = -b

    return count_positive_under_line_py(a, b, n, t - base)


def affine_strip_exists_py(c: int, p: int, q: int, left: int, right: int,
                           min_index: int, max_index: int) -> bool:
    if min_index > max_index:
        return False
    if left > right:
        left, right = right, left

    before_left = count_under_line_py(c, p, q, left - 1, min_index, max_index)
    up_to_right = count_under_line_py(c, p, q, right, min_index, max_index)
    return up_to_right > before_left


def affine_expected_fast(left: int, right: int, step: int,
                         size1: int, size2: int,
                         c1: int, k1: int, c2: int, k2: int) -> str:
    """Exact oracle for affine PSFs c1+k1*i and c2+k2*i on huge loops."""
    count = fast_iteration_count(left, right, step)
    if count <= 0:
        return "no"

    # addr1(i1)-addr2(i2) =
    #   c1-c2 + k1*(left+step*n) - k2*(left+step*m)
    # = c + p*n + q*m
    c = c1 - c2 + (k1 - k2) * left
    p = k1 * step
    q = -k2 * step

    strip_left = 1 - size1
    strip_right = size2 - 1

    return "yes" if affine_strip_exists_py(c, p, q, strip_left, strip_right, 0, count - 1) else "no"


def affine_psf_text(var: str, const: int, coef: int, rng: random.Random) -> str:
    return affine_expr(var, const, coef).render(rng, "mixed")


def gen_tl_affine_geometry(rng: random.Random, __: int) -> Iterator[Case]:
    """Hard but exactly solvable huge affine cases.

    These target the geometry/floor-sum layer: the iteration space is enormous,
    but the expected answer is computed by the same rectangle-strip math used
    in the intended solution, not by brute force.
    """

    def emit(name: str, var: str, left: int, right: int, step: int,
             size1: int, size2: int, c1: int, k1: int, c2: int, k2: int,
             reason: str, common: str = "") -> Case:
        expected = affine_expected_fast(left, right, step, size1, size2, c1, k1, c2, k2)
        psf1 = affine_psf_text(var, c1, k1, rng)
        psf2 = affine_psf_text(var, c2, k2, rng)
        if common:
            psf1 = f"{common} + {psf1}"
            psf2 = f"{common} + {psf2}"
        return Case(
            "tl_affine_geometry",
            name,
            make_input(var, left, right, step, size1, size2, psf1, psf2),
            expected,
            reason + f" Exact affine-geometry oracle says {expected!r}."
        )

    fixed_specs = [
        (
            "huge_bounded_diophantine_yes",
            "i", 0, 2000000000, 1, 1, 1,
            0, 6, 2, 10,
            "gcd allows equality and the bounded rectangle contains a witness."
        ),
        (
            "huge_bounded_no_due_to_rectangle_width",
            "i", 0, 1000000000, 1, 1, 1,
            0, 1, 1500000000, 1,
            "gcd allows the offset, but i1-i2 cannot reach 1.5e9 inside a 1e9-wide rectangle."
        ),
        (
            "huge_bounded_yes_at_extreme_corner",
            "i", 0, 1000000000, 1, 1, 1,
            0, 1, 1000000000, 1,
            "The only obvious witness is at the extreme rectangle corner."
        ),
        (
            "huge_negative_step_and_negative_coefficients",
            "i", 2000000000, 0, -2, 4, 16,
            17, -7, 19, 11,
            "Descending loop with both signs; catches incorrect sign normalization."
        ),
        (
            "huge_cross_zero_with_large_coprime_coefficients",
            "i", -1000000000, 1000000000, 3, 8, 16,
            123456, -17, -76543, 29,
            "Large range crossing zero with nontrivial coefficients."
        ),
        (
            "huge_access_width_floor_sum_i128",
            "i", 0, 2147483647, 1, 2147483647, 2147483647,
            123, 46341, -456, -46337,
            "Huge memory sizes and huge number of lattice points; catches int64 counting overflow."
        ),
        (
            "common_invariant_cancels_then_huge_affine_yes",
            "i", 0, 2000000000, 1, 4, 4,
            80, 8, 160, 8,
            "Common invariant polynomial cancels; remaining affine offset is reachable.",
            "A + 1000*x + y*z"
        ),
        (
            "common_invariant_cancels_then_huge_affine_no",
            "i", 0, 2000000000, 1, 1, 1,
            0, 8, 44, 8,
            "Common invariant polynomial cancels; remaining offset is not divisible by 8.",
            "A + 1000*x + y*z"
        ),
        (
            "descending_int32_min_not_reached",
            "i", 2147483647, -2147483648, -6, 1, 1,
            0, 1, -2147483648, 0,
            "Extreme descending range where the right endpoint is inside int32 but not reached."
        ),
        (
            "descending_int32_min_reached",
            "i", 2147483647, -2147483648, -5, 1, 1,
            0, 1, -2147483648, 0,
            "Extreme descending range where the right endpoint is exactly reached."
        ),
    ]

    for spec in fixed_specs:
        yield emit(*spec)


def gen_tl_affine_random(rng: random.Random, count: int) -> Iterator[Case]:
    """Random huge affine cases with exact O(log) geometry oracle.

    The number is capped so --profile brutal remains useful without producing
    thousands of heavyweight process launches just from this group.
    """
    loop_shapes = [
        (0, 2147483647, 1),
        (0, 2000000000, 2),
        (-2147483648, 2147483647, 97),
        (2147483647, -2147483648, -131),
        (-1000000000, 1000000000, 3),
        (2000000000, -2000000000, -7),
    ]
    sizes = [1, 2, 3, 4, 8, 16, 64, 4096, 2147483647]
    produced = min(count, 120)

    for index in range(produced):
        var = rng.choice(list("ijkmnI"))
        left, right, step = rng.choice(loop_shapes)
        size1 = rng.choice(sizes)
        size2 = rng.choice(sizes)
        c1 = rng.randint(-2000000000, 2000000000)
        c2 = rng.randint(-2000000000, 2000000000)
        k1 = rng.randint(-100000, 100000)
        k2 = rng.randint(-100000, 100000)
        if k1 == 0 and k2 == 0:
            k1 = rng.choice([-1, 1])

        expected = affine_expected_fast(left, right, step, size1, size2, c1, k1, c2, k2)

        # Add a cancellable invariant part in half the cases to ensure the
        # solver does not bail out merely because unknown variables are present.
        common = ""
        if rng.random() < 0.5:
            common = rng.choice([
                "A + 2*x",
                "x*y + 7*A",
                "B*c + 11*y*z",
                "p*q + A + B",
            ])

        psf1 = affine_psf_text(var, c1, k1, rng)
        psf2 = affine_psf_text(var, c2, k2, rng)
        if common:
            psf1 = f"{common} + {psf1}"
            psf2 = f"{common} + {psf2}"

        yield Case(
            "tl_affine_random",
            f"affine_huge_random_{index:05d}",
            make_input(var, left, right, step, size1, size2, psf1, psf2),
            expected,
            "Random huge affine rectangle-strip case with exact geometry oracle; "
            f"expected {expected!r}."
        )


def gen_tl_unknown_fast_paths(_: random.Random, __: int) -> Iterator[Case]:
    yield Case(
        "tl_unknown_fast",
        "huge_pure_unknown_shift_maybe",
        make_input("k", 0, 2000000000, 1, 4, 4,
                   "80 + 4*k",
                   "c + 80 + 4*k"),
        "maybe",
        "Pure unknown c remains after affine parts; should be maybe without n^2 fallback."
    )
    yield Case(
        "tl_unknown_fast",
        "huge_unknown_base_maybe",
        make_input("i", 0, 2000000000, 1, 1, 1,
                   "i",
                   "i + c"),
        "maybe",
        "Unknown c may create equality or separate the accesses; huge range catches slow fallback."
    )
    yield Case(
        "tl_unknown_fast",
        "huge_modular_unknown_no",
        make_input("i", 0, 2000000000, 2, 1, 1,
                   "2*x + 4*i",
                   "2*y + 1"),
        "no",
        "Residue classes are always even vs odd even on a huge loop; gcd should prove no."
    )






# ---------------------------------------------------------------------------
# Aggressive boundary / edge generators
# ---------------------------------------------------------------------------

def gen_aggressive_byte_window(_: random.Random, __: int) -> Iterator[Case]:
    """Systematic tests around the exact byte-overlap interval boundaries.

    The oracle is trivial and exact: for constant addresses with
    delta = addr1 - addr2, intersection exists iff
    delta in [1 - size1, size2 - 1].
    """
    sizes = [1, 2, 3, 4, 7, 8, 16, 64, 2147483646, 2147483647]

    for size1 in sizes:
        for size2 in sizes:
            left = 1 - size1
            right = size2 - 1

            for delta in [left - 1, left, left + 1, right - 1, right, right + 1]:
                expected = "yes" if left <= delta <= right else "no"
                yield Case(
                    "aggr_byte_window",
                    f"s1{size1}_s2{size2}_delta{delta}",
                    make_input("i", 0, 0, 1, size1, size2, "0", str(-delta)),
                    expected,
                    "Aggressive byte-window boundary case: addr1-addr2 is exactly near "
                    "[1-size1; size2-1]."
                )


def gen_aggressive_induction_edges(_: random.Random, __: int) -> Iterator[Case]:
    """Official-contract induction boundary cases."""
    yield Case(
        "aggr_induction_edges",
        "two_power_32_identity_yes",
        make_input("i", -2147483648, 2147483647, 1, 1, 1, "i", "i"),
        "yes",
        "Exactly 2^32 effective induction values; identical PSFs must be yes."
    )
    yield Case(
        "aggr_induction_edges",
        "two_power_32_even_class_offset_one_no",
        make_input("i", -2147483648, 2147483646, 2, 1, 1, "i", "i + 1"),
        "no",
        "All reachable induction values are even; unit-size +1 equality is impossible."
    )
    yield Case(
        "aggr_induction_edges",
        "plus_2_31_bound_minus_one_reached_yes",
        make_input("i", -2147483647, 2147483648, 1, 1, 1, "i", "2147483647"),
        "yes",
        "The induction end may be +2^31, while PSF constants remain int32."
    )
    yield Case(
        "aggr_induction_edges",
        "descending_endpoint_reached_yes",
        make_input("i", 2147483647, -2147483648, -5, 1, 1, "i", "-2147483648"),
        "yes",
        "Descending AP reaches INT_MIN exactly."
    )
    yield Case(
        "aggr_induction_edges",
        "descending_endpoint_not_reached_no",
        make_input("i", 2147483647, -2147483648, -6, 1, 1, "i", "-2147483648"),
        "no",
        "Descending AP does not necessarily reach the right endpoint."
    )


def gen_aggressive_modular_power_edges(_: random.Random, __: int) -> Iterator[Case]:
    """High-value modular residue cases near nonlinear/unknown weak spots."""
    square_no_values = [2, 6, 10, 102, 1002, 2147483646]
    for value in square_no_values:
        yield Case(
            "aggr_modular_power_edges",
            f"square_difference_{value}_no",
            make_input("i", 0, 2147483647, 1, 1, 1, "i*i", f"i*i + {value}"),
            "no",
            "Difference of two squares cannot be 2 mod 4; this is an invariant-free huge-range no-case."
        )

    square_yes_witnesses = [
        (1, 1, 0),
        (3, 2, 1),
        (9, 3, 0),
        (25, 5, 0),
        (171, 14, 5),
        (4096, 64, 0),
        (9801, 99, 0),
    ]
    for value, i1, i2 in square_yes_witnesses:
        yield Case(
            "aggr_modular_power_edges",
            f"square_difference_{value}_yes",
            make_input("i", 0, 2147483647, 1, 1, 1, "i*i", f"i*i + {value}"),
            "yes",
            f"Constructive square witness: {i1}^2 - {i2}^2 = {value}."
        )

    for value in [3, 4, 5, 6]:
        yield Case(
            "aggr_modular_power_edges",
            f"cube_difference_{value}_no",
            make_input("i", -2147483648, 2147483647, 1, 1, 1, "i*i*i", f"i*i*i + {value}"),
            "no",
            "Cubes modulo 9 are only 0, 1, 8; this shift is impossible for a difference of two cubes."
        )

    yield Case(
        "aggr_modular_power_edges",
        "even_step_unknown_cube_shift_four_no",
        make_input("i", 0, 2147483646, 2, 1, 1,
                   "x*i*i*i",
                   "x*i*i*i + 4"),
        "no",
        "Even induction values make i^3 divisible by 8; the remaining shift is 4 mod 8."
    )
    yield Case(
        "aggr_modular_power_edges",
        "even_step_unknown_cube_shift_eight_x_yes",
        make_input("i", 0, 2147483646, 2, 1, 1,
                   "x*i*i*i",
                   "x*i*i*i + 8*x"),
        "yes",
        "For every x choose i1=2,i2=0; 2^3 - 0^3 = 8."
    )


def gen_aggressive_common_cancel_edges(_: random.Random, __: int) -> Iterator[Case]:
    common = "A + x*y + B*B + 7*c"
    yield Case(
        "aggr_common_cancel_edges",
        "common_cancel_square_diff_two_no",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   f"{common} + i*i",
                   f"{common} + i*i + 2"),
        "no",
        "A large invariant-only common part cancels; square-difference-2 remains impossible."
    )
    yield Case(
        "aggr_common_cancel_edges",
        "common_cancel_square_witness_99_yes",
        make_input("i", 0, 2147483647, 1, 1, 1,
                   f"{common} + i*i",
                   f"{common} + i*i + 9801"),
        "yes",
        "Common invariant-only part cancels; witness i1=99,i2=0 remains."
    )
    yield Case(
        "aggr_common_cancel_edges",
        "common_cancel_step_class_square_no",
        make_input("i", 5, 2147483647, 3, 1, 1,
                   f"{common} + i*i",
                   f"{common} + i*i + 10"),
        "no",
        "Reachable values are 2 mod 3, so all square differences are 0 mod 3; shift 10 is impossible."
    )

# ---------------------------------------------------------------------------
# Model-guided TL hunter
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TlHuntMeasurement:
    elapsed: float
    case: Case
    fail_reason: str


def safe_file_stem(text: str, max_len: int = 180) -> str:
    text = re.sub(r"[^A-Za-z0-9_.-]+", "_", text)
    text = text.strip("_")
    return text[:max_len] if len(text) > max_len else text


def make_tl_hunt_common_terms(count: int, variable: str = "A", first_coef: int = 2) -> str:
    if count <= 0:
        return "0"
    return " + ".join(f"{first_coef + index}*{variable}" for index in range(count))


def join_optional_common(common: str, core: str) -> str:
    if not common or common == "0":
        return core
    return f"{common} + {core}"


def make_tl_hunt_two_pointer_case(cnt: int, common_terms: int, degree: int, descending: bool) -> Case:
    cnt = max(1, cnt)
    degree = max(2, degree)

    if descending:
        left, right, step = cnt - 1, 0, -1
        direction = "desc"
    else:
        left, right, step = 0, cnt - 1, 1
        direction = "asc"

    power = "*".join(["i"] * degree)
    common = make_tl_hunt_common_terms(common_terms, "A", 2)
    psf1 = join_optional_common(common, power)
    psf2 = join_optional_common(common, f"{power} + 2")

    return Case(
        "tl_hunt_two_pointer",
        f"tp_cnt{cnt}_terms{common_terms}_deg{degree}_{direction}",
        make_input("i", left, right, step, 1, 1, psf1, psf2),
        "no",
        "Model-guided TL hunter: monotonic nonlinear no-case intended to force "
        "a long two-pointer scan rather than affine/gcd solving."
    )


def gen_hunt_two_pointer_candidates() -> List[Case]:
    cases: List[Case] = []
    for common_terms in [0, 1, 2, 4, 8, 16, 24, 32, 48, 64]:
        estimated_terms_per_side = max(1, common_terms + 1)
        boundary = max(32, int(1e7 / (estimated_terms_per_side * estimated_terms_per_side)))
        for multiplier in [0.25, 0.40, 0.60, 0.80, 0.95, 1.05]:
            cnt = max(8, min(400000, int(boundary * multiplier)))
            for degree in [2, 3]:
                for descending in [False, True]:
                    cases.append(make_tl_hunt_two_pointer_case(cnt, common_terms, degree, descending))
    return cases


def make_tl_hunt_n2_case(cnt: int, term_count: int) -> Case:
    cnt = max(1, cnt)
    term_count = max(1, term_count)
    vars_cycle = ["a", "b", "c", "d", "e", "A", "B", "C"]
    extras: List[str] = []
    for index in range(term_count - 1):
        v = vars_cycle[index % len(vars_cycle)]
        extras.append(f"{index + 2}*{v}*i*i")

    prefix = " + ".join(extras)
    psf1 = join_optional_common(prefix, "x*i*i")
    psf2 = join_optional_common(prefix, "x*i*i + 2*x")

    return Case(
        "tl_hunt_n2",
        f"n2_cnt{cnt}_terms{term_count}",
        make_input("i", 0, cnt - 1, 1, 1, 1, psf1, psf2),
        "maybe",
        "Model-guided TL hunter: unknown nonlinear maybe-case intended to stress "
        "the exact n^2 fallback near its budget boundary."
    )


def gen_hunt_n2_candidates() -> List[Case]:
    cases: List[Case] = []
    for cnt in [128, 256, 384, 512, 768, 1024, 1280, 1536, 1792, 1999, 2000, 2001, 2500]:
        for term_count in [1, 2, 4, 8, 16, 24, 32, 48]:
            cases.append(make_tl_hunt_n2_case(cnt, term_count))
    return cases


def make_tl_hunt_guesser_case(c_value: int, distractors: int, step: int) -> Case:
    assert c_value % 4 == 2
    distractors = max(0, min(90, distractors))

    if step > 0:
        left, right = 0, 2147483647
    else:
        left, right = 2147483647, 0

    common = make_tl_hunt_common_terms(distractors, "A", 2)
    psf1 = join_optional_common(common, "x*i*i")
    psf2 = join_optional_common(common, f"x*i*i + {c_value}*x")

    return Case(
        "tl_hunt_guesser",
        f"guess_C{c_value}_dist{distractors}_step{step}",
        make_input("i", left, right, step, 1, 1, psf1, psf2),
        "maybe",
        "Model-guided TL hunter: C is 2 mod 4, so it is not a difference of "
        "two squares; x=0 gives yes and x=1 gives no, forcing a maybe after "
        "candidate search exhaustion."
    )


def gen_hunt_guesser_candidates() -> List[Case]:
    cases: List[Case] = []
    bad_c_values = [10, 102, 1002, 1000006, 1000000006, 2147483646]
    for c_value in bad_c_values:
        for distractors in [0, 1, 2, 4, 8, 16, 24, 32, 48, 64, 90]:
            for step in [1, 2, 3, -1, -3]:
                cases.append(make_tl_hunt_guesser_case(c_value, distractors, step))
    return cases




def make_tl_hunt_monotonic_case(cnt: int, degree: int, mode: str, common_terms: int) -> Case:
    cnt = max(1, min(5000000, cnt))
    degree = max(2, min(6, degree))
    common_terms = max(0, min(90, common_terms))

    power = "*".join(["i"] * degree)
    common = make_tl_hunt_common_terms(common_terms, "A", 2)

    if mode == "identity":
        psf1 = join_optional_common(common, power)
        psf2 = join_optional_common(common, power)
        expected = "yes"
        reason = "identity should be recognized structurally, not by scanning the whole monotonic range"
    elif mode == "parity_no":
        psf1 = join_optional_common(common, f"2*{power}")
        psf2 = join_optional_common(common, f"2*{power} + 1")
        expected = "no"
        reason = "pure nonlinear parity no-case; should be modular/structural, not a long scan"
    elif mode == "shift_two_no":
        psf1 = join_optional_common(common, power)
        psf2 = join_optional_common(common, f"{power} + 2")
        expected = "no"
        reason = "nonlinear monotonic no-case intended to force two-pointer/scan exhaustion"
    else:
        raise ValueError(f"unknown monotonic hunt mode: {mode}")

    return Case(
        "tl_hunt_monotonic",
        f"mono_cnt{cnt}_terms{common_terms}_deg{degree}_{mode}",
        make_input("i", 0, cnt - 1, 1, 1, 1, psf1, psf2),
        expected,
        "Model-guided TL hunter: " + reason + "."
    )


def gen_hunt_monotonic_candidates() -> List[Case]:
    cases: List[Case] = []
    # Straddles common hand-written thresholds: 4e5, 2e6, 4e6 and just above.
    for cnt in [99999, 199999, 399999, 400000, 400001, 799999, 1500000, 2500000, 3999999, 4000000, 4000001]:
        for degree in [2, 3, 4]:
            for mode in ["identity", "parity_no", "shift_two_no"]:
                for common_terms in [0, 4, 16]:
                    cases.append(make_tl_hunt_monotonic_case(cnt, degree, mode, common_terms))
    return cases


def make_tl_hunt_psf_shape_case(term_count: int, factor_count: int, mode: str) -> Case:
    term_count = max(1, min(100, term_count))
    factor_count = max(1, min(50, factor_count))
    vars_cycle = ["x", "y", "A", "B", "c", "d", "E", "F", "G", "H"]

    if mode in {"same", "commuted"}:
        terms: List[str] = []
        reversed_terms: List[str] = []
        for term_index in range(term_count):
            factors = [str((term_index % 17) + 1)]
            for factor_index in range(max(0, factor_count - 1)):
                factors.append(vars_cycle[(term_index + factor_index) % len(vars_cycle)])
            terms.append("*".join(factors))
            reversed_terms.append("*".join(reversed(factors)))
        left = " + ".join(terms)
        right = left if mode == "same" else " + ".join(reversed_terms)
        expected = "yes"
        reason = "max-shape equal/commuted PSF should be normalized without pathological parsing/canonicalization time"
    elif mode == "cancel_no":
        terms = []
        pairs = max(1, min(49, (term_count - 2) // 2))
        for n in range(1, pairs + 1):
            terms.append(f"{n}*x*y*A")
            terms.append(f"-{n}*A*y*x")
        left = " + ".join(terms + ["5"])
        right = "6"
        expected = "no"
        reason = "many large invariant products cancel to a constant no-case"
    else:
        raise ValueError(f"unknown psf shape hunt mode: {mode}")

    return Case(
        "tl_hunt_psf_shape",
        f"psf_terms{term_count}_factors{factor_count}_{mode}",
        make_input("i", 0, 1, 1, 1, 1, left, right),
        expected,
        "Model-guided TL hunter: " + reason + "."
    )


def gen_hunt_psf_shape_candidates() -> List[Case]:
    cases: List[Case] = []
    for term_count in [10, 25, 50, 75, 100]:
        for factor_count in [5, 10, 20, 35, 50]:
            for mode in ["same", "commuted", "cancel_no"]:
                cases.append(make_tl_hunt_psf_shape_case(term_count, factor_count, mode))
    return cases


def make_tl_hunt_common_cancel_poly_case(cnt: int, common_terms: int, degree: int, mode: str) -> Case:
    cnt = max(1, min(5000, cnt))
    common_terms = max(0, min(90, common_terms))
    degree = max(2, min(5, degree))
    power = "*".join(["i"] * degree)

    vars_cycle = ["a", "b", "c", "d", "e", "A", "B", "C", "Q", "p"]
    common_parts: List[str] = []
    for index in range(common_terms):
        v1 = vars_cycle[index % len(vars_cycle)]
        v2 = vars_cycle[(index * 3 + 1) % len(vars_cycle)]
        common_parts.append(f"{index + 2}*{v1}*{v2}")
    common = " + ".join(common_parts)

    if mode == "identity":
        core1 = power
        core2 = power
        expected = "yes"
    elif mode == "shift_two_no":
        core1 = power
        core2 = f"{power} + 2"
        expected = "no"
    elif mode == "parity_no":
        core1 = f"2*{power}"
        core2 = f"2*{power} + 1"
        expected = "no"
    else:
        raise ValueError(f"unknown common-cancel mode: {mode}")

    return Case(
        "tl_hunt_common_cancel",
        f"cc_cnt{cnt}_terms{common_terms}_deg{degree}_{mode}",
        make_input("i", 0, cnt - 1, 1, 1, 1,
                   join_optional_common(common, core1),
                   join_optional_common(common, core2)),
        expected,
        "Model-guided TL hunter: heavy common invariant part must cancel before exact nonlinear induction reasoning."
    )


def gen_hunt_common_cancel_candidates() -> List[Case]:
    cases: List[Case] = []
    for cnt in [128, 256, 512, 1024, 1536, 1999, 2000, 2500, 4000]:
        for common_terms in [0, 4, 16, 32, 64, 90]:
            for degree in [2, 3]:
                for mode in ["identity", "shift_two_no", "parity_no"]:
                    cases.append(make_tl_hunt_common_cancel_poly_case(cnt, common_terms, degree, mode))
    return cases


def initial_tl_hunt_candidates() -> List[Case]:
    cases: List[Case] = []
    cases.extend(gen_hunt_two_pointer_candidates())
    cases.extend(gen_hunt_n2_candidates())
    cases.extend(gen_hunt_guesser_candidates())
    cases.extend(gen_hunt_monotonic_candidates())
    cases.extend(gen_hunt_psf_shape_candidates())
    cases.extend(gen_hunt_common_cancel_candidates())
    return cases


def deduplicate_cases(cases: Sequence[Case]) -> List[Case]:
    seen: set[str] = set()
    result: List[Case] = []
    for case in cases:
        key = case.input_text
        if key in seen:
            continue
        seen.add(key)
        result.append(case)
    return result


def limit_hunt_frontier(cases: Sequence[Case], limit: int, rng: random.Random) -> List[Case]:
    result = list(cases)
    if limit <= 0 or len(result) <= limit:
        return result

    by_kind: Dict[str, List[Case]] = {}
    for case in result:
        by_kind.setdefault(case.kind, []).append(case)

    for family_cases in by_kind.values():
        rng.shuffle(family_cases)

    limited: List[Case] = []
    while len(limited) < limit and by_kind:
        for kind in list(by_kind.keys()):
            family_cases = by_kind[kind]
            if family_cases:
                limited.append(family_cases.pop())
                if len(limited) >= limit:
                    break
            if not family_cases:
                del by_kind[kind]

    return limited


def mutate_tl_case(case: Case) -> List[Case]:
    result: List[Case] = []

    match = re.fullmatch(r"tp_cnt(\d+)_terms(\d+)_deg(\d+)_(asc|desc)", case.name)
    if match:
        cnt = int(match.group(1))
        terms = int(match.group(2))
        degree = int(match.group(3))
        descending = match.group(4) == "desc"
        for multiplier in [0.70, 0.85, 0.93, 0.97, 1.03, 1.07, 1.15, 1.35]:
            for delta_terms in [-8, -4, -2, -1, 1, 2, 4, 8]:
                new_cnt = max(8, min(400000, int(cnt * multiplier)))
                new_terms = max(0, min(90, terms + delta_terms))
                for new_degree in sorted({2, 3, degree}):
                    result.append(make_tl_hunt_two_pointer_case(new_cnt, new_terms, new_degree, descending))
                    result.append(make_tl_hunt_two_pointer_case(new_cnt, new_terms, new_degree, not descending))
        return result

    match = re.fullmatch(r"n2_cnt(\d+)_terms(\d+)", case.name)
    if match:
        cnt = int(match.group(1))
        terms = int(match.group(2))
        for multiplier in [0.65, 0.80, 0.90, 0.97, 1.03, 1.10, 1.25, 1.50]:
            for delta_terms in [-8, -4, -2, -1, 1, 2, 4, 8]:
                new_cnt = max(8, min(5000, int(cnt * multiplier)))
                new_terms = max(1, min(90, terms + delta_terms))
                result.append(make_tl_hunt_n2_case(new_cnt, new_terms))
        return result

    match = re.fullmatch(r"guess_C(\d+)_dist(\d+)_step(-?\d+)", case.name)
    if match:
        c_value = int(match.group(1))
        distractors = int(match.group(2))
        step = int(match.group(3))
        c_candidates = sorted({
            c_value,
            10,
            102,
            1002,
            1000006,
            1000000006,
            2147483646,
        })
        for new_c in c_candidates:
            if new_c % 4 != 2:
                continue
            for delta_dist in [-16, -8, -4, -2, -1, 1, 2, 4, 8, 16]:
                new_dist = max(0, min(90, distractors + delta_dist))
                for new_step in sorted({step, 1, 2, 3, -1, -3}):
                    result.append(make_tl_hunt_guesser_case(new_c, new_dist, new_step))
        return result

    match = re.fullmatch(r"mono_cnt(\d+)_terms(\d+)_deg(\d+)_(identity|parity_no|shift_two_no)", case.name)
    if match:
        cnt = int(match.group(1))
        terms = int(match.group(2))
        degree = int(match.group(3))
        mode = match.group(4)
        for multiplier in [0.55, 0.75, 0.90, 0.97, 1.03, 1.10, 1.30, 1.70]:
            for delta_terms in [-16, -8, -4, -1, 1, 4, 8, 16]:
                new_cnt = max(8, min(5000000, int(cnt * multiplier)))
                new_terms = max(0, min(90, terms + delta_terms))
                for new_degree in sorted({2, 3, 4, degree}):
                    for new_mode in sorted({mode, "identity", "parity_no", "shift_two_no"}):
                        result.append(make_tl_hunt_monotonic_case(new_cnt, new_degree, new_mode, new_terms))
        return result

    match = re.fullmatch(r"psf_terms(\d+)_factors(\d+)_(same|commuted|cancel_no)", case.name)
    if match:
        terms = int(match.group(1))
        factors = int(match.group(2))
        mode = match.group(3)
        for delta_terms in [-25, -10, -5, 5, 10, 25]:
            for delta_factors in [-20, -10, -5, 5, 10, 20]:
                new_terms = max(1, min(100, terms + delta_terms))
                new_factors = max(1, min(50, factors + delta_factors))
                for new_mode in sorted({mode, "same", "commuted", "cancel_no"}):
                    result.append(make_tl_hunt_psf_shape_case(new_terms, new_factors, new_mode))
        return result

    match = re.fullmatch(r"cc_cnt(\d+)_terms(\d+)_deg(\d+)_(identity|shift_two_no|parity_no)", case.name)
    if match:
        cnt = int(match.group(1))
        terms = int(match.group(2))
        degree = int(match.group(3))
        mode = match.group(4)
        for multiplier in [0.60, 0.80, 0.92, 0.98, 1.02, 1.08, 1.25, 1.60]:
            for delta_terms in [-16, -8, -4, -1, 1, 4, 8, 16]:
                new_cnt = max(8, min(5000, int(cnt * multiplier)))
                new_terms = max(0, min(90, terms + delta_terms))
                for new_degree in sorted({2, 3, degree}):
                    for new_mode in sorted({mode, "identity", "shift_two_no", "parity_no"}):
                        result.append(make_tl_hunt_common_cancel_poly_case(new_cnt, new_terms, new_degree, new_mode))
        return result

    return result


def remember_interesting_case(
        best: List[TlHuntMeasurement],
        measurement: TlHuntMeasurement,
        keep: int,
) -> None:
    best.append(measurement)
    best.sort(key=lambda item: item.elapsed, reverse=True)
    del best[keep:]


def run_tl_hunter_round(
        executable: str,
        candidates: Sequence[Case],
        args: argparse.Namespace,
        round_index: int,
        best: List[TlHuntMeasurement],
) -> Tuple[int, int]:
    failed = 0
    executed = 0
    started = time.perf_counter()
    total = len(candidates)

    for index, case in enumerate(candidates, 1):
        executed += 1
        ok, stdout, stderr, returncode, fail_reason, elapsed = run_solution(
            executable,
            case,
            args.timeout,
            args.allow_stderr,
            args.tl_limit,
            args.strict_output,
        )

        # Always keep the slowest cases, not only near-TL cases.
        # Otherwise a fast solution produces an empty `best` list and the hunter
        # never mutates toward the true boundary.
        remember_interesting_case(
            best,
            TlHuntMeasurement(elapsed, case, fail_reason),
            args.hunt_keep,
        )

        if not ok:
            failed += 1
            print_case_debug(case, stdout, stderr, returncode, fail_reason, elapsed)
            if args.save_fail_dir is not None:
                args.save_fail_dir.mkdir(parents=True, exist_ok=True)
                prefix = args.save_fail_dir / f"hunt_round{round_index}_{index:05d}_{case.kind}_{case.name}"
                prefix.with_suffix(".in").write_text(case.input_text, encoding="utf-8")
                prefix.with_suffix(".ans").write_text(case.expected + "\n", encoding="utf-8")
                prefix.with_suffix(".reason.txt").write_text(case.reason + "\n", encoding="utf-8")
            if args.stop_on_fail:
                break

        should_print = (
                args.progress != "off"
                and (index == 1 or index == total or (args.progress_every > 0 and index % args.progress_every == 0))
        )
        if should_print:
            elapsed_total = time.perf_counter() - started
            rate = index / elapsed_total if elapsed_total > 0 else 0.0
            best_text = f" best={best[0].elapsed:.4f}s [{best[0].case.kind}] {best[0].case.name}" if best else ""
            print(
                f"hunt round={round_index} {index}/{total} failed={failed} "
                f"rate={rate:.1f}/s current=[{case.kind}] {case.name}{best_text}",
                flush=True,
            )

    return failed, executed


def save_tl_hunter_best(best: Sequence[TlHuntMeasurement], save_dir: Optional[Path]) -> None:
    if save_dir is None:
        return
    save_dir.mkdir(parents=True, exist_ok=True)
    for rank, measurement in enumerate(best, 1):
        case = measurement.case
        stem = safe_file_stem(f"{rank:03d}_{measurement.elapsed:.4f}_{case.kind}_{case.name}")
        (save_dir / f"{stem}.in").write_text(case.input_text, encoding="utf-8")
        (save_dir / f"{stem}.ans").write_text(case.expected + "\n", encoding="utf-8")
        (save_dir / f"{stem}.reason.txt").write_text(
            f"{case.reason}\n"
            f"Measured: {measurement.elapsed:.6f}s\n"
            f"Fail reason: {measurement.fail_reason}\n",
            encoding="utf-8",
        )


def hunt_tl_cases(executable: str, args: argparse.Namespace) -> int:
    rng = random.Random(args.seed ^ 0x71A11EED)
    frontier = deduplicate_cases(initial_tl_hunt_candidates())
    rng.shuffle(frontier)
    frontier = limit_hunt_frontier(frontier, args.hunt_max_candidates, rng)

    best: List[TlHuntMeasurement] = []
    total_failed = 0
    total_executed = 0

    for round_index in range(args.hunt_rounds + 1):
        if not frontier:
            break

        if not validate_cases(frontier, args.validate_contract, args.include_risky):
            return 2

        print("=" * 96)
        print(f"TL hunter round {round_index}: {len(frontier)} candidate(s)")
        failed, executed = run_tl_hunter_round(executable, frontier, args, round_index, best)
        total_failed += failed
        total_executed += executed

        if failed and args.stop_on_fail:
            break

        if round_index >= args.hunt_rounds:
            break

        mutation_source = [measurement.case for measurement in best[:args.hunt_mutate_top]]
        mutated: List[Case] = []
        for slow_case in mutation_source:
            mutated.extend(mutate_tl_case(slow_case))
        frontier = deduplicate_cases(mutated)
        rng.shuffle(frontier)
        frontier = limit_hunt_frontier(frontier, args.hunt_max_candidates, rng)

    save_tl_hunter_best(best, args.save_hunt_dir)

    print("=" * 96)
    print(
        f"TL hunter total: executed={total_executed}, failed={total_failed}, "
        f"kept={len(best)}, save_hunt_dir={args.save_hunt_dir}"
    )
    print("Slowest / most interesting hunter cases:")
    for measurement in best:
        case = measurement.case
        print(f"  {measurement.elapsed:8.4f}s  [{case.kind}] {case.name}  {measurement.fail_reason}")

    return 0 if total_failed == 0 else 1



# ---------------------------------------------------------------------------
# Adaptive WA hunter with metamorphic mutations
# ---------------------------------------------------------------------------

def case_lines(case: Case) -> Optional[List[str]]:
    lines = case.input_text.splitlines()
    if len(lines) != 4:
        return None
    return lines


def induction_name_of_case(case: Case) -> str:
    lines = case_lines(case)
    if lines is None:
        return "i"
    first = lines[0].split()
    return first[0] if first else "i"


def safe_symbol_pool(induction_var: str) -> List[str]:
    return [ch for ch in "xyzabcABCQpq" if ch != induction_var]


def rebuilt_case(case: Case, kind: str, name_suffix: str, lines: List[str], reason: str) -> Case:
    return Case(
        kind,
        case.name + name_suffix,
        "\n".join(lines) + "\n",
        case.expected,
        reason,
        )


def mutate_add_common_invariant(case: Case, rng: random.Random) -> Optional[Case]:
    lines = case_lines(case)
    if lines is None:
        return None
    induction_var = induction_name_of_case(case)
    pool = safe_symbol_pool(induction_var)
    if len(pool) < 4:
        return None
    a, b, c, d = pool[:4]
    common_left, common_right = rng.choice([
        (a, a),
        (f"{a}*{b}", f"{b}*{a}"),
        (f"2*{a} + 3*{b}*{c}", f"3*{c}*{b} + 2*{a}"),
        (f"{d}*{d} + {a}*{b}*{c}", f"{d}*{d} + {c}*{b}*{a}"),
    ])
    lines[2] = f"{common_left} + {lines[2]}"
    lines[3] = f"{common_right} + {lines[3]}"
    return rebuilt_case(
        case,
        "wa_mut_common_invariant",
        "_common",
        lines,
        "Metamorphic: added algebraically equal invariant-only common expression to both PSFs."
    )


def mutate_add_zero_noise(case: Case, rng: random.Random) -> Optional[Case]:
    lines = case_lines(case)
    if lines is None:
        return None
    induction_var = induction_name_of_case(case)
    pool = safe_symbol_pool(induction_var)
    if len(pool) < 3:
        return None
    a, b, c = pool[:3]
    noise = rng.choice([
        f"0*{a}",
        f"0*{a}*{induction_var}",
        f"0*{a}*{induction_var}*{induction_var}",
        f"0*{a}*{b}*{induction_var}*{induction_var}*{induction_var}",
        f"{a} - {a}",
        f"3*{b}*{c} - 3*{c}*{b}",
        f"{a}*{b} - {b}*{a}",
    ])
    side = rng.choice([2, 3])
    lines[side] = f"{lines[side]} + {noise}"
    return rebuilt_case(
        case,
        "wa_mut_zero_noise",
        "_zero",
        lines,
        "Metamorphic: added algebraically zero noise to one PSF."
    )


def mutate_swap_sides(case: Case) -> Optional[Case]:
    lines = case_lines(case)
    if lines is None:
        return None
    sizes = lines[1].split()
    if len(sizes) != 2:
        return None
    lines[1] = f"{sizes[1]} {sizes[0]}"
    lines[2], lines[3] = lines[3], lines[2]
    return rebuilt_case(
        case,
        "wa_mut_swap_sides",
        "_swap",
        lines,
        "Metamorphic: swapped the two memory operations; intersection is symmetric."
    )


def mutate_spacing(case: Case, rng: random.Random) -> Optional[Case]:
    lines = case_lines(case)
    if lines is None:
        return None

    def mutate_psf_spacing(psf: str) -> str:
        plus = rng.choice(["+", " + ", "    +    "])
        star = rng.choice(["*", " * ", "    *    "])
        # Avoid touching '-' because it appears in negative constants and line 1.
        return psf.replace("+", plus).replace("*", star)

    lines[2] = mutate_psf_spacing(lines[2])
    lines[3] = mutate_psf_spacing(lines[3])
    return rebuilt_case(
        case,
        "wa_mut_spacing",
        "_spacing",
        lines,
        "Metamorphic: changed whitespace around PSF operators."
    )


def mutate_split_simple_coefficients(case: Case, rng: random.Random) -> Optional[Case]:
    lines = case_lines(case)
    if lines is None:
        return None
    side = rng.choice([2, 3])
    psf = lines[side]

    # Split a simple coefficient prefix N*tail into A*tail + B*tail.
    match = re.search(r"(?<![A-Za-z0-9_])([+-]?\d+)\s*\*\s*([A-Za-z](?:\s*\*\s*[A-Za-z])*)", psf)
    if not match:
        return None
    coef = int(match.group(1))
    if abs(coef) < 2:
        return None
    tail = match.group(2)
    part = rng.randint(1, abs(coef) - 1)
    if coef < 0:
        part = -part
    rest = coef - part
    replacement = f"{part}*{tail} + {rest}*{tail}"
    psf = psf[:match.start()] + replacement + psf[match.end():]
    lines[side] = psf
    return rebuilt_case(
        case,
        "wa_mut_split_coeff",
        "_splitcoef",
        lines,
        "Metamorphic: split one coefficient into two equivalent terms."
    )


def mutate_case_preserving_expected(case: Case, rng: random.Random) -> List[Case]:
    candidates: List[Optional[Case]] = [
        mutate_add_common_invariant(case, rng),
        mutate_add_zero_noise(case, rng),
        mutate_swap_sides(case),
        mutate_spacing(case, rng),
        mutate_split_simple_coefficients(case, rng),
    ]
    result: List[Case] = []
    for candidate in candidates:
        if candidate is None:
            continue
        if validate_case_contract(candidate, allow_risky=False):
            continue
        result.append(candidate)
    return result


def wa_danger_score(case: Case) -> int:
    text = case.input_text
    score = 0
    for token in ["2147483647", "-2147483648", "2147483648"]:
        if token in text:
            score += 10
    for token in ["*i*i*i", "* i * i * i", "i*i*i", "i*i*i*i"]:
        if token in text:
            score += 8
    if case.expected == "maybe":
        score += 6
    if case.kind.startswith(("modular", "unknown", "mixed", "aggr_", "tl_")):
        score += 5
    if " + 1" in text or "+ 1" in text or "- 1" in text:
        score += 2
    return score


def save_failed_case(case: Case, save_dir: Optional[Path], prefix_text: str) -> None:
    if save_dir is None:
        return
    save_dir.mkdir(parents=True, exist_ok=True)
    stem = safe_file_stem(f"{prefix_text}_{case.kind}_{case.name}")
    (save_dir / f"{stem}.in").write_text(case.input_text, encoding="utf-8")
    (save_dir / f"{stem}.ans").write_text(case.expected + "\n", encoding="utf-8")
    (save_dir / f"{stem}.reason.txt").write_text(case.reason + "\n", encoding="utf-8")


def initial_wa_hunt_candidates(seed: int, random_count: int, include_risky: bool) -> List[Case]:
    rng = random.Random(seed ^ 0xFACEFEED)
    cases = collect_cases(seed, random_count, include_risky=include_risky, include_tl=False)
    for generator in [
        gen_aggressive_byte_window,
        gen_aggressive_induction_edges,
        gen_aggressive_modular_power_edges,
        gen_aggressive_common_cancel_edges,
    ]:
        cases.extend(list(generator(rng, random_count)))
    cases = deduplicate_cases(cases)
    cases.sort(key=wa_danger_score, reverse=True)
    return cases


def hunt_wa_cases(executable: str, args: argparse.Namespace) -> int:
    rng = random.Random(args.seed ^ 0xC0FFEE)
    frontier = initial_wa_hunt_candidates(args.seed, args.random_count_effective, args.include_risky)
    if args.shuffle:
        rng.shuffle(frontier)
    else:
        frontier.sort(key=wa_danger_score, reverse=True)
    if args.wa_max_candidates > 0:
        frontier = frontier[:args.wa_max_candidates]

    total_failed = 0
    total_executed = 0
    interesting: List[Case] = []

    for round_index in range(args.wa_rounds + 1):
        if not frontier:
            break
        if not validate_cases(frontier, args.validate_contract, args.include_risky):
            return 2

        print("=" * 96)
        print(f"WA hunter round {round_index}: {len(frontier)} candidate(s)")
        next_frontier: List[Case] = []
        started = time.perf_counter()

        for index, case in enumerate(frontier, 1):
            total_executed += 1
            ok, stdout, stderr, returncode, fail_reason, elapsed = run_solution(
                executable,
                case,
                args.timeout,
                args.allow_stderr,
                args.tl_limit,
                args.strict_output,
            )

            if not ok:
                total_failed += 1
                print_case_debug(case, stdout, stderr, returncode, fail_reason, elapsed)
                save_failed_case(case, args.save_fail_dir, f"wa_round{round_index}_{index:05d}")
                interesting.append(case)
                next_frontier.extend(mutate_case_preserving_expected(case, rng))
                if args.stop_on_fail:
                    return 1
            else:
                # Mutate a controlled fraction of passing but dangerous cases.
                probability = args.wa_mutation_rate
                if wa_danger_score(case) >= 15:
                    probability = min(1.0, probability * 2.0)
                if round_index < args.wa_rounds and rng.random() < probability:
                    next_frontier.extend(mutate_case_preserving_expected(case, rng))

            if args.progress != "off" and (index == 1 or index == len(frontier) or (args.progress_every > 0 and index % args.progress_every == 0)):
                elapsed_total = time.perf_counter() - started
                rate = index / elapsed_total if elapsed_total > 0 else 0.0
                print(
                    f"wa round={round_index} {index}/{len(frontier)} failed={total_failed} "
                    f"rate={rate:.1f}/s current=[{case.kind}] {case.name}",
                    flush=True,
                )

        if round_index >= args.wa_rounds:
            break

        for case in sorted(interesting[-args.wa_mutate_top:], key=wa_danger_score, reverse=True):
            next_frontier.extend(mutate_case_preserving_expected(case, rng))

        frontier = deduplicate_cases(next_frontier)
        frontier.sort(key=wa_danger_score, reverse=True)
        if args.wa_max_candidates > 0:
            frontier = frontier[:args.wa_max_candidates]

    print("=" * 96)
    print(f"WA hunter total: executed={total_executed}, failed={total_failed}")
    return 0 if total_failed == 0 else 1


def run_aggressive(executable: str, args: argparse.Namespace, seeds: Sequence[int], random_count: int) -> int:
    # Run the ordinary suite first, then both adaptive hunters.
    old_include_tl = args.include_tl
    old_shuffle = args.shuffle
    old_profile = args.profile

    args.include_tl = True
    args.shuffle = True
    args.profile = "brutal"
    args.random_count_effective = random_count

    status = run_normal_suite(executable, args, seeds, random_count)
    if status != 0 and args.stop_on_fail:
        return status

    print("=" * 96)
    print("Aggressive phase: TL hunter")
    tl_status = hunt_tl_cases(executable, args)
    if tl_status != 0 and args.stop_on_fail:
        return tl_status

    print("=" * 96)
    print("Aggressive phase: WA hunter")
    wa_status = hunt_wa_cases(executable, args)

    args.include_tl = old_include_tl
    args.shuffle = old_shuffle
    args.profile = old_profile

    return 0 if status == 0 and tl_status == 0 and wa_status == 0 else 1

Generator = Callable[[random.Random, int], Iterator[Case]]

FIXED_GENERATORS: List[Generator] = [
    gen_official_examples,
    gen_overlap,
    gen_two_iteration,
    gen_step_modulo,
    gen_parser,
    gen_normalization,
    gen_maybe,
    gen_case_sensitivity,
    gen_loop_edges,
    gen_large_constants,
    gen_nonlinear_induction,
    gen_mixed_induction_invariant,
    gen_submission_blockers,
    gen_nearest_induction_witness,
    gen_witness_candidate_quality,
    gen_global_gcd_no_hard,
    gen_solver_order_blockers,
    gen_n2_and_solver_contract_edges,
    gen_guess_boundary_edges,
    gen_empty_and_zero_psf_edges,
    gen_monotonic_threshold_edges,
    gen_zero_step_official,
    gen_invariant_modulo_no,
    gen_factor_sign_zero,
    gen_many_invariants,
    gen_size_boundaries,
    gen_long_whitespace,
    gen_complex_cancellation,
    gen_mixed_modulo_no,
    gen_interval_modulo_boundaries,
    gen_modular_residue_filter_hard,
    gen_unknown_residue_subgroup_hard,
    gen_quadratic_special_solver_hard,
    gen_zero_and_identity_structural_hard,
    gen_aggressive_byte_window,
    gen_aggressive_induction_edges,
    gen_aggressive_modular_power_edges,
    gen_aggressive_common_cancel_edges,
    gen_stress,
    gen_full_analysis_stress,
]

RANDOM_GENERATORS: List[Generator] = [
    gen_exhaustive_affine_small,
    gen_exhaustive_polynomial_small,
    gen_small_world_invariant_maybe,
    gen_random_modular_no,
    gen_random_exact,
    gen_random_linear_dense,
    gen_random_common_invariant,
    gen_random_equivalent,
    gen_random_maybe,
    gen_random_near_overlap,
]

RISKY_GENERATORS: List[Generator] = [gen_risky_contract, gen_risky_ub_sanitizer]
PERFORMANCE_GENERATORS: List[Generator] = [
    gen_tl_large_iteration_ranges,
    gen_tl_max_psf_shape,
    gen_tl_affine_geometry,
    gen_tl_affine_random,
    gen_tl_unknown_fast_paths,
    gen_tl_guess_adversarial,
    gen_tl_nonlinear_gcd_hard,
    gen_tl_monotonic_scan_adversarial,
    gen_tl_psf_max_valid_adversarial,
    gen_tl_full_analysis_stress,
]

PROFILE_RANDOM_COUNTS = {
    "smoke": 20,
    "standard": 120,
    "deep": 600,
    "brutal": 2000,
}


def collect_cases(seed: int, random_count: int, include_risky: bool, include_tl: bool) -> List[Case]:
    rng = random.Random(seed)
    cases: List[Case] = []
    for generator in FIXED_GENERATORS:
        cases.extend(list(generator(rng, random_count)))
    for generator in RANDOM_GENERATORS:
        cases.extend(list(generator(rng, random_count)))
    if include_tl:
        for generator in PERFORMANCE_GENERATORS:
            cases.extend(list(generator(rng, random_count)))
    if include_risky:
        for generator in RISKY_GENERATORS:
            cases.extend(list(generator(rng, random_count)))
    return cases


def run_solution(executable: str, case: Case, timeout: float,
                 allow_stderr: bool, tl_limit: Optional[float],
                 strict_output: bool) -> Tuple[bool, str, str, Optional[int], str, float]:
    started = time.perf_counter()
    try:
        completed = subprocess.run(
            [executable],
            input=case.input_text,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired as ex:
        elapsed = time.perf_counter() - started
        return False, ex.stdout or "", ex.stderr or "", None, "timeout", elapsed

    elapsed = time.perf_counter() - started
    stdout = completed.stdout
    stderr = completed.stderr

    if strict_output:
        # Final-submit mode: the statement forbids any extra output, including
        # local debug timing lines. Accept exactly one answer token.
        actual = stdout.strip()
        if stdout.count("\n") > 1 or actual not in {"yes", "no", "maybe"}:
            if completed.returncode == 0:
                return False, stdout, stderr, completed.returncode, "strict stdout check failed", elapsed
    else:
        # Local-debug mode: CLION_DEBUG builds may print an extra timing line
        # after the answer: "time elapsed:  0.000123". Ignore it so the harness
        # remains convenient during profiling.
        answer_lines = [
            line.strip()
            for line in stdout.splitlines()
            if line.strip() and not line.strip().startswith("time elapsed:")
        ]
        actual = answer_lines[0] if len(answer_lines) == 1 else "\n".join(answer_lines).strip()

    if completed.returncode != 0:
        return False, stdout, stderr, completed.returncode, "nonzero return code", elapsed
    if not allow_stderr and stderr:
        return False, stdout, stderr, completed.returncode, "stderr is not empty", elapsed
    if actual not in {"yes", "no", "maybe"}:
        return False, stdout, stderr, completed.returncode, "invalid stdout token", elapsed
    if actual != case.expected:
        return False, stdout, stderr, completed.returncode, "wrong answer", elapsed
    if tl_limit is not None and case.kind.startswith("tl_") and elapsed > tl_limit:
        return False, stdout, stderr, completed.returncode, f"TL check failed: {elapsed:.3f}s > {tl_limit:.3f}s", elapsed

    return True, stdout, stderr, completed.returncode, "ok", elapsed


def dump_cases(cases: Sequence[Case], dump_dir: Path) -> None:
    dump_dir.mkdir(parents=True, exist_ok=True)
    for index, case in enumerate(cases, 1):
        safe_kind = case.kind.replace("/", "_")
        safe_name = case.name.replace("/", "_")
        stem = f"{index:05d}_{safe_kind}_{safe_name}"
        (dump_dir / f"{stem}.in").write_text(case.input_text, encoding="utf-8")
        (dump_dir / f"{stem}.ans").write_text(case.expected + "\n", encoding="utf-8")
        (dump_dir / f"{stem}.reason.txt").write_text(case.reason + "\n", encoding="utf-8")


def print_case_debug(case: Case, stdout: str, stderr: str,
                     returncode: Optional[int], fail_reason: str, elapsed: Optional[float] = None) -> None:
    print("-" * 96)
    print(f"FAILED: [{case.kind}] {case.name}")
    print(f"Failure: {fail_reason}")
    print(f"Reason: {case.reason}")
    print(f"Expected: {case.expected!r}")
    if elapsed is not None:
        print(f"Elapsed: {elapsed:.6f}s")
    if returncode is None:
        print("Actual: TIMEOUT")
    else:
        print(f"Return code: {returncode}")
        if returncode is not None and returncode < 0:
            print(f"Signal: {-returncode}")
        print(f"Stdout raw: {stdout!r}")
        if stderr:
            print(f"Stderr raw: {stderr!r}")
    print("Input:")
    print(case.input_text, end="" if case.input_text.endswith("\n") else "\n")


def parse_seed_args(seed: int, seeds_text: str, seed_start: Optional[int], seed_count: int) -> List[int]:
    if seeds_text:
        result: List[int] = []
        for part in seeds_text.split(","):
            part = part.strip()
            if not part:
                continue
            result.append(int(part))
        if not result:
            raise ValueError("--seeds was provided but no valid seed was found")
        return result
    if seed_start is not None:
        return [seed_start + offset for offset in range(seed_count)]
    return [seed]


def filter_selected_cases(cases: List[Case], only: str) -> Tuple[List[Case], Optional[str]]:
    if not only:
        return cases, None
    selected = {part.strip() for part in only.split(",") if part.strip()}
    available = {case.kind for case in cases}
    unknown = selected - available
    if unknown:
        return cases, (
            f"Unknown generator kind(s): {', '.join(sorted(unknown))}\n"
            f"Available: {', '.join(sorted(available))}"
        )
    return [case for case in cases if case.kind in selected], None


def validate_cases(cases: Sequence[Case], mode: str, include_risky: bool) -> bool:
    if mode == "off":
        return True
    ok = True
    for case in cases:
        allow_risky = include_risky and case.kind.startswith("risky_")
        errors = validate_case_contract(case, allow_risky=allow_risky)
        if not errors:
            continue
        ok = False
        print("-" * 96, file=sys.stderr)
        print(f"CONTRACT VALIDATION FAILED: [{case.kind}] {case.name}", file=sys.stderr)
        print(f"Reason: {case.reason}", file=sys.stderr)
        for error in errors:
            print(f"  - {error}", file=sys.stderr)
        print("Input:", file=sys.stderr)
        print(case.input_text, end="" if case.input_text.endswith("\n") else "\n", file=sys.stderr)
        if mode == "warn":
            ok = True
    return ok


def format_duration(seconds: float) -> str:
    if seconds < 0 or seconds != seconds:
        return "?:??"

    total_seconds = int(seconds + 0.5)
    minutes, sec = divmod(total_seconds, 60)
    hours, minutes = divmod(minutes, 60)

    if hours > 0:
        return f"{hours:d}:{minutes:02d}:{sec:02d}"
    return f"{minutes:d}:{sec:02d}"


def format_progress_bar(done: int, total: int, width: int) -> str:
    if total <= 0:
        return "[" + "-" * width + "]"

    done = max(0, min(done, total))
    filled = int(width * done / total)
    if done < total and filled >= width:
        filled = width - 1

    return "[" + "#" * filled + "." * (width - filled) + "]"


def render_progress_line(
        seed: int,
        index: int,
        total: int,
        failed: int,
        current_kind: str,
        current_name: str,
        started: float,
        width: int,
) -> str:
    elapsed = time.perf_counter() - started
    rate = index / elapsed if elapsed > 0 else 0.0
    remaining = total - index
    eta = remaining / rate if rate > 0 else 0.0
    percent = 100.0 * index / total if total > 0 else 100.0
    bar = format_progress_bar(index, total, width)

    return (
        f"seed={seed} {bar} {index}/{total} "
        f"{percent:6.2f}% failed={failed} "
        f"rate={rate:6.1f}/s eta={format_duration(eta)} "
        f"current=[{current_kind}] {current_name}"
    )


def maybe_print_progress(
        seed: int,
        index: int,
        total: int,
        failed: int,
        case: Case,
        started: float,
        args: argparse.Namespace,
        force: bool = False,
) -> None:
    if args.progress == "off" or total <= 0:
        return

    should_print = force or index == 1 or index == total
    if not should_print and args.progress_every > 0 and index % args.progress_every == 0:
        should_print = True

    if not should_print:
        return

    line = render_progress_line(
        seed, index, total, failed, case.kind, case.name, started, args.progress_width
    )

    if args.progress == "bar" and sys.stdout.isatty():
        terminal_width = 140
        print("\r" + line[:terminal_width].ljust(terminal_width), end="", flush=True)
        if force or index == total:
            print()
    else:
        print(line, flush=True)


def run_cases(executable: str, cases: Sequence[Case], args: argparse.Namespace, seed: int) -> Tuple[int, int]:
    total = len(cases)
    failed = 0
    by_kind_total: Dict[str, int] = {}
    by_kind_failed: Dict[str, int] = {}
    slowest: List[Tuple[float, str, str]] = []
    started = time.perf_counter()

    for index, case in enumerate(cases, 1):
        by_kind_total[case.kind] = by_kind_total.get(case.kind, 0) + 1
        ok, stdout, stderr, returncode, fail_reason, elapsed = run_solution(
            executable, case, args.timeout, args.allow_stderr, args.tl_limit, args.strict_output
        )
        slowest.append((elapsed, case.kind, case.name))
        if not ok:
            failed += 1
            by_kind_failed[case.kind] = by_kind_failed.get(case.kind, 0) + 1
            maybe_print_progress(seed, index, total, failed, case, started, args, force=True)
            print_case_debug(case, stdout, stderr, returncode, fail_reason, elapsed)
            if args.save_fail_dir is not None:
                args.save_fail_dir.mkdir(parents=True, exist_ok=True)
                prefix = args.save_fail_dir / f"seed{seed}_{index:05d}_{case.kind}_{case.name}"
                prefix.with_suffix(".in").write_text(case.input_text, encoding="utf-8")
                prefix.with_suffix(".ans").write_text(case.expected + "\n", encoding="utf-8")
                prefix.with_suffix(".reason.txt").write_text(case.reason + "\n", encoding="utf-8")
            if args.stop_on_fail:
                print(f"Stopped after first failure at case #{index}/{total} for seed {seed}.")
                break
        else:
            maybe_print_progress(seed, index, total, failed, case, started, args)

    executed = sum(by_kind_total.values())
    print("=" * 96)
    print(
        f"Seed: {seed}, profile: {args.profile}, random_count_per_generator: {args.random_count_effective}, "
        f"include_tl: {args.include_tl}, include_risky: {args.include_risky}, strict_output: {args.strict_output}"
    )
    print(f"Total: {executed}, passed: {executed - failed}, failed: {failed}")
    print("By generator:")
    for kind in sorted(by_kind_total):
        f = by_kind_failed.get(kind, 0)
        print(f"  {kind:28s} {by_kind_total[kind] - f:5d}/{by_kind_total[kind]:5d} passed")
    if slowest:
        print("Slowest cases:")
        for elapsed, kind, name in sorted(slowest, reverse=True)[:args.show_slowest]:
            print(f"  {elapsed:8.4f}s  [{kind}] {name}")
    return failed, executed


def run_normal_suite(
        executable: Optional[str],
        args: argparse.Namespace,
        seeds: Sequence[int],
        random_count: int,
) -> int:
    total_failed = 0
    total_executed = 0

    for seed_index, seed in enumerate(seeds):
        cases = collect_cases(seed, random_count, args.include_risky, args.include_tl)
        cases, error = filter_selected_cases(cases, args.only)
        if error is not None:
            print(error, file=sys.stderr)
            return 2

        if args.shuffle:
            rng = random.Random(seed ^ 0xBAD5EED)
            rng.shuffle(cases)

        if not validate_cases(cases, args.validate_contract, args.include_risky):
            return 2

        if args.dump_dir is not None:
            dump_target = args.dump_dir if len(seeds) == 1 else args.dump_dir / f"seed_{seed}"
            dump_cases(cases, dump_target)
            print(f"Dumped {len(cases)} cases to {dump_target}")

        if not executable:
            if seed_index == 0:
                print("No executable was provided; generation/dump completed only.")
            continue

        if not os.path.exists(executable):
            print(f"Executable not found: {executable}", file=sys.stderr)
            return 2

        failed, executed = run_cases(executable, cases, args, seed)
        total_failed += failed
        total_executed += executed
        if failed and args.stop_on_fail:
            break

    if len(seeds) > 1 and executable:
        print("=" * 96)
        print(f"Multi-seed total: {total_executed}, passed: {total_executed - total_failed}, failed: {total_failed}")

    return 0 if total_failed == 0 else 1

def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Total PS-form task test harness")
    parser.add_argument("executable", nargs="?", help="Path to the compiled solution executable")
    parser.add_argument("--seed", type=int, default=1, help="Random seed")
    parser.add_argument("--seeds", default="", help="Comma-separated seed list, e.g. 1,2,3,42")
    parser.add_argument("--seed-start", type=int, default=None, help="First seed for a seed range")
    parser.add_argument("--seed-count", type=int, default=1, help="Number of seeds when --seed-start is used")
    parser.add_argument("--profile", choices=sorted(PROFILE_RANDOM_COUNTS), default="standard",
                        help="Predefined random test volume")
    parser.add_argument("--random-count", type=int, default=None,
                        help="Override number of cases per random generator")
    parser.add_argument("--timeout", type=float, default=1.0, help="Timeout per test in seconds")
    parser.add_argument("--tl-limit", type=float, default=1.0,
                        help="Maximum allowed runtime for tl_* cases, in seconds")
    parser.add_argument("--include-tl", action="store_true",
                        help="Include performance/TL cases within official-size inputs")
    parser.add_argument("--only", default="",
                        help="Comma-separated generator kinds to run, e.g. overlap,parser,random_exact,tl_iteration")
    parser.add_argument("--dump-dir", type=Path, default=None,
                        help="Optional directory where .in/.ans/.reason.txt files will be written")
    parser.add_argument("--save-fail-dir", type=Path, default=None,
                        help="Optional directory where failed .in/.ans/.reason.txt files will be saved")
    parser.add_argument("--stop-on-fail", action="store_true", help="Stop after first failed test")
    parser.add_argument("--include-risky", action="store_true",
                        help="Include robustness tests that may be outside the official input contract")
    parser.add_argument("--allow-stderr", action="store_true",
                        help="Do not fail if the program writes to stderr")
    parser.add_argument("--strict-output", action="store_true",
                        help="Fail on any extra stdout lines, including local 'time elapsed:' debug output")
    parser.add_argument("--shuffle", action="store_true",
                        help="Shuffle test execution order after generation")
    parser.add_argument("--validate-contract", choices=["off", "warn", "fail"], default="warn",
                        help="Validate generated tests against the task contract")
    parser.add_argument("--show-slowest", type=int, default=10,
                        help="Number of slowest cases to print in the summary")
    parser.add_argument("--progress", choices=["bar", "line", "off"], default="bar",
                        help="Show progress while running tests")
    parser.add_argument("--progress-every", type=int, default=100,
                        help="Refresh progress every N cases; use 1 for every case, 0 for only first/last/failures")
    parser.add_argument("--progress-width", type=int, default=32,
                        help="Width of the progress bar")
    parser.add_argument("--list-generators", action="store_true", help="List available generator kinds and exit")
    parser.add_argument("--hunt-tl", action="store_true",
                        help="Run model-guided TL hunting instead of the normal test suite")
    parser.add_argument("--hunt-rounds", type=int, default=2,
                        help="Number of mutation rounds after the initial TL-hunter grid")
    parser.add_argument("--hunt-keep", type=int, default=30,
                        help="How many slowest/interesting TL-hunter cases to keep")
    parser.add_argument("--hunt-mutate-top", type=int, default=10,
                        help="How many best cases are used as mutation parents per round")
    parser.add_argument("--hunt-near-factor", type=float, default=0.70,
                        help="Store cases whose runtime is at least this fraction of --tl-limit")
    parser.add_argument("--save-hunt-dir", type=Path, default=None,
                        help="Directory where slowest TL-hunter .in/.ans/.reason.txt files are saved")
    parser.add_argument("--hunt-max-candidates", type=int, default=1200,
                        help="Maximum TL-hunter candidates per round; 0 means unlimited")
    parser.add_argument("--hunt-wa", action="store_true",
                        help="Run adaptive WA hunting with metamorphic mutations instead of the normal test suite")
    parser.add_argument("--aggressive", action="store_true",
                        help="Run brutal normal suite, TL hunter, and WA hunter")
    parser.add_argument("--wa-rounds", type=int, default=2,
                        help="Number of WA mutation rounds after the initial frontier")
    parser.add_argument("--wa-max-candidates", type=int, default=2500,
                        help="Maximum WA-hunter candidates per round; 0 means unlimited")
    parser.add_argument("--wa-mutate-top", type=int, default=50,
                        help="How many recent failed/interesting cases are mutated per WA round")
    parser.add_argument("--wa-mutation-rate", type=float, default=0.15,
                        help="Probability of mutating a passing WA-hunter case")
    args = parser.parse_args(argv)

    random_count = args.random_count if args.random_count is not None else PROFILE_RANDOM_COUNTS[args.profile]
    args.random_count_effective = random_count

    try:
        seeds = parse_seed_args(args.seed, args.seeds, args.seed_start, args.seed_count)
    except ValueError as ex:
        print(str(ex), file=sys.stderr)
        return 2

    # Use the first seed for listing/dumping; actual execution can use many seeds.
    sample_cases = collect_cases(seeds[0], random_count, args.include_risky, args.include_tl)
    available_kinds = sorted({case.kind for case in sample_cases})
    if args.list_generators:
        print("Available generator kinds:")
        for kind in available_kinds:
            print(f"  {kind}")
        print("\nOptional groups:")
        print("  --include-tl     enables tl_iteration, tl_psf_shape, tl_affine_geometry, tl_affine_random, tl_unknown_fast, tl_guess_adversarial, tl_nonlinear_gcd_hard, tl_monotonic_scan_adversarial, tl_psf_max_valid_adversarial, tl_full_analysis_stress")
        print("  fixed targeted groups: nearest_induction_witness, witness_candidate_quality, global_gcd_no_hard, solver_order_blockers, n2_solver_contract_edges, guess_boundary_edges, empty_zero_psf_edges, monotonic_threshold_edges, modular_residue_filter_hard, unknown_residue_subgroup_hard, quadratic_special_solver_hard, zero_identity_structural_hard, full_analysis_stress")
        print("  --include-risky  enables risky_contract and risky_ub_sanitizer")
        print("  --strict-output  use for final-submit checks: no debug timing or extra stdout")
        print("  --hunt-tl        runs model-guided TL hunting: two-pointer, n2, guesser, monotonic, psf-shape, common-cancel")
        print("  --hunt-wa        runs adaptive WA hunting with metamorphic mutations")
        print("  --aggressive     runs brutal normal suite + TL hunter + WA hunter")
        return 0

    total_failed = 0
    total_executed = 0

    if args.hunt_tl:
        if not args.executable:
            print("--hunt-tl requires an executable", file=sys.stderr)
            return 2
        if not os.path.exists(args.executable):
            print(f"Executable not found: {args.executable}", file=sys.stderr)
            return 2
        return hunt_tl_cases(args.executable, args)

    if args.hunt_wa:
        if not args.executable:
            print("--hunt-wa requires an executable", file=sys.stderr)
            return 2
        if not os.path.exists(args.executable):
            print(f"Executable not found: {args.executable}", file=sys.stderr)
            return 2
        return hunt_wa_cases(args.executable, args)

    if args.aggressive:
        if not args.executable:
            print("--aggressive requires an executable", file=sys.stderr)
            return 2
        if not os.path.exists(args.executable):
            print(f"Executable not found: {args.executable}", file=sys.stderr)
            return 2
        return run_aggressive(args.executable, args, seeds, random_count)

    return run_normal_suite(args.executable, args, seeds, random_count)


if __name__ == "__main__":
    raise SystemExit(main())