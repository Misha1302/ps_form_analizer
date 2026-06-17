# PS-form Memory Dependence Analyzer

A standalone C17 program that classifies whether two parametric memory accesses can overlap across iterations of a loop.

The analyzer was developed for the 2026 MCST internship selection task in the **LLVM compiler** track. According to the organizer's final results, the solution ranked first, received the only **5.0/5.0** score, and was the only submission that passed all **104 official tests**.

> **Status:** contest and research implementation. The repository contains a command-line solver and an extensive post-selection test harness; it is not packaged as a reusable library.

## Problem model

The input describes:

- one induction variable and its arithmetic progression;
- two memory-operation sizes;
- two address expressions written as PS-forms;
- any number of loop-invariant integer variables.

For an induction-value set `I`, invariant assignment `x`, address functions `F` and `G`, and access sizes `s1` and `s2`, two operations overlap when there are `i1, i2 ∈ I` such that

```text
[F(i1, x), F(i1, x) + s1 - 1]
```

intersects

```text
[G(i2, x), G(i2, x) + s2 - 1].
```

Equivalently, for `D = F(i1, x) - G(i2, x)`, overlap is possible when

```text
1 - s1 <= D <= s2 - 1.
```

The two accesses may use **different loop iterations**. Checking only `F(i, x)` against `G(i, x)` is therefore insufficient.

## Output semantics

The program prints exactly one of:

- `yes` — for every assignment of invariant variables, at least one pair of loop iterations overlaps;
- `no` — no assignment of invariant variables and no pair of loop iterations can overlap;
- `maybe` — some invariant assignments allow an overlap while others do not, or the conservative solver cannot close the proof with an applicable exact strategy.

The implementation is designed to be conservative:

- a concrete or universally valid overlap is required before returning `yes`;
- a proof of disjointness is required before returning `no`;
- an unresolved case falls back to `maybe` rather than a guess.

## Input format

Each run reads one test case from standard input:

```text
<induction-variable> <start> <end> <step>
<first-access-size> <second-access-size>
<first-PS-form>
<second-PS-form>
```

Example:

```text
i 0 99 1
8 8
A + 8000*x + 8*i
A + 8000*x + 8*i + 80
```

Output:

```text
yes
```

The conflict exists across different iterations because an offset of 80 bytes is reachable as `8 * (i1 - i2)`.

### PS-form syntax

A PS-form is a sum of products:

```text
A + 8000*x + 8*i
2*x*y - 3*i + 17
i*i + 3*i + 1
```

Supported syntax:

- signed decimal integer constants;
- single-letter variables `a`-`z` and `A`-`Z`;
- case-sensitive variable names;
- multiplication with `*`;
- addition and subtraction with `+` and `-`;
- ordinary spaces between tokens;
- repeated factors such as `i*i` for a square.

The variable named on the first input line is the induction variable. Every other variable is treated as a loop-invariant integer.

Not supported:

- parentheses;
- division;
- exponent notation;
- multi-character identifiers;
- general expression-language syntax outside sums of products.

For the clarified zero-step case used by the harness, `step == 0` is expected together with `start == end`.

## Build

### Submission-compatible GCC build

The direct GCC command is the canonical way to produce a binary with strict one-line output:

```bash
gcc -O2 -std=c17 \
  -Wall -Wextra -Wshadow -Wconversion -Wno-unused-parameter \
  main.c -o psf
```

The implementation uses GNU/POSIX facilities, including `__int128`, `getline`, and GCC optimization pragmas. A GNU-compatible compiler on a Unix-like system is therefore expected.

### CMake development build

The repository also contains a CMake configuration:

```bash
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build --parallel
./build/LLVM
```

CMake 4.0 or newer is required by the current `CMakeLists.txt`.

The checked-in CMake target currently defines `CLION_DEBUG` unconditionally. That path enables debug timing output and the debug optimization pragma, so use the direct GCC build above for judge-compatible output or `--strict-output` harness runs.

## Run

From a file:

```bash
./psf < test.in
```

Inline:

```bash
printf 'i 0 99 1\n8 8\nA + 8000*x + 8*i\nA + 8000*x + 8*i + 80\n' | ./psf
```

Expected output:

```text
yes
```

## Solver architecture

The solver is a portfolio of increasingly expensive or less complete strategies.

### 1. Parsing and normalization

Each address expression is parsed as a linked list of monomials. Normalization then:

- folds numeric factors into one coefficient;
- merges monomials with the same symbolic part;
- treats factor order inside a product as commutative;
- preserves repeated variables;
- removes zero-coefficient terms.

This allows forms such as `x + x`, `2*x`, `x*y + y*x`, and `x - x` to be compared semantically rather than only syntactically.

### 2. Difference and byte-window analysis

The core problem is reduced to the difference

```text
F(i1, x) - G(i2, x)
```

and the byte-overlap interval

```text
[1 - s1, s2 - 1].
```

### 3. Cheap global proofs

Before iteration-based analysis, the solver attempts:

- numeric range separation;
- reachable-residue checks over several small moduli;
- a common-GCD congruence abstraction for unknown symbolic coefficients.

These passes can prove many large `no` cases without enumerating the loop domain.

### 4. Exact affine analysis

When the relevant difference is affine in two iteration indices, the solver counts integer lattice points inside the iteration rectangle. It uses a `floor_sum`-style algorithm instead of enumerating every pair.

### 5. Monotonic two-pointer scan

If both numeric address sequences are provably monotonic, they are traversed in sorted order with a merge-like two-pointer algorithm.

### 6. Cost-guarded exhaustive fallback

For sufficiently small domains, the solver checks all iteration pairs and aggregates exact `yes`, `no`, and unresolved pair results.

### 7. One-sided witness search

For harder numeric cases, a bounded heuristic searches candidate iteration pairs. Every candidate is verified exactly before it can prove `yes`. Failure to find a witness never proves `no`.

### 8. Conservative fallback

If no strategy proves a complete result, the solver returns `maybe`.

## Test harness

`psf_total_harness_v3.py` is a Python 3 generator and runner for the solver. It includes:

- fixed regression cases;
- parser and normalization cases;
- exact-oracle generation for small invariant-free domains;
- constructive `yes`, `no`, and `maybe` cases;
- byte-range boundary tests;
- positive, negative, and zero-step loop cases;
- modular and nonlinear cases;
- multi-seed randomized testing;
- metamorphic wrong-answer hunting;
- model-guided time-limit hunting;
- strict stdout and per-case timeout checks;
- preservation of failing inputs and expected answers.

List available generator groups:

```bash
python3 psf_total_harness_v3.py --list-generators
```

Run the standard suite:

```bash
python3 psf_total_harness_v3.py ./psf \
  --profile standard \
  --strict-output \
  --validate-contract fail
```

Run a larger multi-seed suite with performance cases:

```bash
python3 psf_total_harness_v3.py ./psf \
  --profile deep \
  --include-tl \
  --seed-start 1 \
  --seed-count 5 \
  --strict-output \
  --validate-contract warn
```

Run the specialized search modes:

```bash
python3 psf_total_harness_v3.py ./psf --hunt-tl
python3 psf_total_harness_v3.py ./psf --hunt-wa
python3 psf_total_harness_v3.py ./psf --aggressive
```

Generate test files without running a binary:

```bash
python3 psf_total_harness_v3.py \
  --profile deep \
  --dump-dir generated-tests
```

`run_tester.sh` is an author-local orchestration wrapper. Its aggressive stage currently references `psf_total_harness_v6_aggressive.py`, which is not committed to this repository. For a self-contained and reproducible run, invoke `psf_total_harness_v3.py` directly as shown above.

## Repository layout

```text
.
├── main.c                       # Analyzer implementation
├── psf_total_harness_v3.py      # Generative, metamorphic, and performance harness
├── run_tester.sh                # Local multi-stage test wrapper
├── CMakeLists.txt               # Development CMake configuration
├── LICENSE                      # Apache License 2.0
└── README.md
```

## Current limitations

- The code is a standalone single-case CLI, not a stable library API.
- The parser intentionally accepts only the original PS-form sum-of-products language.
- The solver is conservative but incomplete; `maybe` is a valid outcome for unresolved symbolic cases.
- Some exact strategies apply only to specific algebraic shapes.
- Cost guards intentionally prevent quadratic or linear scans on excessively large estimated workloads.
- The implementation is tied to GNU/POSIX compiler facilities and is not portable ISO C17.
- The post-selection harness explores cases beyond the official 104-test suite; an official full score is not a claim of completeness over every generated extension.

## License

Licensed under the [Apache License 2.0](LICENSE).
