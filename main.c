#pragma GCC optimize("O3")
#pragma GCC optimize("unroll-loops")

#define _POSIX_C_SOURCE 200809L // NOLINT(*-reserved-identifier)

#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <assert.h>
#include <iso646.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

// ------------------------ Typedefs ------------------------
typedef __int128_t i128;
typedef uint64_t u64;
typedef int64_t i64;
typedef int32_t i32;
typedef double f64;

// ------------------------ Constants ------------------------
#define infi (((i64) 1) << 60)
#define infc ((char)255)
#define prime_for_128 551369060952474343

// ------------------------ Numbers ------------------------
i128 pow_i64_to_i128_mod(i64 a, i64 power) {
    i128 v = 1;
    for (i64 i = 0; i < power; i++) v = (v * a) % prime_for_128;
    return v;
}

i64 abs_i64(i64 a) {
    return a < 0 ? -a : a;
}

i128 abs_i128(i128 a) {
    return a < 0 ? -a : a;
}

void swap_i64(i64 *l, i64 *r) {
    i64 v = *l;
    *l = *r;
    *r = v;
}

void swap_i128(i128 *l, i128 *r) {
    i128 v = *l;
    *l = *r;
    *r = v;
}


i128 gcd(i128 a, i128 b) {
    a = abs_i128(a), b = abs_i128(b);
    if (a < b) swap_i128(&a, &b);
    if (b == 0) return a;

    return gcd(b, a % b);
}

i128 mul_mod(i128 a, i128 b) {
    return ((a % prime_for_128) * (b % prime_for_128)) % prime_for_128;
}

// ------------------------ Str ------------------------
typedef struct Str {
    i64 len;
    char *data;
} Str;


typedef struct Value {
    Str str_value;
    i64 int_value;
    bool is_string;
} Value;


bool is_digit(const char c) {
    return '0' <= c and c <= '9';
}

bool is_number_str(const Str *str) {
    if (str->len == 0) return false;
    if (str->len == 1 and str->data[0] == '-') return false;

    for (i64 i = str->data[0] == '-' ? 1 : 0; i < str->len; i++)
        if (not is_digit(str->data[i]))
            return false;

    return true;
}

bool is_number(const Value *value) {
    return not value->is_string;
}

bool is_operation_str(const Str *str) {
    return str->len == 1 and (str->data[0] == '+' or str->data[0] == '-' or str->data[0] == '*');
}

bool is_operation(const Value *value) {
    return value->is_string and is_operation_str(&value->str_value);
}

bool is_variable_c(const char c) {
    return 'a' <= c and c <= 'z' or 'A' <= c and c <= 'Z';
}

bool is_variable_str(const Str *str) {
    return str->len == 1
           and (
               'a' <= str->data[0] and str->data[0] <= 'z'
               or 'A' <= str->data[0] and str->data[0] <= 'Z'
           );
}

bool is_variable(const Value *value) {
    return value->is_string and is_variable_str(&value->str_value);
}

// ------------------------ Nodes ------------------------
typedef struct ValueNode {
    Value value;
    struct ValueNode *next_node;
} ValueNode;

void free_value_node(const ValueNode *node) {
    if (node->value.str_value.data != NULL) free(node->value.str_value.data);
}

i64 get_value_as_i64(const ValueNode *node) {
    return node->value.int_value;
}

typedef struct TermNode {
    struct LinkedListOfValues *list_value;
    struct TermNode *next_node;
} TermNode;


// ------------------------ Linked Lists ------------------------
typedef struct LinkedListOfValues {
    ValueNode *head;
} LinkedListOfValues;

typedef struct LinkedListOfTerms {
    TermNode *head;
} LinkedListOfTerms;

void free_linked_list_of_values(const LinkedListOfValues *list) {
    ValueNode *cur = list->head;
    while (cur != NULL) {
        ValueNode *next = cur->next_node;

        free_value_node(cur);
        free(cur);

        cur = next;
    }
}

void free_linked_list_of_terms(const LinkedListOfTerms *list) {
    TermNode *cur = list->head;
    while (cur != NULL) {
        TermNode *next = cur->next_node;

        free_linked_list_of_values(cur->list_value);
        free(cur->list_value);
        free(cur);

        cur = next;
    }
}

ValueNode *get_last_value_node(const LinkedListOfValues *values) {
    ValueNode *cur = values->head;
    while (true) {
        if (cur->next_node == NULL)
            return cur;

        cur = cur->next_node;
    }
}

void push_back_linked_list(LinkedListOfValues *values, const Value *value) {
    ValueNode *next = calloc(1, sizeof(ValueNode));

    if (values->head != NULL) {
        ValueNode *last = get_last_value_node(values);
        last->next_node = next;
    } else {
        values->head = next;
    }

    next->value = *value;
    next->next_node = NULL;
}

void free_term_node(TermNode *node) {
    if (node == NULL) return;

    free_linked_list_of_values(node->list_value);
    free(node->list_value);
    free(node);
}


void remove_and_free_next_term(TermNode *node) {
    if (node == NULL or node->next_node == NULL) {
        return;
    }

    TermNode *next = node->next_node;
    node->next_node = next->next_node;

    free_term_node(next);
}


void add_value_to_term(const TermNode *term_node, i64 value) {
    ValueNode *last = get_last_value_node(term_node->list_value);

    assert(not last->value.is_string);
    last->value.int_value += value;
}

// ------------------------ Induction ------------------------
typedef struct Induction {
    char induction_name;
    i64 start, end, step;
} Induction;

// ------------------------ PsForm ------------------------
typedef struct PsForm {
    i64 mem_op_size;
    LinkedListOfTerms list;
} PsForm;

typedef enum ParserState {
    ParserNone,
    ParserNumber,
    ParserOther
} ParserState;

bool is_number_including_whitespaces(const char *data, i64 l, i64 r) {
    i64 i = l;
    bool have_digits = false;
    while (i <= r and data[i] == ' ') i++;
    if (i <= r and data[i] == '-') i++;
    while (i <= r and is_digit(data[i])) {
        have_digits = true;
        i++;
    }
    while (i <= r and data[i] == ' ') i++;
    return have_digits and i == r + 1;
}

void sub_parse_multiplication(const Str *str, i64 l_bound, i64 r_bound, LinkedListOfValues *values, bool neg) {
    ParserState state = ParserOther;
    i64 l = 0;
    i64 mul_value = 1;
    for (i64 r = l_bound; r <= r_bound; r++) {
        char c = str->data[r];
        if (c == ' ') continue;

        if (state == ParserNumber) {
            if (c == '-' or is_digit(c)) continue;
            if (c == '*') {
                char *out;
                mul_value *= strtoll(str->data + l, &out, 10);
                l = r + 1;
                state = ParserOther;
                continue;
            }
        }

        if (state == ParserOther) {
            if (c == '-' or is_digit(c)) {
                state = ParserNumber;
                l = r;
                r--;
                continue;
            }

            if (is_variable_c(c)) {
                const Str s = {1, calloc(2, sizeof(char))};
                s.data[0] = c;
                push_back_linked_list(values, &(Value){s, 0, true});
                l = r + 1;
                continue;
            }
        }
    }

    if (state == ParserNumber and l <= r_bound) {
        char *out;
        if (is_number_including_whitespaces(str->data, l, r_bound))
            mul_value *= strtoll(str->data + l, &out, 10);
    }

    if (neg) mul_value *= -1;

    push_back_linked_list(values, &(Value){{0, NULL}, mul_value, false});
}

void parse_ps_form(const Str *str, PsForm *form) {
    i64 l = 0;
    bool neg = false;
    TermNode *last = NULL;

    for (i64 r = 0; r <= str->len; r++) {
        bool is_end = r == str->len;
        bool is_delim = not is_end
                        and (str->data[r] == '+' or (str->data[r] == '-' and (r == 0 or str->data[r - 1] != '*')));

        if (is_end or is_delim) {
            if (r > l) {
                TermNode *node = calloc(1, sizeof(TermNode));
                node->list_value = calloc(1, sizeof(LinkedListOfValues));

                if (last == NULL) form->list.head = node;
                else last->next_node = node;

                last = node;
                sub_parse_multiplication(str, l, r - 1, last->list_value, neg);
            }

            if (is_delim) {
                neg = str->data[r] == '-';
                l = r + 1;
            }
        }
    }
}

void free_ps_form(const PsForm *form) {
    free_linked_list_of_terms(&form->list);
}

i64 get_rand64() {
    return ((i64) rand() << 32) | (i64) rand(); // NOLINT(*-msc50-cpp)
}

static u64 splitmix64(u64 x) {
    x += 0x9E3779B97F4A7C15ull;
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ull;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBull;
    x = x ^ (x >> 31);

    return x;
}

i64 i64_to_rand(const i64 value) {
    static u64 solt = 0;
    if (solt == 0) solt = (u64) get_rand64();

    return (i64) splitmix64(value + solt);
}


i64 calc_vars_hash_of_values(const LinkedListOfValues *values, bool include_numbers, char induction_name) {
    const ValueNode *cur = values->head;
    u64 hash = 0;
    while (cur != NULL) {
        if (is_operation(&cur->value)) {
            cur = cur->next_node;
            continue;
        }
        if (not include_numbers and is_number(&cur->value)) {
            cur = cur->next_node;
            continue;
        }
        if (is_variable(&cur->value) and cur->value.str_value.data[0] == induction_name) {
            cur = cur->next_node;
            continue;
        }

        i64 v = is_variable(&cur->value) ? cur->value.str_value.data[0] : get_value_as_i64(cur);
        hash += i64_to_rand(v);

        cur = cur->next_node;
    }

    return (i64) hash;
}


Str copy_str(const Str *str) {
    if (str->data == NULL) return (Str){0, NULL};

    const Str cpy_str = {str->len, calloc(str->len + 1, sizeof(char))};
    memcpy(cpy_str.data, str->data, str->len + 1);
    return cpy_str;
}

Value copy_value(const Value *value) {
    return (Value){copy_str(&value->str_value), value->int_value, value->is_string};
}

ValueNode *copy_value_node_recursively(const ValueNode *node) {
    if (node == NULL) return NULL;

    ValueNode *cpy_node = calloc(1, sizeof(ValueNode));
    cpy_node->value = copy_value(&node->value);
    cpy_node->next_node = copy_value_node_recursively(node->next_node);
    return cpy_node;
}

TermNode *copy_term_node_recursively(const TermNode *node) {
    if (node == NULL) return NULL;

    TermNode *new_head = calloc(1, sizeof(TermNode));
    new_head->list_value = calloc(1, sizeof(LinkedListOfValues));
    new_head->next_node = copy_term_node_recursively(node->next_node);

    new_head->list_value->head = copy_value_node_recursively(node->list_value->head);

    return new_head;
}

TermNode *get_last_term_node(TermNode *head) {
    while (true) {
        if (head->next_node == NULL) return head;
        head = head->next_node;
    }
}

typedef struct TermInfo {
    i64 induction_power;
    i64 scalar;
    bool has_unknown;
} TermInfo;

TermInfo get_term_info(const TermNode *term, char induction_name) {
    TermInfo info = {0, 1, false};
    ValueNode *node = term->list_value->head;
    while (node != NULL) {
        if (is_variable(&node->value)) {
            bool is_induction = node->value.str_value.data[0] == induction_name;
            info.induction_power += is_induction;
            info.has_unknown |= not is_induction;
        }

        if (is_number(&node->value))
            info.scalar *= get_value_as_i64(node);

        node = node->next_node;
    }

    return info;
}

// ------------------------ MemoryRangeState ------------------------
typedef struct MemoryRangeState {
    Induction induction;
    PsForm ps_form;
    i64 current_induction_value;
} MemoryRangeState;

typedef struct PsFormDiff {
    i128 free_coefficient;
    bool has_unknown;
    i128 g;
} PsFormDiff;


void add_ps_form_to_difference(const PsForm *ps_form, PsFormDiff *diff, char induction_name, i64 induction_value,
                               i64 sign) {
    TermNode *cur = ps_form->list.head;
    while (cur != NULL) {
        const TermInfo info = get_term_info(cur, induction_name);

        i128 coefficient = mul_mod(
            mul_mod(sign, info.scalar),
            pow_i64_to_i128_mod(induction_value, info.induction_power)
        );
        if (info.has_unknown and coefficient != 0) {
            diff->has_unknown = true;
            diff->g = gcd(diff->g, coefficient);
        } else {
            diff->free_coefficient += coefficient;
        }

        cur = cur->next_node;
    }
}


// ------------------------ InputData ------------------------
typedef struct InputData {
    Induction induction;
    PsForm first_ps_form;
    PsForm second_ps_form;
} InputData;

void free_input_data(const InputData *input) {
    free_ps_form(&input->first_ps_form);
    free_ps_form(&input->second_ps_form);
}

// ------------------------ Segment ------------------------
typedef struct Segment {
    i64 left, right;
} Segment;

// ------------------------ Algorithm ------------------------
typedef enum Result {
    ResultIntersection,
    ResultNoIntersection,
    ResultUnknown
} Result;

typedef struct MemRangeIterator {
    MemoryRangeState mem_rng_state;
} MemRangeIterator;


i64 get_iterations_count(const Induction *induction) {
    if (induction->step == 0) return 0;

    i64 start = induction->start;
    i64 end = induction->end;
    i64 step = induction->step;

    if (start < end && step < 0) return 0;
    if (start > end && step > 0) return 0;

    i64 distance = abs_i64(end - start);
    i64 step_abs = abs_i64(step);
    return (i64) (distance / step_abs + 1);
}

i64 get_last_induction_value(const Induction *induction) {
    i64 count = get_iterations_count(induction);

    assert(count > 0);

    return induction->start + (count - 1) * induction->step;
}

MemRangeIterator make_forward_iterator(const MemoryRangeState *state) {
    MemRangeIterator iterator = {*state};
    iterator.mem_rng_state.current_induction_value = state->induction.start;
    return iterator;
}

MemRangeIterator make_reverse_iterator(const MemoryRangeState *state) {
    MemRangeIterator iterator = {*state};
    iterator.mem_rng_state.current_induction_value = get_last_induction_value(&state->induction);
    return iterator;
}

void iterator_next_state(MemRangeIterator *iterator) {
    iterator->mem_rng_state.current_induction_value += iterator->mem_rng_state.induction.step;
}

void iterator_prev_state(MemRangeIterator *iterator) {
    iterator->mem_rng_state.current_induction_value -= iterator->mem_rng_state.induction.step;
}

bool is_iterator_out_of_range(const MemRangeIterator *iterator) {
    i64 l = iterator->mem_rng_state.induction.start;
    i64 r = iterator->mem_rng_state.induction.end;
    if (l >= r) swap_i64(&l, &r);

    i64 v = iterator->mem_rng_state.current_induction_value;

    return not(l <= v and v <= r);
}

i128 pos_mod(i128 a, i128 mod) {
    return ((a % mod) + mod) % mod;
}

bool is_have_modulo_in_range(i128 offset, i128 mod, i128 l, i128 r) {
    assert(mod != 0);

    if (l > r) swap_i128(&l, &r);
    mod = abs_i128(mod);

    i128 first_left = l + pos_mod(pos_mod(offset, mod) - pos_mod(l, mod), mod);
    return first_left <= r;
}

Result gcd_analize(const MemoryRangeState *rng1, const MemoryRangeState *rng2) {
    // addr1 in [addr2 - s1 + 1, addr2 + s2 - 1]
    // D = addr1 - addr2, so lets sub by addr2
    // => D in [1 - s1, s2 - 1] => yes/maybe

    PsFormDiff diff = {0,false, 0};
    add_ps_form_to_difference(&rng1->ps_form, &diff, rng1->induction.induction_name, rng1->current_induction_value, 1);
    add_ps_form_to_difference(&rng2->ps_form, &diff, rng2->induction.induction_name, rng2->current_induction_value, -1);


    i64 l = 1 - rng1->ps_form.mem_op_size;
    i64 r = rng2->ps_form.mem_op_size - 1;

    if (not diff.has_unknown) {
        return l <= diff.free_coefficient and diff.free_coefficient <= r
                   ? ResultIntersection
                   : ResultNoIntersection;
    }

    return is_have_modulo_in_range(diff.free_coefficient, diff.g, l, r)
               ? ResultUnknown
               : ResultNoIntersection;
}

void simplify_values_inner_coefficients(LinkedListOfValues *values) {
    i64 coef = 1;
    ValueNode *prev = NULL;
    ValueNode *node = values->head;
    while (node != NULL) {
        if (is_number(&node->value)) {
            coef *= get_value_as_i64(node);
            ValueNode *next_node = node->next_node;
            if (prev != NULL) {
                prev->next_node = node->next_node;

                free_value_node(node);
                free(node);
            } else {
                ValueNode *head_next_node = values->head->next_node;
                free_value_node(values->head);
                free(values->head);
                values->head = head_next_node;
            }
            node = next_node;
            continue;
        }

        prev = node;
        node = node->next_node;
    }

    ValueNode *last =
            *(values->head != NULL ? &get_last_value_node(values)->next_node : &values->head)
            = calloc(1, sizeof(ValueNode));

    last->value = (Value){{0, NULL}, coef, false};
}

void simplify_ps_form_inner_coefficients(const PsForm *ps_form) {
    const TermNode *i = ps_form->list.head;
    while (i != NULL) {
        simplify_values_inner_coefficients(i->list_value);
        i = i->next_node;
    }
}

void simplify_ps_form_term_coefficients(const PsForm *ps_form) {
    TermNode *i = ps_form->list.head;
    while (i != NULL) {
        i64 i_hash = calc_vars_hash_of_values(i->list_value, false, '\0');

        TermNode *j_prev = i;
        TermNode *j = i->next_node;
        while (j != NULL) {
            i64 j_hash = calc_vars_hash_of_values(j->list_value, false, '\0');
            if (i_hash == j_hash) {
                add_value_to_term(i, get_value_as_i64(get_last_value_node(j->list_value)));
                remove_and_free_next_term(j_prev);
                j = j_prev;
            }

            j_prev = j;
            j = j->next_node;
        }

        i = i->next_node;
    }
}

void remove_zeroes(PsForm *ps_form) {
    TermNode **cur = &ps_form->list.head;

    while (*cur != NULL) {
        TermNode *node = *cur;
        const ValueNode *last = get_last_value_node(node->list_value);

        if (is_number(&last->value) and get_value_as_i64(last) == 0) {
            *cur = node->next_node;
            free_term_node(node);
        } else {
            cur = &node->next_node;
        }
    }
}

void simplify_ps_form(PsForm *ps_form) {
    simplify_ps_form_inner_coefficients(ps_form);
    simplify_ps_form_term_coefficients(ps_form);
    remove_zeroes(ps_form);
}

void substitute_induction_in_values(ValueNode *head, i64 v, char induction_name) {
    ValueNode *cur = head;
    while (cur != NULL) {
        if (is_variable(&cur->value) and cur->value.str_value.data[0] == induction_name) {
            free_value_node(cur);
            cur->value = (Value){{0,NULL}, v,false};
        }
        cur = cur->next_node;
    }
}

void substitute_induction_in_terms(TermNode *head, i64 v, char induction_name) {
    TermNode *cur = head;
    while (cur != NULL) {
        substitute_induction_in_values(cur->list_value->head, v, induction_name);
        cur = cur->next_node;
    }
}

PsForm unite_ranges_into_ps_form_and_substitute_inductions(const MemoryRangeState *rng1, const MemoryRangeState *rng2) {
    TermNode *head1 = copy_term_node_recursively(rng1->ps_form.list.head);
    TermNode *head2 = copy_term_node_recursively(rng2->ps_form.list.head);
    TermNode *cur2 = head2;
    while (cur2 != NULL) {
        ValueNode *last = get_last_value_node(cur2->list_value);
        if (is_number(&last->value)) {
            last->value.int_value = -get_value_as_i64(last);
        }
        cur2 = cur2->next_node;
    }

    substitute_induction_in_terms(head1, rng1->current_induction_value, rng1->induction.induction_name);
    substitute_induction_in_terms(head2, rng2->current_induction_value, rng2->induction.induction_name);

    *(head1 == NULL ? &head1 : &get_last_term_node(head1)->next_node) = head2;
    const PsForm result = {rng1->ps_form.mem_op_size, {head1}};
    return result;
}

bool is_number_value(const PsForm *united) {
    return united->list.head != NULL
           and united->list.head->next_node == NULL
           and united->list.head->list_value != NULL
           and united->list.head->list_value->head != NULL
           and is_number(&united->list.head->list_value->head->value);
}

i64 get_delta(const MemoryRangeState *state1, const MemoryRangeState *state2, bool *is_num_value) {
    PsForm united = unite_ranges_into_ps_form_and_substitute_inductions(state1, state2);
    simplify_ps_form(&united);

    if (not is_number_value(&united)) {
        free_ps_form(&united);
        *is_num_value = false;
        return infi;
    }

    *is_num_value = true;
    i64 v = get_value_as_i64(united.list.head->list_value->head);
    free_ps_form(&united);
    return v;
}

i64 try_evaluate_number(const MemoryRangeState *rng1, const MemoryRangeState *rng2, bool *success) {
#error
}

Result cmp_memory_ranges_state(const MemoryRangeState *rng1, const MemoryRangeState *rng2) {
    Result gcd_analize_result = gcd_analize(rng1, rng2);
    if (gcd_analize_result == ResultIntersection) return ResultIntersection;
    if (gcd_analize_result == ResultNoIntersection) return ResultNoIntersection;

    bool success;
    i64 v = try_evaluate_number(rng1, rng2, &success);

    if (success) {
        i64 l = 1 - rng1->ps_form.mem_op_size;
        i64 r = rng2->ps_form.mem_op_size - 1;
        return l <= v and v <= r ? ResultIntersection : ResultNoIntersection;
    }

    assert(gcd_analize_result == ResultUnknown);
    return gcd_analize_result;
}

Result solve_in_common(const MemoryRangeState state1, const MemoryRangeState state2) {
    MemRangeIterator iterator1 = {state1};

    // cnt(yes) != 0                            ==> ResultIntersection
    // cnt(no) == total                         ==> ResultNoIntersection
    // cnt(yes) == 0 and cnt(no) != total ==>
    // cnt(maybe) != 0                          ==> ResultUnknown

    bool maybe_was_at_once = false;
    while (not is_iterator_out_of_range(&iterator1)) {
        MemRangeIterator iterator2 = {state2};
        while (not is_iterator_out_of_range(&iterator2)) {
            const Result cmp = cmp_memory_ranges_state(&iterator1.mem_rng_state, &iterator2.mem_rng_state);

            if (cmp == ResultIntersection)
                return ResultIntersection;

            maybe_was_at_once |= cmp == ResultUnknown;


            iterator_next_state(&iterator2);
        }
        iterator_next_state(&iterator1);
    }

    return maybe_was_at_once ? ResultUnknown : ResultNoIntersection;
}

typedef enum MonotonicInfo {
    MonotonicInc,
    MonotonicDec,
    MonotonicUnknownOrNo
} MonotonicInfo;

typedef struct SortedIterator {
    MemRangeIterator iterator;
    bool forward;
} SortedIterator;

SortedIterator make_sorted_iterator(const MemoryRangeState *state, const MonotonicInfo info) {
    if (info == MonotonicInc)
        return (SortedIterator){make_forward_iterator(state), true};

    return (SortedIterator){make_reverse_iterator(state), false};
}

void sorted_iterator_advance(SortedIterator *iterator) {
    if (iterator->forward) iterator_next_state(&iterator->iterator);
    else iterator_prev_state(&iterator->iterator);
}

bool is_sorted_iterator_out_of_range(const SortedIterator *iterator) {
    return is_iterator_out_of_range(&iterator->iterator);
}

MonotonicInfo get_monotonic_info(const MemoryRangeState *state) {
    MemRangeIterator iterator1 = {*state};
    i64 sign = 0;
    while (true) {
        if (is_iterator_out_of_range(&iterator1)) break;

        MemRangeIterator iterator2 = iterator1;
        iterator_next_state(&iterator2);

        if (is_iterator_out_of_range(&iterator2)) break;

        PsForm united = unite_ranges_into_ps_form_and_substitute_inductions(
            &iterator2.mem_rng_state,
            &iterator1.mem_rng_state
        );
        simplify_ps_form(&united);

        if (united.list.head == NULL) {
            free_ps_form(&united);
            iterator_next_state(&iterator1);
            continue;
        }
        if (not is_number_value(&united)) {
            free_ps_form(&united);
            return MonotonicUnknownOrNo;
        }
        i64 v = get_value_as_i64(united.list.head->list_value->head);
        free_ps_form(&united);
        if (v < 0 and sign > 0) return MonotonicUnknownOrNo;
        if (v > 0 and sign < 0) return MonotonicUnknownOrNo;
        sign = v < 0 ? -1 : 1;
        iterator_next_state(&iterator1);
    }

    return sign >= 0 ? MonotonicInc : MonotonicDec;
}

Result try_solve_two_pointer(const MemoryRangeState *state1, const MemoryRangeState *state2, MonotonicInfo info1,
                             MonotonicInfo info2, bool *success) {
    SortedIterator it1 = make_sorted_iterator(state1, info1);
    SortedIterator it2 = make_sorted_iterator(state2, info2);


    *success = true;
    while (not is_sorted_iterator_out_of_range(&it1) and not is_sorted_iterator_out_of_range(&it2)) {
        bool is_num;
        i64 delta = get_delta(&it1.iterator.mem_rng_state, &it2.iterator.mem_rng_state, &is_num);
        if (not is_num) {
            *success = false;
            return ResultUnknown;
        }
        assert(is_num);

        const Result cmp = cmp_memory_ranges_state(&it1.iterator.mem_rng_state, &it2.iterator.mem_rng_state);
        if (cmp == ResultIntersection) return ResultIntersection;

        i64 l = 1 - state1->ps_form.mem_op_size;
        i64 r = state2->ps_form.mem_op_size - 1;

        if (delta < l) sorted_iterator_advance(&it1);
        else if (delta > r) sorted_iterator_advance(&it2);
        else return ResultIntersection;
    }

    return ResultNoIntersection;
}

Result check_intersection(const InputData *input_data) {
    if (input_data->induction.step == 0)
        return ResultUnknown;

    const MemoryRangeState state1 = {input_data->induction, input_data->first_ps_form, input_data->induction.start};
    const MemoryRangeState state2 = {input_data->induction, input_data->second_ps_form, input_data->induction.start};

    MonotonicInfo info1 = get_monotonic_info(&state1);
    MonotonicInfo info2 = get_monotonic_info(&state2);
    if (info1 != MonotonicUnknownOrNo and info2 != MonotonicUnknownOrNo) {
        bool success;
        Result res = try_solve_two_pointer(&state1, &state2, info1, info2, &success);
        if (success) return res;
    }

    return solve_in_common(state1, state2);
}


// ------------------------ Input ------------------------
void remove_spaces(Str *str) {
    char *data = calloc(str->len + 1, sizeof(char));
    i64 len = 0;

    for (i64 i = 0; i < str->len; i++) {
        if (str->data[i] != ' ') {
            data[len++] = str->data[i];
        }
    }

    data[len] = '\0';
    free(str->data);
    str->data = data;
    str->len = len;
}

InputData input(void) {
    Induction induction;
    scanf("%c %ld %ld %ld\n", &induction.induction_name, &induction.start, &induction.end, &induction.step);

    PsForm first_form;
    PsForm second_form;
    scanf("%ld %ld\n", &first_form.mem_op_size, &second_form.mem_op_size);
    const LinkedListOfTerms list1 = {NULL};
    const LinkedListOfTerms list2 = {NULL};
    first_form.list = list1;
    second_form.list = list2;

    Str ps_form_1_str = {0, NULL};
    getline(&ps_form_1_str.data, (size_t *) &ps_form_1_str.len, stdin);
    ps_form_1_str.len = (i64) strlen(ps_form_1_str.data) - 1;
    ps_form_1_str.data[ps_form_1_str.len] = '\0';
    Str ps_form_2_str = {0, NULL};
    getline(&ps_form_2_str.data, (size_t *) &ps_form_2_str.len, stdin);
    ps_form_2_str.len = (i64) strlen(ps_form_2_str.data) - 1;
    ps_form_2_str.data[ps_form_2_str.len] = '\0';

    remove_spaces(&ps_form_1_str);
    remove_spaces(&ps_form_2_str);

    parse_ps_form(&ps_form_1_str, &first_form);
    parse_ps_form(&ps_form_2_str, &second_form);

    simplify_ps_form(&first_form);
    simplify_ps_form(&second_form);

    free(ps_form_1_str.data);
    free(ps_form_2_str.data);

    return (InputData){induction, first_form, second_form};
}


// ------------------------ Main ------------------------
signed main(void) {
    const InputData input_data = input();

#ifdef CLION_DEBUG
    struct timespec start, end;
    clock_gettime(CLOCK_MONOTONIC, &start);
#endif

    const Result res = check_intersection(&input_data);
    printf("%s\n", res == ResultIntersection ? "yes" : res == ResultNoIntersection ? "no" : "maybe");

    free_input_data(&input_data);

#ifdef CLION_DEBUG
    clock_gettime(CLOCK_MONOTONIC, &end);
    f64 elapsed = (f64) (end.tv_sec - start.tv_sec) + (f64) (end.tv_nsec - start.tv_nsec) / 1e9;
    printf("%s %lf\n", "time elapsed: ", elapsed);
#endif

    return 0;
}
