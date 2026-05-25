// The solution parses addresses as PS-forms, normalizes them, and compares
// memory ranges through the difference addr1 - addr2.
//
// If the difference is fully numeric, intersection is checked exactly.
// If unknown invariant variables remain, a gcd-based residue test proves
// disjointness when possible; otherwise the pair is treated as unknown.
//
// The main solver is conservative: it returns "yes" only for a proven
// intersection, "no" only when all relevant pairs are proved disjoint, and
// "maybe" when invariant variables prevent an exact decision.
//
// For monotonic numeric address sequences, a two-pointer scan is used;
// otherwise the solver falls back to checking all iteration pairs.

#ifdef CLION_DEBUG
#pragma GCC optimize("O0")
#else
#pragma GCC optimize("O3")
#pragma GCC optimize("unroll-loops")
#endif


#define _POSIX_C_SOURCE 200809L // NOLINT(*-reserved-identifier)

#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <assert.h>
#include <iso646.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

// ------------------------ Type aliases ------------------------
typedef __int128_t i128;
typedef uint64_t u64;
typedef int64_t i64;
typedef double f64;

// ------------------------ Data model ------------------------
typedef struct Str {
    i64 len;
    char *data;
} Str;

typedef struct Value {
    Str str_value;
    i64 int_value;
    bool is_string;
} Value;

typedef struct ValueNode {
    Value value;
    struct ValueNode *next_node;
} ValueNode;

typedef struct TermNode {
    struct LinkedListOfValues *list_value;
    struct TermNode *next_node;
} TermNode;

typedef struct LinkedListOfValues {
    ValueNode *head;
} LinkedListOfValues;

typedef struct LinkedListOfTerms {
    TermNode *head;
} LinkedListOfTerms;

typedef struct Induction {
    char induction_name;
    i64 start, end, step;
} Induction;

typedef struct PsForm {
    i64 mem_op_size;
    LinkedListOfTerms list;
} PsForm;

typedef struct TermInfo {
    i64 induction_power;
    i64 scalar;
    bool has_unknown;
} TermInfo;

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

typedef struct InputData {
    Induction induction;
    PsForm first_ps_form;
    PsForm second_ps_form;
} InputData;

typedef struct MemRangeIterator {
    MemoryRangeState mem_rng_state;
} MemRangeIterator;


typedef struct LognDictionary {
    i64 *keys;
    i64 *values;
    i64 count;
    i64 capacity;
} LognDictionary;

typedef enum MonotonicInfo {
    MonotonicInc,
    MonotonicDec,
    MonotonicUnknownOrNo
} MonotonicInfo;

typedef struct SortedIterator {
    MemRangeIterator iterator;
    bool forward;
} SortedIterator;

typedef enum ParserState {
    ParserNumber,
    ParserOther
} ParserState;

typedef enum Result {
    ResultIntersection,
    ResultNoIntersection,
    ResultUnknown
} Result;


// ------------------------ Memory management ------------------------
void free_value_node(const ValueNode *node) {
    if (node->value.str_value.data != NULL)
        free(node->value.str_value.data);
}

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

void free_term_node(const TermNode *node) {
    free_linked_list_of_values(node->list_value);
    free(node->list_value);
}

void free_ps_form(const PsForm *form) {
    free_linked_list_of_terms(&form->list);
}

void free_input_data(const InputData *input) {
    free_ps_form(&input->first_ps_form);
    free_ps_form(&input->second_ps_form);
}

void free_dict(const LognDictionary *dict) {
    free(dict->keys);
    free(dict->values);
}

// ------------------------ Numeric helpers ------------------------
i64 max_i64(i64 a, i64 b) {
    return a > b ? a : b;
}

i64 min_i64(i64 a, i64 b) {
    return a < b ? a : b;
}

i64 clamp(i64 l, i64 r, i64 v) {
    return min_i64(max_i64(l, v), r);
}

i128 min_i128(i128 a, i128 b) {
    return a < b ? a : b;
}

i128 abs_i128(i128 a) {
    return a < 0 ? -a : a;
}

i128 pos_mod(i128 a, i128 mod) {
    return ((a % mod) + mod) % mod;
}

i128 pow_i64_to_i128(i64 a, i64 power) {
    i64 sign = a < 0 ? (power % 2 == 0 ? 1 : -1) : 1;
    i128 v = 1;
    for (i64 i = 0; i < power; i++) v *= a;
    return abs_i128(v) * sign;
}

i64 abs_i64(i64 a) {
    return a < 0 ? -a : a;
}


i64 sqrt_i64(i64 x) {
    x = abs_i64(x);

    i64 l = 0, r = x, ans = -1;
    while (l <= r) {
        i64 m = (l + r) / 2;

        if (m * m <= x) {
            l = m + 1;
            ans = m;
        } else {
            r = m - 1;
        }
    }

    return ans;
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

bool has_modulo_in_range(i128 offset, i128 mod, i128 l, i128 r) {
    assert(mod != 0);

    if (l > r) swap_i128(&l, &r);
    mod = abs_i128(mod);

    const i128 first_left = l + pos_mod(pos_mod(offset, mod) - pos_mod(l, mod), mod);
    return first_left <= r;
}

// ------------------------ Randomization helpers ------------------------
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

static u64 hash_pair_i64(i64 a, i64 b) {
    u64 x = splitmix64((u64) a);
    u64 y = splitmix64((u64) b);

    return splitmix64(x ^ (y + 0x9E3779B97F4A7C15ull + (x << 6) + (x >> 2)));
}

i64 i64_to_rand(const i64 value) {
    static u64 salt = 0;
    if (salt == 0) salt = (u64) get_rand64();

    return (i64) splitmix64((u64) value + salt);
}


// ------------------------ String and character helpers ------------------------
bool is_digit(const char c) {
    return '0' <= c and c <= '9';
}

bool is_variable_c(const char c) {
    return 'a' <= c and c <= 'z' or 'A' <= c and c <= 'Z';
}

void remove_spaces(Str *str) {
    char *data = calloc((size_t) (str->len + 1), sizeof(char));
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

// ------------------------ PS-form node helpers ------------------------
bool is_number(const Value *value) {
    return not value->is_string;
}

bool is_variable(const Value *value) {
    return value->is_string;
}

i64 get_value_as_i64(const ValueNode *node) {
    return node->value.int_value;
}

i64 size_of_list(const MemoryRangeState *state) {
    const TermNode *i = state->ps_form.list.head;
    i64 cnt = 0;

    while (i != NULL) {
        cnt++;
        i = i->next_node;
    }

    return cnt;
}

ValueNode *get_last_value_node(const LinkedListOfValues *values) {
    ValueNode *cur = values->head;
    while (true) {
        if (cur->next_node == NULL)
            return cur;

        cur = cur->next_node;
    }
}

void push_back_value_linked_list(LinkedListOfValues *values, const Value *value) {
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

void remove_and_free_next_term(TermNode *node) {
    if (node == NULL or node->next_node == NULL) {
        return;
    }

    TermNode *next = node->next_node;
    node->next_node = next->next_node;


    free_term_node(next);
    free(next);
}


void add_value_to_term(const TermNode *term_node, i64 value) {
    ValueNode *last = get_last_value_node(term_node->list_value);

    assert(not last->value.is_string);
    last->value.int_value += value;
}


// ------------------------ Parser ------------------------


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
                mul_value *= strtoll(str->data + l, NULL, 10);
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
                push_back_value_linked_list(values, &(Value){s, 0, true});
                l = r + 1;
                continue;
            }
        }
    }

    if (state == ParserNumber and l <= r_bound) {
        mul_value *= strtoll(str->data + l, NULL, 10);
    }

    if (neg) mul_value *= -1;

    push_back_value_linked_list(values, &(Value){{0, NULL}, mul_value, false});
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

// ------------------------ Symbolic hashing ------------------------

// Builds a compact key for the symbolic part of a monomial.
//
// Numeric coefficients are usually ignored because they are stored separately
// as the last multiplier after PS-form normalization. The current induction
// variable can also be ignored when it is substituted by a concrete value.
//
// This key is used only as an internal grouping key for already parsed
// one-character variables.
i64 calc_vars_hash_of_values(const LinkedListOfValues *values, bool include_numbers, char induction_name) {
    const ValueNode *cur = values->head;
    u64 hash = 0;
    while (cur != NULL) {
        if (not include_numbers and is_number(&cur->value)) {
            cur = cur->next_node;
            continue;
        }
        if (is_variable(&cur->value) and cur->value.str_value.data[0] == induction_name) {
            cur = cur->next_node;
            continue;
        }

        i64 v = is_variable(&cur->value) ? cur->value.str_value.data[0] : get_value_as_i64(cur);
        hash += (u64) i64_to_rand(v);

        cur = cur->next_node;
    }

    return (i64) hash;
}


// ------------------------ PS-form simplification ------------------------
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

    push_back_value_linked_list(values, &(Value){{0, NULL}, coef, false});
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
            free(node);
        } else {
            cur = &node->next_node;
        }
    }
}


// Normalizes the polynomial-like form:
//   - moves all numeric factors inside each term into one trailing coefficient;
//   - merges terms with the same symbolic part;
//   - removes zero terms.
//
// After this function each term is expected to have its coefficient
// as the last ValueNode.
void simplify_ps_form(PsForm *ps_form) {
    simplify_ps_form_inner_coefficients(ps_form);
    simplify_ps_form_term_coefficients(ps_form);
    remove_zeroes(ps_form);
}


// ------------------------ PS-form difference helpers ------------------------
void add_ps_form_to_difference_for_current_induction(
    const PsForm *ps_form,
    PsFormDiff *diff,
    char induction_name,
    i64 induction_value,
    i64 sign
) {
    TermNode *cur = ps_form->list.head;
    while (cur != NULL) {
        const TermInfo info = get_term_info(cur, induction_name);

        i128 coefficient =
                sign * info.scalar *
                pow_i64_to_i128(induction_value, info.induction_power);

        if (info.has_unknown and coefficient != 0) {
            diff->has_unknown = true;
            diff->g = gcd(diff->g, coefficient);
        } else {
            diff->free_coefficient += coefficient;
        }

        cur = cur->next_node;
    }
}

void add_ps_form_to_difference_for_unknown_induction(
    const PsForm *ps_form,
    PsFormDiff *diff,
    const Induction *induction,
    i64 sign
) {
    TermNode *cur = ps_form->list.head;
    while (cur != NULL) {
        TermInfo info = get_term_info(cur, induction->induction_name);

        i128 coefficient = sign * info.scalar;

        info.has_unknown |= info.induction_power != 0;
        if (info.has_unknown and coefficient != 0) {
            diff->has_unknown = true;
            diff->g = gcd(diff->g, coefficient);
        } else {
            diff->free_coefficient += coefficient;
        }

        cur = cur->next_node;
    }
}


// ------------------------ Induction iterators ------------------------
i64 get_iterations_count(const Induction *induction) {
    if (induction->step == 0) return 1;

    i64 start = induction->start;
    i64 end = induction->end;
    i64 step = induction->step;

    if (start < end and step < 0) return 0;
    if (start > end and step > 0) return 0;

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


// ------------------------ Cost guards ------------------------
static const i128 N_SQUARED_COST_BUDGET = 25000000;
static const i128 N_SCAN_COST_BUDGET = 25000000;
static const f64 WITNESS_BASE_BUDGET = 20000.0;
static const i64 WITNESS_MIN_RADIUS = 2;
static const i64 WITNESS_MAX_RADIUS = 256;

static i128 estimate_eval_cost_by_terms(i64 term_count) {
    term_count = max_i64(1, term_count);
    return (i128) term_count * (i128) term_count;
}

static i64 get_total_term_count(const MemoryRangeState *state1, const MemoryRangeState *state2) {
    return size_of_list(state1) + size_of_list(state2);
}

static i128 estimate_n_squared_cost(
    const MemoryRangeState *state1,
    const MemoryRangeState *state2
) {
    i64 n = get_iterations_count(&state1->induction);
    i64 term_count = get_total_term_count(state1, state2);

    return (i128) n * (i128) n * estimate_eval_cost_by_terms(term_count);
}

// Conservative cost limits for fallback strategies.
//
// The task has a strict time limit, so expensive exact scans are used only
// when their estimated cost is small enough. If a strategy is skipped, the
// solver does not guess "no"; it falls through to other strategies or returns
// "maybe".
static bool should_run_n_squared(
    const MemoryRangeState *state1,
    const MemoryRangeState *state2
) {
    return estimate_n_squared_cost(state1, state2) <= N_SQUARED_COST_BUDGET;
}

static i128 estimate_n_scan_cost(
    const MemoryRangeState *state1,
    const MemoryRangeState *state2
) {
    i64 n = get_iterations_count(&state1->induction);
    i64 terms = get_total_term_count(state1, state2);
    return (i128) 8 * (i128) n * estimate_eval_cost_by_terms(terms);
}

static bool should_run_n(
    const MemoryRangeState *state1,
    const MemoryRangeState *state2
) {
    i64 n = get_iterations_count(&state1->induction);

    if (n <= 0) {
        return true;
    }

    return estimate_n_scan_cost(state1, state2) <= N_SCAN_COST_BUDGET;
}

// ------------------------ Ordered dictionary ------------------------
void reserve_dict_capacity(LognDictionary *dict, i64 size) {
    if (dict->capacity >= size) return;

    dict->capacity *= 2;
    if (dict->capacity <= 4) dict->capacity = size < 4 ? 4 : size;

    // safe for dict->keys == NULL
    i64 *reallocated_keys = realloc(dict->keys, (size_t) dict->capacity * sizeof(i64));
    i64 *reallocated_values = realloc(dict->values, (size_t) dict->capacity * sizeof(i64));
    assert(reallocated_keys != NULL);
    assert(reallocated_values != NULL);

    memset(reallocated_keys + dict->count, 0, (size_t) (dict->capacity - dict->count) * sizeof(i64));
    memset(reallocated_values + dict->count, 0, (size_t) (dict->capacity - dict->count) * sizeof(i64));

    dict->keys = reallocated_keys, dict->values = reallocated_values;
}

i64 get_index_in_dict(const LognDictionary *dict, const i64 key, bool *found) {
    *found = false;

    i64 l = 0, r = dict->count - 1, index = -1;
    while (l <= r) {
        i64 m = (l + r) / 2;
        if (dict->keys[m] <= key) {
            l = m + 1;
            index = m;
            *found |= dict->keys[index] == key;
        } else {
            r = m - 1;
        }
    }

    return index;
}

i64 get_or_default_from_dict(const LognDictionary *dict, const i64 key) {
    bool found;
    const i64 index = get_index_in_dict(dict, key, &found);
    return found ? dict->values[index] : 0;
}


void set_or_insert_to_dict_by_index(LognDictionary *dict, const i64 key, const i64 value, bool found, i64 index) {
    if (not found) {
        reserve_dict_capacity(dict, dict->count + 1);

        memmove(dict->keys + index + 2, dict->keys + index + 1, (size_t) (dict->count - index - 1) * sizeof(i64));
        memmove(dict->values + index + 2, dict->values + index + 1, (size_t) (dict->count - index - 1) * sizeof(i64));

        index = index + 1;
        dict->keys[index] = key;
        dict->values[index] = value;

        dict->count++;
    }

    dict->keys[index] = key;
    dict->values[index] = value;
}

void set_to_dict(LognDictionary *dict, const i64 key, const i64 value) {
    bool found;
    i64 index = get_index_in_dict(dict, key, &found);

    set_or_insert_to_dict_by_index(dict, key, value, found, index);
}

void arithmetic_add_to_dict(LognDictionary *dict, const i64 key, const i64 value) {
    bool found;
    i64 index = get_index_in_dict(dict, key, &found);

    set_or_insert_to_dict_by_index(dict, key, value + (found ? dict->values[index] : 0), found, index);
}

// ------------------------ Difference analyzers ------------------------

// Checks whether two memory ranges may overlap using a gcd-based condition.
//
// For two accesses [addr1, addr1 + s1 - 1] and [addr2, addr2 + s2 - 1],
// intersection is possible iff:
//   addr1 - addr2 in [1 - s1, s2 - 1].
//
// If unknown variables remain, their linear combination can produce only
// multiples of gcd(coefficients), so we only check whether this residue class
// can hit the allowed interval.
//
// addr1 in [addr2 - s1 + 1, addr2 + s2 - 1]
// D = addr1 - addr2, so subtract addr2 from both sides.
// => D in [1 - s1, s2 - 1] => yes/maybe
Result gcd_analyze_for_current_induction(const MemoryRangeState *rng1, const MemoryRangeState *rng2) {
    PsFormDiff diff = {0};
    add_ps_form_to_difference_for_current_induction(&rng1->ps_form, &diff, rng1->induction.induction_name,
                                                    rng1->current_induction_value, 1);
    add_ps_form_to_difference_for_current_induction(&rng2->ps_form, &diff, rng2->induction.induction_name,
                                                    rng2->current_induction_value, -1);


    i64 l = 1 - rng1->ps_form.mem_op_size;
    i64 r = rng2->ps_form.mem_op_size - 1;

    if (not diff.has_unknown) {
        return l <= diff.free_coefficient and diff.free_coefficient <= r
                   ? ResultIntersection
                   : ResultNoIntersection;
    }

    return has_modulo_in_range(diff.free_coefficient, diff.g, l, r)
               ? ResultUnknown
               : ResultNoIntersection;
}


void get_sub_monomes_info_for_current_induction(
    const MemoryRangeState *rng1,
    const MemoryRangeState *rng2,
    LognDictionary *monomes_to_coefs
) {
    *monomes_to_coefs = (LognDictionary){NULL,NULL, 0, 0};

    const MemoryRangeState *cur_rng = rng1;

    TermNode *i = cur_rng->ps_form.list.head;
    while (true) {
        if (i == NULL and cur_rng == rng1) {
            cur_rng = rng2;
            i = rng2->ps_form.list.head;
        }
        if (i == NULL) break;

        i64 i_hash = calc_vars_hash_of_values(i->list_value, false, cur_rng->induction.induction_name);

        arithmetic_add_to_dict(
            monomes_to_coefs,
            i_hash,
            get_value_as_i64(get_last_value_node(i->list_value))
            * (i64) pow_i64_to_i128(
                cur_rng->current_induction_value,
                get_term_info(i, cur_rng->induction.induction_name).induction_power
            ) * (cur_rng == rng2 ? -1 : 1)
        );

        i = i->next_node;
    }
}


void get_sub_monomes_info_for_common_induction(
    const MemoryRangeState *rng1,
    const MemoryRangeState *rng2,
    LognDictionary *monomes_to_coefs,
    bool *is_affine_form,
    i64 *induction_scale1,
    i64 *induction_scale2,
    bool *has_unknown_coef,
    i64 *free_coef,
    i128 *unknown_g
) {
    *unknown_g = 0;
    *free_coef = 0;
    *is_affine_form = true;
    *has_unknown_coef = false;
    *induction_scale1 = 0, *induction_scale2 = 0;
    *monomes_to_coefs = (LognDictionary){NULL,NULL, 0, 0};

    const MemoryRangeState *cur_rng = rng1;

    TermNode *i = cur_rng->ps_form.list.head;
    while (true) {
        if (i == NULL and cur_rng == rng1) {
            cur_rng = rng2;
            i = rng2->ps_form.list.head;
        }
        if (i == NULL) break;

        TermInfo info = get_term_info(i, cur_rng->induction.induction_name);
        if (info.induction_power > 1 or (info.induction_power == 1 and info.has_unknown)) {
            *is_affine_form = false;
        }
        if (info.induction_power == 1)
            *(cur_rng == rng1 ? induction_scale1 : induction_scale2) += info.scalar;

        i64 i_hash = calc_vars_hash_of_values(i->list_value, false, '\0');

        set_to_dict(
            monomes_to_coefs,
            i_hash,
            get_or_default_from_dict(monomes_to_coefs, i_hash)
            + get_value_as_i64(get_last_value_node(i->list_value))
            * (cur_rng == rng2 ? -1 : 1)
        );

        i = i->next_node;
    }

    i64 ind1_hash = i64_to_rand(rng1->induction.induction_name);
    i64 ind2_hash = i64_to_rand(rng2->induction.induction_name);

    for (i64 j = 0; j < monomes_to_coefs->count; j++) {
        if (monomes_to_coefs->keys[j] != 0
            and monomes_to_coefs->keys[j] != ind1_hash
            and monomes_to_coefs->keys[j] != ind2_hash
            and monomes_to_coefs->values[j] != 0
        ) {
            *has_unknown_coef = true;
            *unknown_g = gcd(*unknown_g, monomes_to_coefs->values[j]);
        }

        if (monomes_to_coefs->keys[j] == 0)
            *free_coef = monomes_to_coefs->values[j];
    }
}

// Tries to evaluate rng1 - rng2 after substituting current induction values.
// If all symbolic monomials cancel out, success is set to true and the function
// returns the numeric difference.
// Otherwise, success is false: the exact difference still depends on unknown variables.
bool try_evaluate_number(const MemoryRangeState *rng1, const MemoryRangeState *rng2, i64 *value) {
    LognDictionary monomes_to_coefs;
    get_sub_monomes_info_for_current_induction(rng1, rng2, &monomes_to_coefs);

    const i64 free_coef_hash = 0;

    *value = get_or_default_from_dict(&monomes_to_coefs, free_coef_hash);
    for (i64 j = 0; j < monomes_to_coefs.count; j++)
        if (monomes_to_coefs.keys[j] != free_coef_hash and monomes_to_coefs.values[j] != 0) {
            free_dict(&monomes_to_coefs);
            return false;
        }

    free_dict(&monomes_to_coefs);
    return true;
}


// ------------------------ Monotonic analysis ------------------------

// Detects whether the address sequence is monotonic over the induction range.
// Unknown is returned if consecutive differences cannot be evaluated exactly
// or if the direction changes.
MonotonicInfo get_monotonic_info(const MemoryRangeState *state) {
    MemRangeIterator iterator1 = make_forward_iterator(state);
    i64 sign = 0;
    while (true) {
        if (is_iterator_out_of_range(&iterator1)) break;

        MemRangeIterator iterator2 = iterator1;
        iterator_next_state(&iterator2);

        if (is_iterator_out_of_range(&iterator2)) break;

        i64 v;
        if (not try_evaluate_number(&iterator2.mem_rng_state, &iterator1.mem_rng_state, &v))
            return MonotonicUnknownOrNo;
        if (v < 0 and sign > 0) return MonotonicUnknownOrNo;
        if (v > 0 and sign < 0) return MonotonicUnknownOrNo;
        sign = v == 0 ? sign : v < 0 ? -1 : 1;
        iterator_next_state(&iterator1);
    }

    return sign >= 0 ? MonotonicInc : MonotonicDec;
}


// ------------------------ Solver strategies ------------------------
Result cmp_memory_ranges_state(const MemoryRangeState *rng1, const MemoryRangeState *rng2) {
    i64 v;
    if (try_evaluate_number(rng1, rng2, &v)) {
        i64 l = 1 - rng1->ps_form.mem_op_size;
        i64 r = rng2->ps_form.mem_op_size - 1;
        return l <= v and v <= r ? ResultIntersection : ResultNoIntersection;
    }

    return gcd_analyze_for_current_induction(rng1, rng2);
}

// Full fallback solver.
// Checks all pairs of iterations.
// If at least one pair surely intersects, the answer is "yes".
// If no pair intersects and at least one pair is undecidable, the answer is "maybe".
// Otherwise, all pairs are surely disjoint, so the answer is "no".
//
// cnt(yes) != 0                            ==> ResultIntersection
// cnt(no) == total                         ==> ResultNoIntersection
// cnt(yes) == 0 and cnt(no) != total ==>
// cnt(maybe) != 0                          ==> ResultUnknown
bool solve_for_n_squared(const MemoryRangeState state1, const MemoryRangeState state2, Result *result) {
    if (not should_run_n_squared(&state1, &state2)) {
        *result = ResultUnknown;
        return false;
    }

    MemRangeIterator iterator1 = {state1};

    bool maybe_was_at_once = false;
    while (not is_iterator_out_of_range(&iterator1)) {
        MemRangeIterator iterator2 = {state2};
        while (not is_iterator_out_of_range(&iterator2)) {
            const Result cmp = cmp_memory_ranges_state(&iterator1.mem_rng_state, &iterator2.mem_rng_state);

            if (cmp == ResultIntersection) {
                *result = ResultIntersection;
                return true;
            }

            maybe_was_at_once |= cmp == ResultUnknown;


            iterator_next_state(&iterator2);
        }
        iterator_next_state(&iterator1);
    }

    *result = maybe_was_at_once ? ResultUnknown : ResultNoIntersection;
    return true;
}

// Fast path for two monotonic address sequences.
// Iterators move in sorted address order; if ranges cannot overlap at the
// current positions, the smaller/larger side is advanced similarly to merging
// two sorted arrays.
Result try_solve_two_pointer_fast(const MemoryRangeState *state1, const MemoryRangeState *state2, MonotonicInfo info1,
                                  MonotonicInfo info2, bool *success) {
    SortedIterator it1 = make_sorted_iterator(state1, info1);
    SortedIterator it2 = make_sorted_iterator(state2, info2);


    *success = true;
    while (not is_sorted_iterator_out_of_range(&it1) and not is_sorted_iterator_out_of_range(&it2)) {
        i64 delta;

        if (not try_evaluate_number(&it1.iterator.mem_rng_state, &it2.iterator.mem_rng_state, &delta)) {
            *success = false;
            return ResultUnknown;
        }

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

bool try_solve_for_n(const MemoryRangeState state1, const MemoryRangeState state2, Result *value) {
    if (not should_run_n(&state1, &state2)) {
        *value = ResultUnknown;
        return false;
    }

    const MonotonicInfo info1 = get_monotonic_info(&state1);
    const MonotonicInfo info2 = get_monotonic_info(&state2);
    if (info1 != MonotonicUnknownOrNo and info2 != MonotonicUnknownOrNo) {
        bool success;
        const Result res = try_solve_two_pointer_fast(&state1, &state2, info1, info2, &success);
        if (success) {
            *value = res;
            return true;
        }
    }
    return false;
}

// Computes sum_{k = 0}^{n-1} floor((a * k + b) / m).
i128 calc_floor_sum(i128 n, i128 m, i128 a, i128 b) {
    assert(n >= 0);
    assert(m > 0);
    assert(a >= 0);
    assert(b >= 0);

    i128 result = 0;

    while (true) {
        if (a >= m) {
            result += (a / m) * n * (n - 1) / 2;
            a %= m;
        }

        if (b >= m) {
            result += (b / m) * n;
            b %= m;
        }

        i128 y_max = a * n + b;

        if (y_max < m) {
            break;
        }

        n = y_max / m;
        b = y_max % m;

        swap_i128(&m, &a);
    }

    return result;
}

// Counts pairs (x, y):
// 0 <= x < x_count
// 0 <= y < y_count
// a + b * x + c * y <= limit
i128 count_affine_le(
    i128 a,
    i128 b,
    i128 c,
    i128 x_count,
    i128 y_count,
    i128 limit
) {
    assert(x_count >= 0);
    assert(y_count >= 0);

    if (x_count == 0 or y_count == 0) {
        return 0;
    }

    if (b < 0) {
        a += b * (x_count - 1);
        b = -b;
    }

    if (c < 0) {
        a += c * (y_count - 1);
        c = -c;
    }

    i128 s = limit - a;

    if (s < 0) {
        return 0;
    }

    if (b == 0 and c == 0) {
        return x_count * y_count;
    }

    if (b == 0) {
        i128 y_ok = s / c + 1;
        y_ok = min_i128(y_ok, y_count);
        return x_count * y_ok;
    }

    if (c == 0) {
        i128 x_ok = s / b + 1;
        x_ok = min_i128(x_ok, x_count);
        return x_ok * y_count;
    }

    i128 max_value = b * (x_count - 1) + c * (y_count - 1);

    if (max_value <= s) {
        return x_count * y_count;
    }


    i128 x_last = min_i128(x_count - 1, s / b);

    if (x_last < 0) {
        return 0;
    }


    i128 full_last = -1;

    if (s >= c * (y_count - 1)) {
        full_last = min_i128(x_last, (s - c * (y_count - 1)) / b);
    }

    i128 result = 0;

    if (full_last >= 0) {
        result += (full_last + 1) * y_count;
    }

    i128 partial_left = full_last + 1;
    i128 partial_right = x_last;

    if (partial_left > partial_right) {
        return result;
    }

    i128 partial_count = partial_right - partial_left + 1;


    i128 base = s - b * partial_right;

    result += partial_count;
    result += calc_floor_sum(partial_count, c, b, base);

    return result;
}

// Counts t in [0; n - 1] such that:
// (a * t + b) mod m <= limit.
static i128 count_mod_le(i128 n, i128 m, i128 a, i128 b, i128 limit) {
    assert(n >= 0);
    assert(m > 0);
    assert(0 <= a and a < m);
    assert(0 <= b and b < m);
    assert(0 <= limit and limit < m);

    i128 greater_count =
            calc_floor_sum(n, m, a, b + m - 1 - limit)
            - calc_floor_sum(n, m, a, b);

    return n - greater_count;
}

// Counts t in [0; n - 1] such that:
// residue_left <= (a*t + b) mod m <= residue_right.
//
// Requirements:
// 0 <= residue_left <= residue_right < m
static i128 count_mod_in_plain_interval(
    i128 n,
    i128 m,
    i128 a,
    i128 b,
    i128 residue_left,
    i128 residue_right
) {
    assert(0 <= residue_left);
    assert(residue_left <= residue_right);
    assert(residue_right < m);

    i128 right_count = count_mod_le(n, m, a, b, residue_right);

    if (residue_left == 0) {
        return right_count;
    }

    return right_count - count_mod_le(n, m, a, b, residue_left - 1);
}

// Solves the case:
//
// D(t) = a + k*t + unknown_part
//
// where unknown_part can only change D by multiples of unknown_g.
//
// Returns true because this function gives a conservative complete answer
// for this 1D residue abstraction:
// - ResultNoIntersection if no t can hit the required residue interval;
// - ResultUnknown if at least one t is residue-compatible.
//
// It never returns ResultIntersection because unknown invariant variables
// prevent proving an actual intersection.
static bool try_solve_unknown_affine_1d(
    i128 a,
    i128 k,
    i128 n,
    i128 unknown_g,
    i128 left,
    i128 right,
    Result *value
) {
    assert(value != NULL);
    assert(n >= 0);

    if (n == 0) {
        *value = ResultNoIntersection;
        return true;
    }

    unknown_g = abs_i128(unknown_g);

    if (unknown_g == 0) {
        return false;
    }


    i128 width = right - left + 1;

    if (width >= unknown_g) {
        *value = ResultUnknown;
        return true;
    }

    i128 m = unknown_g;
    i128 step_mod = pos_mod(k, m);
    i128 base_mod = pos_mod(a, m);

    i128 residue_left = pos_mod(left, m);
    i128 residue_right = pos_mod(right, m);

    i128 compatible_count = 0;

    if (residue_left <= residue_right) {
        compatible_count = count_mod_in_plain_interval(n, m, step_mod, base_mod, residue_left, residue_right);
    } else {
        compatible_count =
                count_mod_in_plain_interval(n, m, step_mod, base_mod, residue_left, m - 1)
                + count_mod_in_plain_interval(n, m, step_mod, base_mod, 0, residue_right);
    }

    *value = compatible_count > 0 ? ResultUnknown : ResultNoIntersection;
    return true;
}

// Handles affine differences of the form:
//
//   D(x, y) = A + B*x + C*y + unknown_part
//
// where x and y are iteration indices of the two memory operations.
// Without unknown coefficients, the number of pairs satisfying
// left <= D(x, y) <= right is counted exactly.
// With unknown invariant coefficients, the solver only uses residue
// compatibility and therefore returns either "no" or "maybe".
bool try_solve_affine(MemoryRangeState rng1, MemoryRangeState rng2, Result *value) {
    LognDictionary monomes_to_coefs;
    bool is_affine_form;
    i64 ind_scale1;
    i64 ind_scale2;
    bool has_unknown_coef;
    i64 free_coef;
    i128 unknown_g;
    get_sub_monomes_info_for_common_induction(
        &rng1, &rng2,
        &monomes_to_coefs, &is_affine_form,
        &ind_scale1, &ind_scale2,
        &has_unknown_coef, &free_coef, &unknown_g
    );
    free_dict(&monomes_to_coefs);

    if (not is_affine_form)
        return false;

    i128 n = get_iterations_count(&rng1.induction);
    if (n == 0) {
        *value = ResultNoIntersection;
        return true;
    }

    i128 A = (i128) free_coef
             + (i128) ind_scale1 * (i128) rng1.induction.start
             - (i128) ind_scale2 * (i128) rng2.induction.start;

    i128 B = (i128) ind_scale1 * (i128) rng1.induction.step;
    i128 C = -(i128) ind_scale2 * (i128) rng2.induction.step;

    i128 left = 1 - (i128) rng1.ps_form.mem_op_size;
    i128 right = (i128) rng2.ps_form.mem_op_size - 1;

    i128 common_g = gcd(unknown_g, gcd(B, C));
    if (common_g != 0 && !has_modulo_in_range(A, common_g, left, right)) {
        *value = ResultNoIntersection;
        return true;
    }

    if (has_unknown_coef) {
        if (B == 0 and C == 0) {
            rng1.current_induction_value = rng1.induction.start;
            rng2.current_induction_value = rng2.induction.start;
            *value = gcd_analyze_for_current_induction(&rng1, &rng2);
            return true;
        }

        if (B == 0)
            return try_solve_unknown_affine_1d(A, C, n, unknown_g, left, right, value);

        if (C == 0)
            return try_solve_unknown_affine_1d(A, B, n, unknown_g, left, right, value);

        *value = ResultUnknown;
        return true;
    }

    i128 count_right = count_affine_le(A, B, C, n, n, right);
    i128 count_left = count_affine_le(A, B, C, n, n, left - 1);

    *value = count_right - count_left > 0 ? ResultIntersection : ResultNoIntersection;
    return true;
}

// Computes a conservative numeric address range for forms without unknown
// invariant variables.
//
// If both memory ranges are numeric and their value intervals do not overlap,
// the operations are definitely independent. If ranges overlap, this check is
// inconclusive because it ignores correlations between terms.
bool try_get_mem_range(const MemoryRangeState rng, i128 *l1, i128 *r1) {
    TermNode *i = rng.ps_form.list.head;
    i128 minv = 0, maxv = 0;

    i64 min_ind_v = rng.induction.start, max_ind_v = get_last_induction_value(&rng.induction);
    if (min_ind_v > max_ind_v) swap_i64(&min_ind_v, &max_ind_v);

    i64 nearest_to_abs_zero =
            min_ind_v <= 0 and 0 <= max_ind_v
                ? 0
                : min_i64(abs_i64(min_ind_v), abs_i64(max_ind_v));

    while (i != NULL) {
        TermInfo info = get_term_info(i, rng.induction.induction_name);
        if (info.has_unknown) return false;

        i64 base_to_power_to_max = 0, base_to_power_to_min = 0;
        if (info.induction_power % 2 == 0) {
            base_to_power_to_min = nearest_to_abs_zero;
            base_to_power_to_max = max_i64(abs_i64(min_ind_v), abs_i64(max_ind_v));
        } else {
            base_to_power_to_min = min_ind_v;
            base_to_power_to_max = max_ind_v;
        }

        if (info.scalar >= 0) {
            minv += (i128) info.scalar * pow_i64_to_i128(base_to_power_to_min, info.induction_power);
            maxv += (i128) info.scalar * pow_i64_to_i128(base_to_power_to_max, info.induction_power);
        } else {
            minv += (i128) info.scalar * pow_i64_to_i128(base_to_power_to_max, info.induction_power);
            maxv += (i128) info.scalar * pow_i64_to_i128(base_to_power_to_min, info.induction_power);
        }

        i = i->next_node;
    }

    assert(minv <= maxv);
    *l1 = minv, *r1 = maxv + rng.ps_form.mem_op_size - 1;
    return true;
}

bool try_prove_disjoint_by_numeric_range(
    const MemoryRangeState *state1,
    const MemoryRangeState *state2,
    Result *result
) {
    i128 l1, r1, l2, r2;
    if (not try_get_mem_range(*state1, &l1, &r1)) return false;
    if (not try_get_mem_range(*state2, &l2, &r2)) return false;

    if (r1 < l2 or r2 < l1) {
        *result = ResultNoIntersection;
        return true;
    }
    return false;
}

// Tries to prove global disjointness using a gcd residue abstraction.
//
// The induction variable is treated as another unknown contributor here.
// If the required overlap interval contains no value congruent to the fixed
// part modulo the gcd of all variable coefficients, intersection is impossible.
// Otherwise, this check is inconclusive and later strategies must decide.
bool try_solve_by_common_gcd(const MemoryRangeState *state1, const MemoryRangeState *state2,
                             Result *value) {
    PsFormDiff diff = {0};
    add_ps_form_to_difference_for_unknown_induction(&state1->ps_form, &diff, &state1->induction, 1);
    add_ps_form_to_difference_for_unknown_induction(&state2->ps_form, &diff, &state2->induction, -1);

    i128 left = 1 - (i128) state1->ps_form.mem_op_size;
    i128 right = (i128) state2->ps_form.mem_op_size - 1;

    if (not diff.has_unknown) {
        *value = left <= diff.free_coefficient && diff.free_coefficient <= right
                     ? ResultIntersection
                     : ResultNoIntersection;
        return true;
    }

    if (diff.g == 0)
        return false;

    if (not has_modulo_in_range(diff.free_coefficient, diff.g, left, right)) {
        *value = ResultNoIntersection;
        return true;
    }

    return false;
}

bool has_unknown_coef(const LognDictionary *logn_dictionary) {
    for (i64 i = 0; i < logn_dictionary->count; i++)
        if (logn_dictionary->keys[i] != 0 and logn_dictionary->values[i] != 0)
            return true;

    return false;
}

i64 get_free_coef(const LognDictionary *logn_dictionary) {
    for (i64 i = 0; i < logn_dictionary->count; i++)
        if (logn_dictionary->keys[i] == 0)
            return logn_dictionary->values[i];

    return 0;
}


void nop(void) {
}

bool try_prove_disjoint_by_small_modules(MemoryRangeState state1, MemoryRangeState state2, Result *value) {
    // if A = B then A = B mod every `mod`,
    // so if A != B mod for any `mod` then `no` is guaranteed

    i64 mods[] = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 17, 27, 28, 29, 30, 32, 64, 127, 128};
    i64 mods_cnt = sizeof(mods) / sizeof(mods[0]);
    i64 l = 1 - state1.ps_form.mem_op_size;
    i64 r = state2.ps_form.mem_op_size - 1;
    if (l > r) swap_i64(&l, &r);

    for (i64 mi = 0; mi < mods_cnt; mi++) {
        i64 m = mods[mi];

        for (i64 i = 0; i < m; i++) {
            for (i64 j = 0; j < m; j++) {
                i64 v1 = state1.induction.start + state1.induction.step * i;
                i64 v2 = state2.induction.start + state2.induction.step * j;

                i64 lind = state1.induction.start, rind = state1.induction.end;
                if (lind > rind) swap_i64(&lind, &rind);

                if (not(lind <= v1 and v1 <= rind) or not(lind <= v2 and v2 <= rind)) {
                    continue;
                }

                state1.current_induction_value = v1, state2.current_induction_value = v2;
                LognDictionary monomes_to_coefs = {NULL,NULL, 0, 0};
                get_sub_monomes_info_for_current_induction(&state1, &state2, &monomes_to_coefs);

                bool has_unknown_c = has_unknown_coef(&monomes_to_coefs);
                i64 free_coef = get_free_coef(&monomes_to_coefs);

                if (has_unknown_c) {
                    i64 unknown_g = m;
                    for (i64 k = 0; k < monomes_to_coefs.count; k++)
                        if (monomes_to_coefs.keys[k] != 0 and monomes_to_coefs.values[k] != 0)
                            unknown_g = (i64) gcd(unknown_g, monomes_to_coefs.values[k]);

                    free_dict(&monomes_to_coefs);
                    if (has_modulo_in_range(free_coef, unknown_g, l, r)) {
                        goto try_next_mode;
                    }
                } else {
                    i64 v_m = (i64) pos_mod(free_coef, m);

                    free_dict(&monomes_to_coefs);
                    if (has_modulo_in_range(v_m, m, l, r)) {
                        goto try_next_mode;
                    }
                }
            }
        }


        *value = ResultNoIntersection;
        return true;

    try_next_mode:
        nop();
    }

    return false;
}

// Runs cheap global checks before iteration-based solvers.
//
// These checks try to prove disjointness by numeric ranges, then by a common
// gcd residue test, and finally handle affine forms exactly when possible.
// If none of them gives a complete answer, later solvers may still try
// monotonic scanning, full pair scanning, or witness search.
bool try_solve_for_const(const MemoryRangeState *state1, const MemoryRangeState *state2, Result *value) {
    if (try_prove_disjoint_by_numeric_range(state1, state2, value))
        return true;

    if (try_prove_disjoint_by_small_modules(*state1, *state2, value))
        return true;

    if (try_solve_by_common_gcd(state1, state2, value))
        return true;

    return try_solve_affine(*state1, *state2, value);
}

bool try_get_all_unique_numbers(const MemoryRangeState *state1, const MemoryRangeState *state2, i64 *size,
                                i64 **numbers) {
    const i64 capacity = size_of_list(state1) + size_of_list(state2) + 1;
    *numbers = calloc((size_t) capacity, sizeof(i64));

    i64 xors = 0, prev_xors = 0, prev_prev_xors = 0;

    const TermNode *i = state1->ps_form.list.head;
    i64 iterations_count = 0;
    *size = 0;
    while (iterations_count != capacity - 1) {
        if (i == NULL) {
            i = state2->ps_form.list.head;
        }

        const ValueNode *last_node = get_last_value_node(i->list_value);
        if (not is_number(&last_node->value)) {
            free(*numbers);
            return false;
        }


        const i64 v = get_value_as_i64(last_node);
        if (iterations_count <= 1 or (xors ^ v) != prev_prev_xors) {
            (*numbers)[*size] = v;
            xors ^= v;
            prev_prev_xors = prev_xors;
            prev_xors = xors;
            (*size)++;
        }

        iterations_count++;
        i = i->next_node;
    }
    (*size)++;
    (*numbers)[*size - 1] = 0;

    return true;
}

bool try_get_yes_with_current_values(MemoryRangeState *state1, MemoryRangeState *state2, i64 num1, i64 num2,
                                     Result *value, LognDictionary *mem) {
    const i64 hash = (i64) hash_pair_i64(num1, num2);
    bool found;
    const i64 index = get_index_in_dict(mem, hash, &found);
    if (found) {
        i64 v = mem->values[index];
        if (v < 0) return false;

        *value = v;
        return true;
    }

    state1->current_induction_value = num1, state2->current_induction_value = num2;
    i64 v;
    const i64 l = 1 - state1->ps_form.mem_op_size;
    const i64 r = state2->ps_form.mem_op_size - 1;
    if (try_evaluate_number(state1, state2, &v))
        if (l <= v and v <= r) {
            set_or_insert_to_dict_by_index(mem, hash, ResultIntersection, found, index);
            *value = ResultIntersection;
            return true;
        }

    set_or_insert_to_dict_by_index(mem, hash, -1, found, index);
    return false;
}

i64 get_nearest_induction_value(const Induction *induction, const i64 v) {
    assert(get_iterations_count(induction) != 0);

    if (induction->step == 0) return induction->start;

    i64 l = induction->start;
    i64 r = get_last_induction_value(induction);
    if (l > r) swap_i64(&l, &r);

    const i64 target = clamp(l, r, v);

    const i64 d = abs_i64(induction->step);
    const i64 rem = (i64) pos_mod(target - induction->start, d);
    const i64 lower = target - rem;
    const i64 upper = lower + d;

    assert(l <= lower and lower <= r);

    if (abs_i64(v - upper) < abs_i64(v - lower) and l <= upper and upper <= r) {
        return upper;
    }
    return lower;
}

// Heuristic witness search.
//
// This pass is intentionally one-sided: it may only prove ResultIntersection.
// It never proves ResultNoIntersection. Every candidate pair is still checked
// by try_evaluate_number before returning "yes", so a failed search only means
// that this strategy did not find a witness.
//
// This keeps the solver conservative: the heuristic can improve practical
// coverage, but it cannot turn an unknown or disjoint case into a false "yes".
bool try_find_numeric_intersection_witness(MemoryRangeState state1, MemoryRangeState state2, Result *value) {
    i64 size;
    i64 *numbers;
    if (not try_get_all_unique_numbers(&state1, &state2, &size, &numbers))
        return false;

    i64 step = state1.induction.step;
    i64 sz = size_of_list(&state1) + size_of_list(&state2);

    f64 c = WITNESS_BASE_BUDGET / (f64) sz / (f64) size / (f64) size;
    f64 constants_step = 1 / c < 1 ? 1 : 1 / c;

    i64 steps_left_right = clamp(WITNESS_MIN_RADIUS, WITNESS_MAX_RADIUS, sqrt_i64((i64) c));
    LognDictionary mem = {NULL,NULL, 0, 0};

    for (f64 i_f = 0; ; i_f += constants_step) {
        i64 i = (i64) i_f;
        if (i >= size) break;

        for (f64 j_f = 0; ; j_f += constants_step) {
            i64 j = (i64) j_f;
            if (j >= size) break;

            for (i64 k1 = -steps_left_right; k1 <= steps_left_right; k1++) {
                for (i64 k2 = -steps_left_right; k2 <= steps_left_right; k2++) {
                    if (try_get_yes_with_current_values(
                        &state1, &state2,
                        get_nearest_induction_value(&state1.induction, numbers[i] + step * k1),
                        get_nearest_induction_value(&state1.induction, numbers[j] + step * k2),
                        value,
                        &mem
                    )) {
                        free(numbers);
                        free_dict(&mem);
                        return true;
                    }

                    if (try_get_yes_with_current_values(
                        &state1, &state2,
                        get_nearest_induction_value(&state1.induction, numbers[i] * step + step * k1),
                        get_nearest_induction_value(&state1.induction, numbers[j] * step + step * k2),
                        value,
                        &mem
                    )) {
                        free(numbers);
                        free_dict(&mem);
                        return true;
                    }

                    if (try_get_yes_with_current_values(
                        &state1, &state2,
                        get_nearest_induction_value(&state1.induction, sqrt_i64(numbers[i]) + step * k1),
                        get_nearest_induction_value(&state1.induction, sqrt_i64(numbers[j]) + step * k2),
                        value,
                        &mem
                    )) {
                        free(numbers);
                        free_dict(&mem);
                        return true;
                    }
                }
            }
        }
    }

    free_dict(&mem);
    free(numbers);
    return false;
}

// Main solver pipeline.
//
// The order is from cheap/global checks to more expensive or less complete
// strategies. Every strategy is conservative:
// - ResultIntersection is returned only after proving a concrete overlap;
// - ResultNoIntersection is returned only after proving all relevant cases safe;
// - ResultUnknown is used when invariant variables or cost limits prevent
//   a complete decision.
Result check_intersection(const InputData *input_data) {
    if (get_iterations_count(&input_data->induction) == 0)
        return ResultNoIntersection;

    const MemoryRangeState state1 = {input_data->induction, input_data->first_ps_form, input_data->induction.start};
    const MemoryRangeState state2 = {input_data->induction, input_data->second_ps_form, input_data->induction.start};

    if (input_data->induction.step == 0)
        return cmp_memory_ranges_state(&state1, &state2);

    Result value;
    if (try_solve_for_const(&state1, &state2, &value)) return value;
    if (try_solve_for_n(state1, state2, &value)) return value;
    if (solve_for_n_squared(state1, state2, &value)) return value;
    if (try_find_numeric_intersection_witness(state1, state2, &value)) return value;
    return ResultUnknown;
}

// ------------------------ Input ------------------------
void input_ps_form(PsForm *first_form) {
    size_t capacity = 0;
    Str ps_form_1_str = {0, NULL};

    getline(&ps_form_1_str.data, &capacity, stdin);

    ps_form_1_str.len = (i64) strlen(ps_form_1_str.data);
    if (ps_form_1_str.data[ps_form_1_str.len - 1] == '\n') ps_form_1_str.len--;
    ps_form_1_str.data[ps_form_1_str.len] = '\0';

    remove_spaces(&ps_form_1_str);
    parse_ps_form(&ps_form_1_str, first_form);
    simplify_ps_form(first_form);
    free(ps_form_1_str.data);
}

InputData input(void) {
    Induction induction;
    scanf("%c %ld %ld %ld\n", &induction.induction_name, &induction.start, &induction.end, &induction.step);

    PsForm first_form, second_form;
    scanf("%ld %ld\n", &first_form.mem_op_size, &second_form.mem_op_size);

    first_form.list = (LinkedListOfTerms){NULL};
    input_ps_form(&first_form);
    second_form.list = (LinkedListOfTerms){NULL};
    input_ps_form(&second_form);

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
