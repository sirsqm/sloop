#include <stdint.h>
/* Baseline: ordinary C without any checks. */
int64_t sl_sum(const int64_t *xs, int64_t len) {
    int64_t total = 0;
    for (int64_t i = 0; i < len; i++) total += xs[i];
    return total;
}
