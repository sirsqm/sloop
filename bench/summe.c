#include <stdint.h>
/* Vergleich: übliches C ohne jede Prüfung. */
int64_t sl_summe(const int64_t *xs, int64_t len) {
    int64_t total = 0;
    for (int64_t i = 0; i < len; i++) total += xs[i];
    return total;
}
