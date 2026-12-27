#include <stdint.h>
#include <stdio.h>
#include <time.h>

int64_t sl_summe(const int64_t *xs, int64_t len);

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

int main(void) {
    static int64_t xs[4096];
    for (int i = 0; i < 4096; i++) xs[i] = i % 2001 - 1000;
    double best = 1e9;
    int64_t sink = 0;
    for (int run = 0; run < 7; run++) {
        double t = now();
        for (int r = 0; r < 200000; r++) {
            xs[r % 4096] ^= 1; /* verhindert, dass Aufrufe zusammengelegt werden */
            sink += sl_summe(xs, 4096);
        }
        double d = now() - t;
        if (d < best) best = d;
    }
    printf("%.3f s   (Prüfsumme %lld)\n", best, (long long)sink);
    return 0;
}
