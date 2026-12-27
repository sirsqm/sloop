#include <stdio.h>
#include <stdlib.h>
#include <time.h>

R sl_kernel(const T *a, long na, T *b, long nb, long n);

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

int main(void) {
    T *a = malloc(sizeof(T) * NA), *b = malloc(sizeof(T) * NB);
    for (long i = 0; i < NA; i++) a[i] = INIT_A;
    double best = 1e9, sink = 0;
    for (int run = 0; run < 5; run++) {
        for (long i = 0; i < NB; i++) b[i] = 1;
        double t = now();
        for (long r = 0; r < REPS; r++) sink += (double)sl_kernel(a, NA, b, NB, N);
        double d = now() - t;
        if (d < best) best = d;
    }
    printf("%.6f %.17g\n", best, sink);
    return 0;
}
