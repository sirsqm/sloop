double kernel(const double *restrict a, long na, double *restrict b, long nb, long n) {
    for (long i = 0; i < n; i++) {
        for (long j = 0; j < n; j++) b[i * n + j] = 0.0;
        for (long k = 0; k < n; k++) {
            double x = a[i * n + k];
            for (long j = 0; j < n; j++) b[i * n + j] += x * a[n * n + k * n + j];
        }
    }
    return b[n * n - 1];
}
