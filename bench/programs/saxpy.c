double kernel(const double *restrict a, long na, double *restrict b, long nb, long n) {
    for (long i = 0; i < na; i++) b[i] = 0.5 * a[i] + b[i];
    return b[0];
}
