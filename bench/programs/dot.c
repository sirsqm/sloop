double kernel(const double *a, long na, double *b, long nb, long n) {
    double total = 0.0;
    for (long i = 0; i < na; i++) total += a[i] * b[i];
    return total;
}
