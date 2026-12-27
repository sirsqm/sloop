long kernel(const long *restrict a, long na, long *restrict b, long nb, long n) {
    long total = 0;
    for (long i = 0; i < na; i++) {
        total += a[i];
        b[i] = total;
    }
    return total;
}
