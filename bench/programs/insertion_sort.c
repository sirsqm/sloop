long kernel(const long *restrict a, long na, long *restrict b, long nb, long n) {
    for (long i = 0; i < na; i++) b[i] = a[i];
    for (long i = 1; i < nb; i++) {
        long x = b[i], j = i;
        while (j > 0 && b[j - 1] > x) {
            b[j] = b[j - 1];
            j--;
        }
        b[j] = x;
    }
    return b[nb / 2];
}
