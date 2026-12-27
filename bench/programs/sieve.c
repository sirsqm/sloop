long kernel(const long *a, long na, long *b, long nb, long n) {
    for (long i = 0; i < nb; i++) b[i] = 0;
    long count = 0;
    for (long p = 2; p < nb; p++) {
        if (b[p] == 0) {
            count++;
            for (long m = p * p; m < nb; m += p) b[m] = 1;
        }
    }
    return count;
}
