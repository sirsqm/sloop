long kernel(const long *a, long na, long *b, long nb, long n) {
    long total = 0;
    for (long i = 0; i < na; i++) total += a[i];
    return total;
}
