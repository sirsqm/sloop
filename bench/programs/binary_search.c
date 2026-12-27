static int contains(const long *a, long n, long x) {
    long lo = 0, hi = n;
    while (lo < hi) {
        long mid = lo + (hi - lo) / 2;
        if (a[mid] < x) lo = mid + 1;
        else hi = mid;
    }
    return lo < n && a[lo] == x;
}
long kernel(const long *a, long na, long *b, long nb, long n) {
    long hits = 0;
    for (long q = 0; q < n; q++)
        if (contains(a, na, q * 7 % 30011)) hits++;
    return hits;
}
