long kernel(const long *a, long na, long *b, long nb, long n) {
    long best = 0;
    for (long start = 1; start < n; start++) {
        long x = start, steps = 0;
        while (x != 1) {
            x = x % 2 == 0 ? x / 2 : 3 * x + 1;
            steps++;
        }
        if (steps > best) best = steps;
    }
    return best;
}
