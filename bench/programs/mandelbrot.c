long kernel(const long *a, long na, long *b, long nb, long n) {
    long total = 0;
    for (long py = 0; py < n; py++) {
        for (long px = 0; px < n; px++) {
            double cx = (double)px / (double)n * 3.0 - 2.0;
            double cy = (double)py / (double)n * 2.0 - 1.0;
            double x = 0.0, y = 0.0;
            long it = 0;
            while (it < 100 && x * x + y * y <= 4.0) {
                double t = x * x - y * y + cx;
                y = 2.0 * x * y + cy;
                x = t;
                it++;
            }
            total += it;
        }
    }
    return total;
}
