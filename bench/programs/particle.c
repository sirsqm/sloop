typedef struct { double x, v; } Particle;
static Particle step(Particle p, double dt) {
    double v = p.v - p.x * dt;
    return (Particle){p.x + v * dt, v};
}
double kernel(const double *a, long na, double *b, long nb, long n) {
    double total = 0.0;
    for (long i = 0; i < na; i++) {
        Particle p = {a[i], 0.0};
        for (long s = 0; s < n; s++) p = step(p, 0.01);
        total += p.x;
    }
    return total;
}
