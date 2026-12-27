#[derive(Clone, Copy)]
struct Particle { x: f64, v: f64 }
fn step(p: Particle, dt: f64) -> Particle {
    let v = p.v - p.x * dt;
    Particle { x: p.x + v * dt, v }
}
kernel!(f64, f64, f64, |a, _b, n| a.iter().fold(0.0, |total, &x| {
    let mut p = Particle { x, v: 0.0 };
    for _ in 0..n {
        p = step(p, 0.01);
    }
    total + p.x
}));
