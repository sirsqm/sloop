kernel!(f64, f64, f64, |a, b, _n| a.iter().zip(b.iter()).fold(0.0, |t, (x, y)| t + x * y));
