kernel!(i64, i64, i64, |_a, b, _n| {
    b.fill(0);
    let mut count = 0;
    for p in 2..b.len() {
        if b[p] == 0 {
            count += 1;
            let mut m = p * p;
            while m < b.len() {
                b[m] = 1;
                m += p;
            }
        }
    }
    count
});
