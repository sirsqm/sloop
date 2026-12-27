kernel!(i64, i64, i64, |a, b, _n| {
    let mut total = 0;
    for (o, &x) in b.iter_mut().zip(a) {
        total += x;
        *o = total;
    }
    total
});
