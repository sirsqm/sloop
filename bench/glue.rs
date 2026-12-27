macro_rules! kernel {
    ($a:ty, $b:ty, $r:ty, $body:expr) => {
        #[no_mangle]
        pub unsafe extern "C" fn sl_kernel(a: *const $a, na: i64, b: *mut $b, nb: i64, n: i64) -> $r {
            // The only unsafe step: turning the C arguments into slices.
            let a = std::slice::from_raw_parts(a, na as usize);
            let b = std::slice::from_raw_parts_mut(b, nb as usize);
            let f: fn(&[$a], &mut [$b], i64) -> $r = $body;
            f(a, b, n)
        }
    };
}
