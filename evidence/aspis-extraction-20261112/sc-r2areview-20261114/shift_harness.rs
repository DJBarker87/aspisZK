// Old and new shift texts side by side, for the narrowing/widening forms of round 2a.
use std::panic::catch_unwind;
#[inline(never)] fn o_usize(x: u64, n: usize) -> u64 { x >> n }
#[inline(never)] fn n_usize(x: u64, n: usize) -> u64 { x >> (n as u32) }
#[inline(never)] fn o_u8(x: u64, n: u8) -> u64 { x >> n }
#[inline(never)] fn n_u8(x: u64, n: u8) -> u64 { x >> u32::from(n) }
#[inline(never)] fn o_lit(x: u64) -> u64 { x >> 31 }
#[inline(never)] fn n_lit(x: u64) -> u64 { x >> 31u32 }
#[inline(never)] fn o_ush(x: usize, n: usize) -> usize { 1024usize >> n | x }
#[inline(never)] fn n_ush(x: usize, n: usize) -> usize { 1024usize >> (n as u32) | x }
fn same<T: PartialEq + std::fmt::Debug>(a: std::thread::Result<T>, b: std::thread::Result<T>, tag: &str) -> bool {
    match (a, b) { (Ok(a), Ok(b)) => { assert_eq!(a, b, "{tag}"); true } (Err(_), Err(_)) => true, _ => { println!("DIFF {tag}"); false } }
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let xs = [0u64, 1, u64::MAX, 0x8000_0000_0000_0001, 12345678901234567];
    let mut diff = 0;
    for &x in &xs {
        for n in (0usize..200).chain([255, 256, 1 << 31, 1 << 32, (1 << 32) + 3, (1 << 32) + 64, usize::MAX]) {
            if !same(catch_unwind(|| o_usize(x, n)), catch_unwind(|| n_usize(x, n)), &format!("usize x={x} n={n}")) { diff += 1; }
            if !same(catch_unwind(|| o_ush(x as usize, n)), catch_unwind(|| n_ush(x as usize, n)), &format!("ush n={n}")) { diff += 1; }
        }
        for n in 0u8..=255 { if !same(catch_unwind(|| o_u8(x, n)), catch_unwind(|| n_u8(x, n)), &format!("u8 n={n}")) { diff += 1; } }
        assert_eq!(o_lit(x), n_lit(x));
    }
    println!("overflow_checks={} differing cases: {diff}", cfg!(debug_assertions));
}
