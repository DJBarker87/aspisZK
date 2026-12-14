#!/usr/bin/env bash
# In the prepared Linux host tree, compare the actual loop with generic field arithmetic.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c copy.sha256
dir=crates/aspis-r1-cost-probe
file="$dir/examples/copy_arithmetic.rs"
test ! -e "$file"
cat >"$file" <<'RS'
use aspis_core::field::{QM31, WideExact as E};

fn main() {
    const P: u32 = 2147483647;
    let mut seed = 0x8eed_1247_aa32_f892u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed as u32) % P
    };
    for case in 0..4096 {
        let mut draw = || E::from_limbs(core::array::from_fn(|_| match case {
            0 => 0,
            1 => P - 1,
            2..=1023 => [0, 1, P-2, P-1][next() as usize % 4],
            _ => next(),
        })).unwrap();
        let x = draw().c0();
        let coefficients: [E; 28] = core::array::from_fn(|_| draw());
        let reference = coefficients.iter().rev().fold(E::ZERO, |a,b| a.mul(E::from_qm31(x)).add(*b));
        let order = |q:E| {
            let [a,b,c,d,e,f,g,h] = q.to_limbs();
            [a,b,e,f,c,d,g,h].map(u64::from)
        };
        assert_eq!(horner_k(x, &coefficients.map(order)), order(reference), "case {case}");
    }
    println!("4096 polynomial evaluations agreed");
}
RS
sed -n '/^fn horner_k(/,/^}/p' "$dir/src/r1_semantic.rs" >>"$file"
exec systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 \
    cargo +1.94.1 run --locked --release -j2 -p aspis-r1-cost-probe \
    --features r1p-check,aspis --example copy_arithmetic
