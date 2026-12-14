use p3_mersenne_31::{default_mersenne31_poseidon2_16, default_mersenne31_poseidon2_24, Mersenne31};
use p3_symmetric::Permutation;
use std::{hint::black_box, time::Instant};

fn bench<const N: usize>(perm: impl Permutation<[Mersenne31; N]>) {
    let mut state = core::array::from_fn(|i| Mersenne31::new(i as u32 + 1));
    let mut samples = [0.; 9];
    for sample in &mut samples {
        let t = Instant::now();
        for _ in 0..100000 {
            perm.permute_mut(black_box(&mut state));
        }
        *sample = t.elapsed().as_nanos() as f64 / 100000.;
    }
    samples.sort_by(f64::total_cmp);
    println!("width {N} ns per permutation {samples:.2?}");
}

fn main() {
    bench::<16>(default_mersenne31_poseidon2_16());
    bench::<24>(default_mersenne31_poseidon2_24());
}
