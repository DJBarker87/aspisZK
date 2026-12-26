use aspis_core::{digest::LegacyHashFn, field::WideExact as E};
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::verifier::candidate::one_tx;
use aspis_statement::pool_v1::{
    decode_pool_v1_pair_forest_terminal_statement_v1 as decode,
    POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES as N,
};
use std::{fs, path::Path};

fn main() {
    let mut seed = 4103u64;
    let mut sample = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % 2147483647) as u32
    };
    for k in 0..100000 {
        let mut draw = || {
            E::from_limbs(std::array::from_fn(|_| match k {
                0 => 0,
                1 => 2147483646,
                2..=1001 => (sample() & 1) * 2147483646,
                _ => sample(),
            }))
            .unwrap()
        };
        let (a, b) = (draw(), draw());
        assert_eq!(a.mul(b), a.baseline(b));
    }
    println!("100000 products matched");
    use aspis_r1_cost_probe::sampler::*;
    for i in 0..100000 {
        let block: [u8; 32] = std::array::from_fn(|j| match i {
            0 => 0,
            1 => 255,
            2..=257 => {
                if j == (i - 2) / 8 {
                    1 << ((i - 2) % 8)
                } else {
                    0
                }
            }
            258..=513 => {
                if j == (i - 258) / 8 {
                    255 ^ (1 << ((i - 258) % 8))
                } else {
                    255
                }
            }
            _ => sample() as u8,
        });
        let mut expected = baseline_low_base_p_digits(&block).0;
        expected[6..].fill(0);
        let x = six(&block);
        assert_eq!(x, E::from_limbs(expected).unwrap());
        let y = E::from_limbs(std::array::from_fn(|_| sample())).unwrap();
        assert_eq!(y.mul_six(x), y.baseline(x));
        assert_eq!(qm31_digits(&block), baseline_qm31_digits(&block));
        assert_eq!(
            low_base_p_digits(&block),
            baseline_low_base_p_digits(&block)
        );
    }
    println!("100000 blocks matched, including all eight digits and the carry");
    let old = std::env::args().nth(1).unwrap();
    let mut count = 0;
    for file in fs::read_dir("six/stage2-fixtures").unwrap() {
        let file = file.unwrap();
        let mut bytes = fs::read(file.path()).unwrap();
        let previous = fs::read(Path::new(&old).join(file.file_name())).unwrap();
        let at = N + one_tx::format::OFF_CERTIFICATE;
        assert_eq!(bytes.len(), N + 84423);
        assert!(bytes[..at] == previous[..at]);
        assert!(bytes[at..] != previous[at..]);
        let statement = decode(&bytes[..N]).unwrap();
        let check = |data: &[u8]| {
            one_tx::verify_unobserved(
                statement.semantic_public(),
                &data[N..],
                LegacyHashFn(HOST_HASH),
            )
        };
        check(&bytes).unwrap();
        assert!(check(&previous).is_err());
        for i in at..bytes.len() {
            bytes[i] ^= 1;
            assert!(check(&bytes).is_err());
            bytes[i] ^= 1;
        }
        count += 1;
    }
    assert_eq!(count, 8);
    println!("8 new accepted, 8 old and 3072 individual certificate changes rejected");
}
