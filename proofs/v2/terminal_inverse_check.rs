use aspis_core::{digest::LegacyHashFn};
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::verifier::candidate::one_tx;
use aspis_statement::pool_v1::{
    decode_pool_v1_pair_forest_terminal_statement_v1 as decode,
    POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES as N,
};
use std::{fs, path::Path};

fn main() {
    let old = std::env::args().nth(1).unwrap();
    let mut count = 0;
    for file in fs::read_dir("inverse/stage2-fixtures").unwrap() {
        let file = file.unwrap();
        let mut bytes = fs::read(file.path()).unwrap();
        let previous = fs::read(Path::new(&old).join(file.file_name())).unwrap();
        let at = N + 84423;
        assert_eq!(bytes.len(), at + 500);
        assert!(bytes[..at] == previous[..at]);
        assert_eq!(previous.len(), at);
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
        for i in (at..bytes.len()).step_by(4) {
            let saved: [u8;4] = bytes[i..i+4].try_into().unwrap();
            for x in [0u32, 2147483647, 2147483647 + u32::from_le_bytes(saved)] {
                bytes[i..i+4].copy_from_slice(&x.to_le_bytes());
                assert!(check(&bytes).is_err());
            }
            bytes[i..i+4].copy_from_slice(&saved);
        }
        count += 1;
    }
    assert_eq!(count, 8);
    println!("8 new accepted, 8 old and 4000 byte changes and 3000 invalid reciprocals rejected");
}
