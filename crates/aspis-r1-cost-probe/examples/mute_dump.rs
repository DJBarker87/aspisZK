//! Throwaway: write the packed (one-transaction) proof and the ASF8 public statement of both r0 fixtures.
//! usage: efield_dump OUTDIR
use aspis_core::digest::LegacyHashFn;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::{prover, transport::Variant, verifier::candidate::one_tx};
fn main() {
    assert!(!cfg!(debug_assertions));
    let out = std::path::PathBuf::from(std::env::args().nth(1).unwrap());
    std::fs::create_dir_all(&out).unwrap();
    let hash = LegacyHashFn(HOST_HASH);
    for (name, withdrawal) in [("transfer", false), ("withdrawal", true)] {
        let f = aspis_prover::r0_fixture::prepare(withdrawal);
        let public = aspis_statement::pool_v1::encode_pool_v1_pair_forest_terminal_statement_v1(&f.statement).unwrap();
        let salt = std::env::args().nth(2).unwrap_or_default(); let seed = HOST_HASH(&[b"UNPROVED:R1:efield-cu", &public, salt.as_bytes()]);
        let (proof, _) = prover::prove_masked_fixture(f.public(), &f.compiled, Variant::S2, HOST_HASH, &seed).unwrap();
        let packed = one_tx::pack(f.public(), &proof, hash).unwrap();
        one_tx::verify(f.public(), &packed, hash, None).unwrap();
        std::fs::write(out.join(format!("{name}.packed.bin")), &packed).unwrap();
        std::fs::write(out.join(format!("{name}.public.bin")), &public).unwrap();
        println!("{name}: packed {} public {}", packed.len(), public.len());
    }
}
