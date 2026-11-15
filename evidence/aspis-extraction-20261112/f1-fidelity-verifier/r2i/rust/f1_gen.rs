//! F1 (fidelity run of ASPIS-PIN-RULES section 3, verifier program). TEST ONLY: an example of the verifier crate
//! placed in a copy of the candidate tree (crates/aspis-r1-cost-probe/examples/), built with the crate's `prover`
//! and `aspis` features because it re-packs the recorded proofs (`one_tx::pack`, the prover's publish step; the
//! program crate does not build with `prover`). SHA-256 is the crate's dev-dependency `sha2`. It writes the
//! verify-level fixtures of the mutant corpus of the round gate:
//!
//!   f1_gen fixtures <statement.bin> <proof-account.bin> <operation> <sample.tsv> <out dir>
//!
//! <statement.bin> is the recorded 1,880-byte public statement and <proof-account.bin> the recorded proof buffer
//! (afterstate prefix + pinned-format proof) of one PIN2 payment (extracted from W/devnet/PIN2_TRANSACTIONS.json by
//! fixtures/f1_mutant_sample.py exactly as tools/r1-cost-probe/src/bin/one_tx_mutants.rs `recorded` selects them).
//! The packed proof is `one_tx::pack(statement.semantic_public(), &proof[prefix..], Sha)` as in that tool, and
//! each mutant is applied with that tool's `Mutant::apply` (restated below). Output: <operation>-none.f1vx and one
//! <operation>-<kind>-<n>.f1vx per sample line, and <operation>-packed.sha256 (must equal the corpus header).
use aspis_r1_cost_probe::verifier::candidate::one_tx;
use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
use sha2::{Digest as _, Sha256};
use std::{env, fs};

#[derive(Clone, Copy)]
struct Sha;
impl aspis_core::Digest32 for Sha {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        let mut d = Sha256::new();
        for p in parts {
            d.update(p);
        }
        d.finalize().into()
    }
}
fn sha(b: &[u8]) -> [u8; 32] {
    Sha256::digest(b).into()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// tools/r1-cost-probe/src/bin/one_tx_mutants.rs `Mutant::apply`, by name.
fn apply(base: &[u8], name: &str) -> Vec<u8> {
    let mut m = base.to_vec();
    let nodes = one_tx::format::OFF_NODES;
    let w: Vec<&str> = name.split(' ').collect();
    match (w[0], w.get(1)) {
        ("none", None) => {}
        ("bit", Some(i)) => { let i: usize = i.parse().unwrap(); m[i] ^= 1 << (i % 8); }
        ("ff4", Some(i)) => { let i: usize = i.parse().unwrap(); m[i..i + 4].fill(0xFF); }
        ("zero32", Some(k)) => { let k: usize = k.parse().unwrap(); m[nodes + 32 * k..nodes + 32 * k + 32].fill(0); }
        ("swap32", Some(k)) => {
            let k: usize = k.parse().unwrap();
            let (a, b) = m[nodes + 32 * k..nodes + 32 * k + 64].split_at_mut(32);
            a.swap_with_slice(b);
        }
        ("len", Some(&"shorter")) => { m.pop(); }
        ("len", Some(&"longer")) => m.push(0),
        ("len", Some(&"half")) => m.truncate(base.len() / 2),
        ("len", Some(&"empty")) => m.clear(),
        _ => panic!("unknown mutant {name}"),
    }
    m
}

fn digest(o: &mut Vec<u8>, d: &[aspis_core::field::M31; 8]) {
    for x in d { o.extend_from_slice(&x.0.to_le_bytes()); }
}

/// The F1VX encoding of the statement (pkg/F1/Fixture.lean `verifyInput`).
fn statement_bytes(public: Public<'_>) -> Vec<u8> {
    let mut o = b"F1VX".to_vec();
    o.extend_from_slice(&1u32.to_le_bytes());
    let late = match public {
        Public::Transfer(p, late) => {
            o.push(0);
            o.extend_from_slice(&p.pool); o.extend_from_slice(&p.deployment_domain);
            o.extend_from_slice(&p.anchor_sequence.to_le_bytes());
            digest(&mut o, &p.anchor_root); digest(&mut o, &p.nullifier);
            o.extend_from_slice(&p.asset_id.0.to_le_bytes());
            digest(&mut o, &p.recipient_commitment); digest(&mut o, &p.change_commitment);
            late
        }
        Public::Withdrawal(p, late) => {
            o.push(1);
            o.extend_from_slice(&p.pool); o.extend_from_slice(&p.deployment_domain);
            o.extend_from_slice(&p.anchor_sequence.to_le_bytes());
            digest(&mut o, &p.anchor_root); digest(&mut o, &p.nullifier);
            o.extend_from_slice(&p.asset_id.0.to_le_bytes());
            o.extend_from_slice(&p.amount.to_le_bytes());
            o.extend_from_slice(&p.destination_token_account);
            digest(&mut o, &p.change_commitment);
            late
        }
    };
    let s = &late.live_snapshot;
    o.extend_from_slice(&s.pool); o.extend_from_slice(&s.deployment_domain);
    o.extend_from_slice(&s.sequence.to_le_bytes()); o.extend_from_slice(&s.next_pair_index.to_le_bytes());
    digest(&mut o, &s.current_root);
    for d in &s.frontier { digest(&mut o, d); }
    let a = &late.candidate_afterstate;
    o.extend_from_slice(&a.next_pair_index.to_le_bytes());
    digest(&mut o, &a.next_root);
    for d in &a.next_frontier { digest(&mut o, d); }
    o
}

fn main() {
    assert!(!cfg!(debug_assertions), "release build only");
    let a: Vec<String> = env::args().collect();
    assert!(a.len() == 7 && a[1] == "fixtures", "usage: f1_gen fixtures <statement.bin> <proof-account.bin> <operation> <sample.tsv> <out dir>");
    let public_bytes = fs::read(&a[2]).unwrap();
    let account = fs::read(&a[3]).unwrap();
    let (op, sample, dir) = (&a[4], &a[5], &a[6]);
    let statement = aspis_statement::pool_v1::decode_pool_v1_pair_forest_terminal_statement_v1(&public_bytes).expect("statement");
    let prefix = aspis_statement::pool_v1::POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES;
    let packed = one_tx::pack(statement.semantic_public(), &account[prefix..], Sha).expect("re-pack");
    assert_eq!(packed.len(), one_tx::format::PROOF_BYTES);
    fs::write(format!("{dir}/{op}-packed.sha256"), format!("{}\n", hex(&sha(&packed)))).unwrap();
    let head = statement_bytes(statement.semantic_public());
    let write = |file: &str, proof: &[u8]| {
        let mut o = head.clone();
        o.extend_from_slice(&(proof.len() as u32).to_le_bytes());
        o.extend_from_slice(proof);
        fs::write(format!("{dir}/{file}"), o).unwrap();
    };
    write(&format!("{op}-none.f1vx"), &packed);
    let mut n = 0;
    for line in fs::read_to_string(sample).unwrap().lines() {
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() < 3 || f[0] != op.as_str() { continue; }
        write(&format!("{}.f1vx", f[2]), &apply(&packed, f[1]));
        n += 1;
    }
    println!("{op}: packed sha256 {} fixtures {}", hex(&sha(&packed)), n + 1);
}
