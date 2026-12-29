//! Native Phase 2 prover benchmark for Aspis V2 (F5H-A2T and F5H-A4T).
//!
//! Usage: speed_bench [withdrawal|transfer] [--threads N] [--verify]

use aspis_core::digest::LegacyHashFn;
use aspis_core::field::M31;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::{PROOF_BYTES, TREE_ARITY, TREE_LEVELS};
use aspis_r1_cost_probe::f5w24_one_tx;
use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_with_ranks;
use aspis_r1_cost_probe::speed_kernels;
use aspis_r1_cost_probe::transport::Variant;
use aspis_statement::pool_v1::f5w24_trace::{build_transfer_trace_24, build_withdrawal_trace_24};
use aspis_statement::pool_v1::f5w24_types::{
    IncrementalMerkleTree24, OutputNoteWitness24, PairInputNoteWitness24, PairLeafWitness24,
    PairLiveSnapshot24, PrivateTransferPublic24, WithdrawalPublic24,
};
use aspis_statement::poseidon24::{
    derive_nullifier_24, derive_auth_key_24, split_owner, merkle_node_compress_24, note_commitment_24,
    pair_forest_global_root_24, Digest24, PAIR_EMPTY_ROOTS_24,
};
use sha2::{Digest as _, Sha256};
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0
    }
    fn m31(&mut self) -> M31 {
        M31(((self.u64() >> 33) as u32) % aspis_core::field::P)
    }
    fn digest24(&mut self) -> Digest24 {
        let mut d: Digest24 = core::array::from_fn(|_| self.m31());
        if d[9] == M31::ZERO {
            d[9] = M31::ONE;
        }
        d
    }
}

fn sha_hex(bytes: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(bytes).into();
    let mut s = String::with_capacity(64);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

#[cfg(target_os = "linux")]
fn peak_rss_kib() -> u64 {
    if let Ok(text) = std::fs::read_to_string("/proc/self/status") {
        for line in text.lines() {
            if let Some(rest) = line.strip_prefix("VmHWM:") {
                if let Some(num) = rest.split_whitespace().next() {
                    if let Ok(v) = num.parse::<u64>() {
                        return v;
                    }
                }
            }
        }
    }
    0
}

#[cfg(target_os = "macos")]
fn peak_rss_kib() -> u64 {
    #[repr(C)]
    struct Timeval {
        tv_sec: i64,
        tv_usec: i32,
        _pad: i32,
    }
    #[repr(C)]
    struct Rusage {
        ru_utime: Timeval,
        ru_stime: Timeval,
        ru_maxrss: i64,
        _rest: [i64; 13],
    }
    extern "C" {
        fn getrusage(who: i32, usage: *mut Rusage) -> i32;
    }
    let mut ru = std::mem::MaybeUninit::<Rusage>::zeroed();
    let rc = unsafe { getrusage(0, ru.as_mut_ptr()) };
    if rc == 0 {
        let ru = unsafe { ru.assume_init() };
        (ru.ru_maxrss as u64) / 1024
    } else {
        0
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn peak_rss_kib() -> u64 {
    0
}

fn main() {
    assert!(speed_kernels::self_test_kernels(), "kernel self-test failed");

    let mut args = std::env::args().skip(1);
    let mut kind = "withdrawal".to_string();
    let mut threads = 1usize;
    let mut do_verify = false;
    while let Some(a) = args.next() {
        if a == "--verify" {
            do_verify = true;
        } else if a == "--threads" {
            threads = args.next().expect("missing --threads value").parse().unwrap();
        } else {
            kind = a;
        }
    }
    speed_kernels::set_num_threads(threads);

    let mut rng = Rng(0x24f5_2026_1213_0002);
    for _ in 0..880 {
        rng.u64();
    }

    let pool = [0x41u8; 32];
    let domain = [0x55u8; 32];
    let asset_id = M31(77);
    let nk = rng.digest24();
    let owner = split_owner(&derive_auth_key_24(&nk), &nk);
    let in_salt = rng.digest24();
    let in_val = 1000u32;
    let in_cm = note_commitment_24(&owner, in_val, asset_id, &in_salt);
    let pair_leaf = PairLeafWitness24::single_output(in_cm).unwrap();
    let leaf_digest = pair_leaf.leaf_digest();

    let (lane_tree, _) = IncrementalMerkleTree24::empty().append_one(leaf_digest).unwrap();
    let input_lane = 3u8;
    let mut lane_roots = [PAIR_EMPTY_ROOTS_24[20]; 8];
    lane_roots[usize::from(input_lane)] = lane_tree.root;
    let global_root = pair_forest_global_root_24(&lane_roots);
    let h01 = merkle_node_compress_24(&lane_roots[0], &lane_roots[1]);
    let h45 = merkle_node_compress_24(&lane_roots[4], &lane_roots[5]);
    let h67 = merkle_node_compress_24(&lane_roots[6], &lane_roots[7]);
    let super_sibs = [lane_roots[2], h01, merkle_node_compress_24(&h45, &h67)];
    let mem_sibs: [Digest24; 20] = core::array::from_fn(|l| PAIR_EMPTY_ROOTS_24[l]);

    let input_w = PairInputNoteWitness24 {
        auth_secret: nk,
        nullifier_key: nk,
        value: in_val,
        salt: in_salt,
        pair_leaf,
        selected_second: false,
        membership_siblings: mem_sibs,
        membership_index: 0,
        input_lane,
        super_root_siblings: super_sibs,
    };
    let nullifier = derive_nullifier_24(&nk, &in_salt);

    let mut live_tree = IncrementalMerkleTree24::empty();
    for _ in 0..5 {
        let d = rng.digest24();
        live_tree = live_tree.append_one(d).unwrap().0;
    }
    let snapshot = PairLiveSnapshot24 {
        pool,
        deployment_domain: domain,
        sequence: live_tree.next_leaf_index,
        next_pair_index: live_tree.next_leaf_index,
        current_root: live_tree.root,
        frontier: live_tree.frontier,
    };

    let (trace, stmt) = if kind == "transfer" {
        let rec_w = OutputNoteWitness24 {
            owner_key: rng.digest24(),
            value: 600,
            salt: rng.digest24(),
        };
        let chg_w = OutputNoteWitness24 {
            owner_key: rng.digest24(),
            value: 363,
            salt: rng.digest24(),
        };
        let pub_t = PrivateTransferPublic24 { expiry_slot: u32::MAX,
            pool,
            deployment_domain: domain,
            anchor_sequence: 1,
            anchor_root: global_root,
            nullifier,
            asset_id,
            recipient_commitment: note_commitment_24(&rec_w.owner_key, rec_w.value, asset_id, &rec_w.salt),
            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &chg_w.salt),
            fee_amount: 37,
            fee_payout_token_account: [0x99; 32],
            delivery_digest: [0xaa; 32],
        };
        build_transfer_trace_24(&pub_t, &input_w, &rec_w, &chg_w, snapshot, 2, 1).unwrap()
    } else {
        let chg_w = OutputNoteWitness24 {
            owner_key: rng.digest24(),
            value: 263,
            salt: rng.digest24(),
        };
        let pub_w = WithdrawalPublic24 { expiry_slot: u32::MAX,
            pool,
            deployment_domain: domain,
            anchor_sequence: 1,
            anchor_root: global_root,
            nullifier,
            asset_id,
            amount: 700,
            destination_token_account: [0x88; 32],
            change_commitment: note_commitment_24(&chg_w.owner_key, chg_w.value, asset_id, &chg_w.salt),
            fee_amount: 37,
            fee_payout_token_account: [0x99; 32],
            delivery_digest: [0xbb; 32],
        };
        build_withdrawal_trace_24(&pub_w, &input_w, &chg_w, snapshot, 2, 1).unwrap()
    };

    let t0 = Instant::now();
    let (proof, ranks, attempt) =
        prove_f5w24_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH)
            .expect("prover failed");
    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(proof.len(), PROOF_BYTES);

    let verified = if do_verify {
        f5w24_one_tx::verify_unobserved(&stmt, &proof, LegacyHashFn(HOST_HASH)).is_ok()
    } else {
        false
    };

    let hwm = peak_rss_kib();
    println!(
        "{{\"arch\":\"{}\",\"os\":\"{}\",\"kind\":\"{}\",\"arity\":{},\"levels\":{},\"threads\":{},\"wall_ms\":{:.3},\"peak_rss_kib\":{},\"peak_rss_mib\":{:.3},\"proof_bytes\":{},\"attempt\":{},\"ranks\":[{},{},{}],\"verified\":{},\"sha256\":\"{}\"}}",
        std::env::consts::ARCH,
        std::env::consts::OS,
        kind,
        TREE_ARITY,
        TREE_LEVELS,
        threads,
        wall_ms,
        hwm,
        hwm as f64 / 1024.0,
        proof.len(),
        attempt,
        ranks[0],
        ranks[1],
        ranks[2],
        verified,
        sha_hex(&proof),
    );
}
