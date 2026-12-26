//! Standalone wasm32-unknown-unknown multithreaded + SIMD128 prover harness for Aspis V2.
//!
//! Exports pure C-ABI functions compatible with SharedArrayBuffer Web Workers
//! (`+atomics,+bulk-memory,+mutable-globals,+simd128`) as well as single-threaded builds.

use aspis_core::field::M31;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::f5w24_format::{PROOF_BYTES, TREE_ARITY, TREE_LEVELS};
use aspis_r1_cost_probe::f5w24_prover::prove_f5w24_fixture_with_ranks;
use aspis_r1_cost_probe::speed_kernels;
use aspis_r1_cost_probe::transport::Variant;
use aspis_r1_cost_probe::verifier::Error;
use aspis_statement::pool_v1::f5w24_trace::{build_transfer_trace_24, build_withdrawal_trace_24};
use aspis_statement::pool_v1::f5w24_types::{
    IncrementalMerkleTree24, OutputNoteWitness24, PairInputNoteWitness24, PairLeafWitness24,
    PairLiveSnapshot24, PrivateTransferPublic24, WithdrawalPublic24,
};
use aspis_statement::poseidon24::{
    derive_nullifier_24, derive_owner_key_24, merkle_node_compress_24, note_commitment_24,
    pair_forest_global_root_24, Digest24, PAIR_EMPTY_ROOTS_24,
};
use std::alloc::{alloc_zeroed, Layout};

#[cfg(target_arch = "wasm32")]
#[no_mangle]
unsafe extern "Rust" fn __getrandom_v03_custom(
    _dest: *mut u8,
    _len: usize,
) -> Result<(), getrandom::Error> {
    Err(getrandom::Error::UNSUPPORTED)
}

static mut LAST_PROOF: Vec<u8> = Vec::new();
static mut LAST_ATTEMPT: u32 = 0;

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

fn run_prove(is_transfer: bool) -> i32 {
    let mut rng = Rng(0x24f5_2026_1213_0002);
    for _ in 0..880 {
        rng.u64();
    }

    let pool = [0x41u8; 32];
    let domain = [0x55u8; 32];
    let asset_id = M31(77);
    let nk = rng.digest24();
    let owner = derive_owner_key_24(&nk);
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

    let (trace, stmt) = if is_transfer {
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
        let pub_t = PrivateTransferPublic24 {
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
        let pub_w = WithdrawalPublic24 {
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

    match prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, HOST_HASH, &[1u8; 32]) {
        Ok((proof, _ranks, attempt)) => {
            if proof.len() != PROOF_BYTES {
                return -10;
            }
            let len = proof.len() as i32;
            unsafe {
                LAST_PROOF = proof;
                LAST_ATTEMPT = attempt as u32;
            }
            len
        }
        Err(Error::Allocation) => -1,
        Err(Error::Semantic) => -2,
        Err(Error::Rejected) => -3,
        Err(Error::AttemptsExhausted) => -4,
        Err(Error::Merkle) => -5,
        Err(_) => -9,
    }
}

#[no_mangle]
pub extern "C" fn self_test() -> i32 {
    if speed_kernels::self_test_kernels() { 1 } else { 0 }
}

#[no_mangle]
pub extern "C" fn alloc_aligned(size: usize, align: usize) -> *mut u8 {
    let align = align.max(16).next_power_of_two();
    let size = size.max(align);
    let layout = Layout::from_size_align(size, align).unwrap();
    unsafe { alloc_zeroed(layout) }
}

#[no_mangle]
pub extern "C" fn set_threads(n: u32) {
    #[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
    {
        speed_kernels::wasm_set_pool_threads(n);
    }
    #[cfg(not(all(target_arch = "wasm32", target_feature = "atomics")))]
    {
        speed_kernels::set_num_threads(n as usize);
    }
}

#[no_mangle]
pub extern "C" fn worker_loop() {
    #[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
    {
        speed_kernels::wasm_worker_loop();
    }
}

#[no_mangle]
pub extern "C" fn shutdown_pool() {
    #[cfg(all(target_arch = "wasm32", target_feature = "atomics"))]
    {
        speed_kernels::wasm_shutdown_pool();
    }
}

#[no_mangle]
pub extern "C" fn prove_withdrawal() -> i32 {
    run_prove(false)
}

#[no_mangle]
pub extern "C" fn prove_transfer() -> i32 {
    run_prove(true)
}

#[no_mangle]
pub extern "C" fn proof_ptr() -> *const u8 {
    unsafe { LAST_PROOF.as_ptr() }
}

#[no_mangle]
pub extern "C" fn proof_len() -> usize {
    unsafe { LAST_PROOF.len() }
}

#[no_mangle]
pub extern "C" fn last_attempt() -> u32 {
    unsafe { LAST_ATTEMPT }
}

#[no_mangle]
pub extern "C" fn tree_arity() -> u32 {
    TREE_ARITY as u32
}

#[no_mangle]
pub extern "C" fn tree_levels() -> u32 {
    TREE_LEVELS as u32
}
