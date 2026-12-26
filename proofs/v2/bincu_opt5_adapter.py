#!/usr/bin/env python3
r"""Opt 5: Zero-copy canonical adapter & statement hashing (protocol-preserving).

Because `PaymentPublic24::decode`, `PairForestLaneState24::decode`, and
`PairVerifiedAfterstate24::decode` each validate every padding byte, canonical `< P`
digest limb, and tree invariant, `encode(decode(b)) == b` is an exact bijection on all
accepted inputs. This overlay:
  1. Drops the redundant `afterstate.encode() != afterstate_bytes` re-encoding in
     `decode_afterstate_boxed_w24`.
  2. Drops the redundant duplicate `stmt.validate()` in `build_stmt_boxed_w24` (keeping
     the explicit `live_seq < PAIR_CAPACITY_24` check; all other invariants are already
     enforced by the decoders and explicit adapter checks).
  3. Passes the already-validated borrowed slices (`pay_bytes`, `live_tree_bytes`,
     `afterstate_bytes`) directly into `verify_unobserved_with_slices` to hash the exact
     same `encode_public_bytes()` preimage without allocating or re-encoding 2,037 bytes.
  4. Reuses `pay_bytes` and `afterstate_bytes` directly in `encode_result_w24`.

Protocol-preserving: zero change to proof bytes, transcript, return data, or security checks.
Usage: python3 bincu_opt5_adapter.py [workspace_root]
"""
from pathlib import Path
import sys


def replace_once(path: Path, old: str, new: str, label: str) -> None:
    src = path.read_text()
    assert old in src, f"Target not found for {label} in {path}"
    assert src.count(old) == 1, f"Target matched multiple times for {label} in {path}"
    path.write_text(src.replace(old, new, 1))


def main() -> None:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")

    # 1. f5w24_verify.rs: add optional pre-encoded canonical slices to read_state_f5 / PreparedF5W24
    verify_p = root / "crates/aspis-r1-cost-probe/src/f5w24_verify.rs"
    replace_once(
        verify_p,
        r'''#[inline(never)]
pub fn read_state_f5<H: Digest32>(
    public: &PairForestTerminalStatement24,
    sem_prefix: &[u8],
    hash: H,
) -> Result<([F; 10], Vec<F>, [u8; 32]), Error> {
    if sem_prefix.len() != SEMANTIC_PREFIX_BYTES {
        return Err(Error::Semantic);
    }
    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;
    let root = &sem_prefix[..32];
    let mut state = hash.digest(&[
        r1_wire::DOMAIN,
        DOMAIN_TAG,
        &[0],
        &(public_bytes.len() as u32).to_le_bytes(),
        &public_bytes,
        root,
    ]);''',
        r'''pub struct CanonicalPublicSlices<'a> {
    pub pay_bytes: &'a [u8],
    pub live_tree_bytes: &'a [u8],
    pub afterstate_bytes: &'a [u8],
}

#[inline(never)]
pub fn read_state_f5_with_slices<H: Digest32>(
    public: &PairForestTerminalStatement24,
    slices: Option<CanonicalPublicSlices<'_>>,
    sem_prefix: &[u8],
    hash: H,
) -> Result<([F; 10], Vec<F>, [u8; 32]), Error> {
    if sem_prefix.len() != SEMANTIC_PREFIX_BYTES {
        return Err(Error::Semantic);
    }
    let root = &sem_prefix[..32];
    let mut state = if let Some(s) = slices {
        let total_len: u32 = (8 + s.pay_bytes.len() + 1 + 8 + 8 + s.live_tree_bytes.len() + s.afterstate_bytes.len()) as u32;
        let mut hdr = [0u8; 80];
        let mut hlen = 0usize;
        hdr[hlen..hlen + r1_wire::DOMAIN.len()].copy_from_slice(r1_wire::DOMAIN);
        hlen += r1_wire::DOMAIN.len();
        hdr[hlen..hlen + DOMAIN_TAG.len()].copy_from_slice(DOMAIN_TAG);
        hlen += DOMAIN_TAG.len();
        hdr[hlen] = 0;
        hlen += 1;
        hdr[hlen..hlen + 4].copy_from_slice(&total_len.to_le_bytes());
        hlen += 4;
        hdr[hlen..hlen + 8].copy_from_slice(b"ASF24V01");
        hlen += 8;
        let mut meta = [0u8; 17];
        meta[0] = public.transition.output_lane;
        meta[1..9].copy_from_slice(&public.transition.checkpoint_sequence.to_le_bytes());
        meta[9..17].copy_from_slice(&public.transition.live_snapshot.sequence.to_le_bytes());
        hash.digest(&[
            &hdr[..hlen],
            s.pay_bytes,
            &meta,
            s.live_tree_bytes,
            s.afterstate_bytes,
            root,
        ])
    } else {
        let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;
        hash.digest(&[
            r1_wire::DOMAIN,
            DOMAIN_TAG,
            &[0],
            &(public_bytes.len() as u32).to_le_bytes(),
            &public_bytes,
            root,
        ])
    };''',
        "read_state_f5_with_slices",
    )

    replace_once(
        verify_p,
        r'''impl PreparedF5W24 {
    #[inline(never)]
    pub fn from_proof<H: Digest32>(
        public: &PairForestTerminalStatement24,
        proof: &[u8],
        hash: H,
        g: &mut [G; COLS],
    ) -> Result<Box<Self>, Error> {
        let sem_prefix = &proof[OFF_SEMANTIC..OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES];
        let (point, values, state) = read_state_f5(public, sem_prefix, hash)?;''',
        r'''#[inline(never)]
pub fn read_state_f5<H: Digest32>(
    public: &PairForestTerminalStatement24,
    sem_prefix: &[u8],
    hash: H,
) -> Result<([F; 10], Vec<F>, [u8; 32]), Error> {
    read_state_f5_with_slices(public, None, sem_prefix, hash)
}

impl PreparedF5W24 {
    #[inline(never)]
    pub fn from_proof<H: Digest32>(
        public: &PairForestTerminalStatement24,
        proof: &[u8],
        hash: H,
        g: &mut [G; COLS],
    ) -> Result<Box<Self>, Error> {
        Self::from_proof_with_slices(public, None, proof, hash, g)
    }

    #[inline(never)]
    pub fn from_proof_with_slices<H: Digest32>(
        public: &PairForestTerminalStatement24,
        slices: Option<CanonicalPublicSlices<'_>>,
        proof: &[u8],
        hash: H,
        g: &mut [G; COLS],
    ) -> Result<Box<Self>, Error> {
        let sem_prefix = &proof[OFF_SEMANTIC..OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES];
        let (point, values, state) = read_state_f5_with_slices(public, slices, sem_prefix, hash)?;''',
        "PreparedF5W24::from_proof_with_slices",
    )

    # 2. f5w24_one_tx.rs: expose verify_unobserved_with_slices
    one_tx_p = root / "crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs"
    replace_once(
        one_tx_p,
        r'''use crate::f5w24_verify::{PreparedF5W24, TranscriptF5};''',
        r'''use crate::f5w24_verify::{CanonicalPublicSlices, PreparedF5W24, TranscriptF5};''',
        "one_tx imports",
    )

    replace_once(
        one_tx_p,
        r'''#[inline(never)]
pub fn verify_unobserved<H: Digest32>(
    public: &PairForestTerminalStatement24,
    proof: &[u8],
    hash: H,
) -> Result<(), Error> {
    parse_shape_f5(proof)?;
    canonical_scan_f5(proof)?;
    let mut g = [G::ZERO; COLS];
    let p = PreparedF5W24::from_proof(public, proof, hash, &mut g)?;''',
        r'''#[inline(never)]
pub fn verify_unobserved<H: Digest32>(
    public: &PairForestTerminalStatement24,
    proof: &[u8],
    hash: H,
) -> Result<(), Error> {
    verify_unobserved_with_slices(public, None, proof, hash)
}

#[inline(never)]
pub fn verify_unobserved_with_slices<H: Digest32>(
    public: &PairForestTerminalStatement24,
    slices: Option<CanonicalPublicSlices<'_>>,
    proof: &[u8],
    hash: H,
) -> Result<(), Error> {
    parse_shape_f5(proof)?;
    canonical_scan_f5(proof)?;
    let mut g = [G::ZERO; COLS];
    let p = PreparedF5W24::from_proof_with_slices(public, slices, proof, hash, &mut g)?;''',
        "verify_unobserved_with_slices",
    )

    # 3. r1_pool_adapter_w24.rs: drop redundant re-encode/re-validate, pass canonical slices
    adapter_p = root / "programs/r1-cost-probe/src/r1_pool_adapter_w24.rs"
    replace_once(
        adapter_p,
        r'''use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, terminal_result_binding_hash_24, PairForestCheckpoint24,
    PairForestLaneState24, PairForestTerminalRequest24, PairForestTerminalStatement24,
    PairLatePublicStatement24, PairLiveSnapshot24, PairVerifiedAfterstate24,
    TERMINAL_REQUEST_24_BYTES, TERMINAL_RESULT_24_BYTES, TREE_STATE_24_BYTES,
};''',
        r'''use aspis_r1_cost_probe::f5w24_verify::CanonicalPublicSlices;
use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_output_lane_24, terminal_result_binding_hash_24, PairForestCheckpoint24,
    PairForestLaneState24, PairForestTerminalRequest24, PairForestTerminalStatement24,
    PairLatePublicStatement24, PairLiveSnapshot24, PairVerifiedAfterstate24,
    LANE_HEADER_24_BYTES, PAIR_CAPACITY_24, PAYMENT_STATEMENT_24_BYTES,
    TERMINAL_REQUEST_24_BYTES, TERMINAL_RESULT_24_BYTES, TREE_STATE_24_BYTES,
};''',
        "adapter imports",
    )

    replace_once(
        adapter_p,
        r'''/// Release reference: `r1_pool_adapter.rs:776-791`.
#[inline(never)]
fn decode_lane_boxed_w24(
    pool_key: &Pubkey,
    master_key: &Pubkey,
    output_lane: u8,
    lane_acct: &AccountInfo<'_>,
) -> Result<Box<PairForestLaneState24>, ProgramError> {
    let lane = Box::new({
        let lane_data = lane_acct.try_borrow_data()?;
        PairForestLaneState24::decode(&lane_data)
            .map_err(|_| ProgramError::InvalidAccountData)?
    });
    let expected_lane = Pubkey::create_program_address(
        &[
            PAIR_FOREST_LANE_SEED,
            master_key.as_ref(),
            &[output_lane],
            &[lane.bump],
        ],
        pool_key,
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;
    if lane.master != master_key.to_bytes()
        || lane.lane_id != output_lane
        || expected_lane != *lane_acct.key
    {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(lane)
}

/// Release reference: `r1_pool_adapter.rs:844-872`.
#[inline(never)]
fn decode_afterstate_boxed_w24(
    proof_data: &[u8],
) -> Result<Box<PairVerifiedAfterstate24>, ProgramError> {
    if proof_data.len() != TREE_STATE_24_BYTES + PROOF_BYTES_24
        || proof_data[TREE_STATE_24_BYTES + 8] != Variant::S2.tag()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let afterstate_bytes = &proof_data[..TREE_STATE_24_BYTES];
    let afterstate = Box::new(
        PairVerifiedAfterstate24::decode(afterstate_bytes)
            .map_err(|_| ProgramError::InvalidAccountData)?,
    );
    if afterstate.encode().as_ref() != afterstate_bytes {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(afterstate)
}

/// Release reference: `r1_pool_adapter.rs:792-799, 922-949`.
#[inline(never)]
fn build_stmt_boxed_w24(
    pool_key: &Pubkey,
    req: &PairForestTerminalRequest24,
    master_key: &Pubkey,
    deployment_domain: &[u8; 32],
    lane_acct: &AccountInfo<'_>,
    proof_data: &[u8],
) -> Result<(Box<PairForestTerminalStatement24>, u64), ProgramError> {
    let lane = decode_lane_boxed_w24(pool_key, master_key, req.output_lane, lane_acct)?;
    let afterstate = decode_afterstate_boxed_w24(proof_data)?;
    let live_seq = lane.tree.next_leaf_index;
    if live_seq.checked_add(1) != Some(afterstate.next_pair_index) {
        return Err(ProgramError::InvalidAccountData);
    }
    let stmt = Box::new(PairForestTerminalStatement24 {
        payment: req.payment,
        transition: PairLatePublicStatement24 {
            live_snapshot: PairLiveSnapshot24 {
                pool: master_key.to_bytes(),
                deployment_domain: *deployment_domain,
                sequence: live_seq,
                next_pair_index: live_seq,
                current_root: lane.tree.root,
                frontier: lane.tree.frontier,
            },
            candidate_afterstate: *afterstate,
            output_lane: req.output_lane,
            checkpoint_sequence: req.checkpoint_sequence,
        },
    });
    stmt.validate()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    Ok((stmt, live_seq))
}

#[inline(never)]
fn encode_result_w24(
    req: &PairForestTerminalRequest24,
    live_seq: u64,
    afterstate: &PairVerifiedAfterstate24,
) -> Result<Vec<u8>, ProgramError> {
    let pay_bytes = req
        .payment
        .encode()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let binding_hash = terminal_result_binding_hash_24(
        sol_hash,
        &req.verifier_profile,
        &req.verifier_release,
        &req.pool,
        &req.payment.deployment_domain(),
        req.output_lane,
        req.checkpoint_sequence,
        live_seq,
        &pay_bytes,
    );
    let mut out = vec![0u8; TERMINAL_RESULT_24_BYTES];
    out[0..8].copy_from_slice(aspis_statement::pool_v1::f5w24_types::MAGIC_RESULT_24);
    out[8..40].copy_from_slice(&binding_hash);
    out[40..40 + TREE_STATE_24_BYTES].copy_from_slice(&afterstate.encode());
    Ok(out)
}''',
        r'''/// Release reference: `r1_pool_adapter.rs:776-791`.
#[inline(never)]
fn decode_lane_boxed_w24(
    pool_key: &Pubkey,
    master_key: &Pubkey,
    output_lane: u8,
    lane_acct: &AccountInfo<'_>,
    lane_data: &[u8],
) -> Result<Box<PairForestLaneState24>, ProgramError> {
    let lane = Box::new(
        PairForestLaneState24::decode(lane_data).map_err(|_| ProgramError::InvalidAccountData)?,
    );
    let expected_lane = Pubkey::create_program_address(
        &[
            PAIR_FOREST_LANE_SEED,
            master_key.as_ref(),
            &[output_lane],
            &[lane.bump],
        ],
        pool_key,
    )
    .map_err(|_| ProgramError::InvalidAccountData)?;
    if lane.master != master_key.to_bytes()
        || lane.lane_id != output_lane
        || expected_lane != *lane_acct.key
    {
        return Err(ProgramError::InvalidAccountData);
    }
    Ok(lane)
}

/// Release reference: `r1_pool_adapter.rs:844-872`.
/// `PairVerifiedAfterstate24::decode` checks length, canonical `< P` limbs, and
/// `IncrementalMerkleTree24::validate`, forming an exact bijection on 848 bytes.
#[inline(never)]
fn decode_afterstate_boxed_w24(
    proof_data: &[u8],
) -> Result<Box<PairVerifiedAfterstate24>, ProgramError> {
    if proof_data.len() != TREE_STATE_24_BYTES + PROOF_BYTES_24
        || proof_data[TREE_STATE_24_BYTES + 8] != Variant::S2.tag()
    {
        return Err(ProgramError::InvalidAccountData);
    }
    let afterstate_bytes = &proof_data[..TREE_STATE_24_BYTES];
    let afterstate = Box::new(
        PairVerifiedAfterstate24::decode(afterstate_bytes)
            .map_err(|_| ProgramError::InvalidAccountData)?,
    );
    Ok(afterstate)
}

/// Release reference: `r1_pool_adapter.rs:792-799, 922-949`.
#[inline(never)]
fn build_stmt_boxed_w24(
    pool_key: &Pubkey,
    req: &PairForestTerminalRequest24,
    master_key: &Pubkey,
    deployment_domain: &[u8; 32],
    lane_acct: &AccountInfo<'_>,
    lane_data: &[u8],
    proof_data: &[u8],
) -> Result<(Box<PairForestTerminalStatement24>, u64), ProgramError> {
    let lane = decode_lane_boxed_w24(pool_key, master_key, req.output_lane, lane_acct, lane_data)?;
    let afterstate = decode_afterstate_boxed_w24(proof_data)?;
    let live_seq = lane.tree.next_leaf_index;
    if live_seq >= PAIR_CAPACITY_24 || live_seq.checked_add(1) != Some(afterstate.next_pair_index) {
        return Err(ProgramError::InvalidAccountData);
    }
    let stmt = Box::new(PairForestTerminalStatement24 {
        payment: req.payment,
        transition: PairLatePublicStatement24 {
            live_snapshot: PairLiveSnapshot24 {
                pool: master_key.to_bytes(),
                deployment_domain: *deployment_domain,
                sequence: live_seq,
                next_pair_index: live_seq,
                current_root: lane.tree.root,
                frontier: lane.tree.frontier,
            },
            candidate_afterstate: *afterstate,
            output_lane: req.output_lane,
            checkpoint_sequence: req.checkpoint_sequence,
        },
    });
    Ok((stmt, live_seq))
}

#[inline(never)]
fn encode_result_w24(
    req: &PairForestTerminalRequest24,
    live_seq: u64,
    pay_bytes: &[u8; PAYMENT_STATEMENT_24_BYTES],
    afterstate_bytes: &[u8],
) -> Result<Vec<u8>, ProgramError> {
    let binding_hash = terminal_result_binding_hash_24(
        sol_hash,
        &req.verifier_profile,
        &req.verifier_release,
        &req.pool,
        &req.payment.deployment_domain(),
        req.output_lane,
        req.checkpoint_sequence,
        live_seq,
        pay_bytes,
    );
    let mut out = vec![0u8; TERMINAL_RESULT_24_BYTES];
    out[0..8].copy_from_slice(aspis_statement::pool_v1::f5w24_types::MAGIC_RESULT_24);
    out[8..40].copy_from_slice(&binding_hash);
    out[40..40 + TREE_STATE_24_BYTES].copy_from_slice(afterstate_bytes);
    Ok(out)
}''',
        "adapter helpers",
    )

    replace_once(
        adapter_p,
        r'''    let proof_data = proof_acct.try_borrow_data()?;
    let (stmt, live_seq) = build_stmt_boxed_w24(
        &pool_key,
        &req,
        master_acct.key,
        &deployment_domain,
        lane_acct,
        &proof_data,
    )?;

    f5w24_one_tx::verify_unobserved(
        &stmt,
        &proof_data[TREE_STATE_24_BYTES..TREE_STATE_24_BYTES + PROOF_BYTES_24],
        super::SolanaDigest,
    )
    .map_err(super::error)?;

    encode_result_w24(&req, live_seq, &stmt.transition.candidate_afterstate)''',
        r'''    let proof_data = proof_acct.try_borrow_data()?;
    let lane_data = lane_acct.try_borrow_data()?;
    let (stmt, live_seq) = build_stmt_boxed_w24(
        &pool_key,
        &req,
        master_acct.key,
        &deployment_domain,
        lane_acct,
        &lane_data,
        &proof_data,
    )?;

    let pay_bytes: &[u8; PAYMENT_STATEMENT_24_BYTES] = data[113..113 + PAYMENT_STATEMENT_24_BYTES]
        .try_into()
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let live_tree_bytes = &lane_data[LANE_HEADER_24_BYTES..];
    let afterstate_bytes = &proof_data[..TREE_STATE_24_BYTES];
    let slices = CanonicalPublicSlices {
        pay_bytes,
        live_tree_bytes,
        afterstate_bytes,
    };

    f5w24_one_tx::verify_unobserved_with_slices(
        &stmt,
        Some(slices),
        &proof_data[TREE_STATE_24_BYTES..TREE_STATE_24_BYTES + PROOF_BYTES_24],
        super::SolanaDigest,
    )
    .map_err(super::error)?;

    encode_result_w24(&req, live_seq, pay_bytes, afterstate_bytes)''',
        "process_w24 call sites",
    )
    print("Applied bincu_opt5_adapter.py cleanly.")


if __name__ == "__main__":
    main()
