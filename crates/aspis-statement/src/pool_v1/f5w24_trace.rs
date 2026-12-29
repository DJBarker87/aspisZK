#![allow(dead_code, unused_imports)]
//! Width-24 (27 base M31 columns = 24 Poseidon2 state + 3 partial-round aux) trace builder
//! and hiding noise injector for the eight-lane pair-forest relation.

use alloc::vec;
use alloc::vec::Vec;
use aspis_core::field::{M31, P};

use crate::poseidon2::MERKLE_NODE_COMPRESSION_V3_TWEAK;
use crate::poseidon24::{
    derive_nullifier_24, derive_owner_key_24, extract_packed_salt_24, merkle_node_compress_24,
    note_commitment_24, permute24_with_quad_trace, Digest24, DOMAIN_CHANGE_SALT,
    DOMAIN_RECIPIENT_SALT, PAIR_EMPTY_ROOTS_24, PAIR_LEAF_COMPRESSION_TWEAK, POSEIDON24_RATE,
    POSEIDON24_WIDTH,
};
use crate::spend::{DOMAIN_NOTE, DOMAIN_NULLIFIER, DOMAIN_OWNER_KEY};
use crate::VALUE_LIMIT;

use super::f5w24_types::{
    IncrementalMerkleTree24, OutputNoteWitness24, PairForestTerminalStatement24,
    PairInputNoteWitness24, PairLatePublicStatement24, PairLeafWitness24, PairLiveSnapshot24,
    PairVerifiedAfterstate24, PaymentPublic24, PrivateTransferPublic24, WithdrawalPublic24,
};

pub const TRACE_ROWS_24: usize = 1024;
pub const STATE_COLS_24: usize = 24;
pub const AUX_COLS_24: usize = 3;
pub const BASE_COLS_24: usize = STATE_COLS_24 + AUX_COLS_24; // 27
pub const PATH_AUX_ROW_START_24: usize = 57 * 16; // 912
pub const VALUE_AUX_ROW_START_24: usize = 63 * 16; // 1008
pub const INPUT_OCCUPANCY_ROW_24: usize = 63 * 16 + 9; // 1017
pub const OUTPUT_OCCUPANCY_ROW_24: usize = 63 * 16 + 10; // 1018
pub const SENTINEL_ROW_24: usize = 63 * 16 + 11; // 1019

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace24 {
    pub state: [Vec<M31>; STATE_COLS_24],
    pub aux: [Vec<M31>; AUX_COLS_24],
}

impl Trace24 {
    pub fn zero() -> Self {
        Self {
            state: [vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24]],
            aux: [vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24], vec![M31::ZERO; TRACE_ROWS_24]],
        }
    }

    pub fn base_column_array(&self, col: usize) -> [M31; TRACE_ROWS_24] {
        let src: &[M31] = if col < STATE_COLS_24 {
            &self.state[col]
        } else {
            &self.aux[col - STATE_COLS_24]
        };
        src.try_into().unwrap()
    }
}

#[inline]
pub const fn path_base_row_24(level: usize) -> usize {
    const LOCALS: [usize; 4] = [1, 5, 9, 13];
    PATH_AUX_ROW_START_24 + (level / 4) * 16 + LOCALS[level % 4]
}

fn write_permutation_24(
    trace: &mut Trace24,
    block: usize,
    pre: [M31; 24],
    absorb: [M31; POSEIDON24_RATE],
) -> [M31; 24] {
    let base = block * 16;
    let mut rows = [[M31::ZERO; 24]; 12];
    let mut aux = [[M31::ZERO; 3]; 4];
    rows[0] = pre;
    let mut st = pre;
    let mut lane = 0;
    while lane < POSEIDON24_RATE {
        st[lane] = st[lane].add(absorb[lane]);
        trace.state[lane][base + 12] = absorb[lane];
        lane += 1;
    }
    permute24_with_quad_trace(&mut st, &mut rows, &mut aux);
    let mut r = 0;
    while r < 12 {
        let mut l = 0;
        while l < 24 {
            trace.state[l][base + r] = rows[r][l];
            l += 1;
        }
        r += 1;
    }
    let mut q = 0;
    while q < 4 {
        trace.aux[0][base + 2 + q] = aux[q][0];
        trace.aux[1][base + 2 + q] = aux[q][1];
        trace.aux[2][base + 2 + q] = aux[q][2];
        q += 1;
    }
    st
}

fn write_sponge_state_24(
    trace: &mut Trace24,
    block_start: usize,
    domain: M31,
    input: &[M31],
) -> [M31; 24] {
    let mut state = [M31::ZERO; 24];
    state[POSEIDON24_RATE] = domain;
    state[POSEIDON24_RATE + 1] = M31(input.len() as u32);
    let mut perm = 0;
    let mut offset = 0;
    while offset < input.len() {
        let end = core::cmp::min(offset + POSEIDON24_RATE, input.len());
        let mut absorb = [M31::ZERO; POSEIDON24_RATE];
        let mut l = 0;
        while offset + l < end {
            absorb[l] = input[offset + l];
            l += 1;
        }
        state = write_permutation_24(trace, block_start + perm, state, absorb);
        perm += 1;
        offset = end;
    }
    state
}

fn write_sponge_24(
    trace: &mut Trace24,
    block_start: usize,
    domain: M31,
    input: &[M31],
) -> Digest24 {
    let state = write_sponge_state_24(trace, block_start, domain, input);
    [
        state[0], state[1], state[2], state[3], state[4],
        state[5], state[6], state[7], state[8], state[9],
    ]
}

#[inline]
fn m31_inv_24(a: M31) -> M31 {
    let mut base = a;
    let mut acc = M31::ONE;
    let mut e = P - 2;
    while e > 0 {
        if e & 1 == 1 {
            acc = acc.mul(base);
        }
        base = base.mul(base);
        e >>= 1u32;
    }
    acc
}

pub fn write_sentinels_24(trace: &mut Trace24, input_cm_lane9: M31, first_out_cm_lane9: M31) {
    trace.state[0][SENTINEL_ROW_24] = input_cm_lane9;
    trace.state[1][SENTINEL_ROW_24] = m31_inv_24(input_cm_lane9);
    trace.state[2][SENTINEL_ROW_24] = first_out_cm_lane9;
    trace.state[3][SENTINEL_ROW_24] = m31_inv_24(first_out_cm_lane9);
}

fn write_node_24(
    trace: &mut Trace24,
    block: usize,
    left: Digest24,
    right: Digest24,
) -> Digest24 {
    let mut pre = [M31::ZERO; 24];
    pre[10..20].copy_from_slice(&right);
    pre[23] = MERKLE_NODE_COMPRESSION_V3_TWEAK;
    let mut absorb = [M31::ZERO; POSEIDON24_RATE];
    absorb[..10].copy_from_slice(&left);
    let out = write_permutation_24(trace, block, pre, absorb);
    [out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7], out[8], out[9]]
}

fn write_pair_leaf_24(
    trace: &mut Trace24,
    block: usize,
    first: Digest24,
    second: Digest24,
    second_occupied: bool,
) -> Digest24 {
    let mut pre = [M31::ZERO; 24];
    pre[10..20].copy_from_slice(&second);
    pre[22] = if second_occupied { M31::ONE } else { M31::ZERO };
    pre[23] = PAIR_LEAF_COMPRESSION_TWEAK;
    let mut absorb = [M31::ZERO; POSEIDON24_RATE];
    absorb[..10].copy_from_slice(&first);
    let out = write_permutation_24(trace, block, pre, absorb);
    [out[0], out[1], out[2], out[3], out[4], out[5], out[6], out[7], out[8], out[9]]
}

fn ordered_24(current: Digest24, sibling: Digest24, bit: M31) -> (Digest24, Digest24) {
    if bit == M31::ZERO {
        (current, sibling)
    } else {
        (sibling, current)
    }
}

fn write_path_aux_24(
    trace: &mut Trace24,
    level: usize,
    bit: M31,
    current: Digest24,
    left: Digest24,
    right: Digest24,
) {
    let base = path_base_row_24(level);
    trace.state[0][base] = bit;
    for l in 0..10 {
        trace.state[1 + l][base] = current[l];
        trace.state[l][base + 1] = left[l];
        trace.state[10 + l][base + 1] = right[l];
    }
}

fn write_value_aux_24(trace: &mut Trace24, values: [u32; 3]) {
    for idx in 0..3 { let raw = values[idx];
        let base = VALUE_AUX_ROW_START_24 + 2 * idx;
        for bit in 0..30 {
            let row = if bit < 10 {
                base
            } else if bit < 20 {
                base + 1
            } else {
                base ^ 12
            };
            trace.state[bit % 10][row] = M31((raw >> (bit as u32)) & 1);
        }
        trace.state[10][base] = M31(raw);
    }
    let partial = values[0] - values[1];
    let r6 = VALUE_AUX_ROW_START_24 + 6;
    let r7 = VALUE_AUX_ROW_START_24 + 7;
    trace.state[0][r6] = M31(values[0]);
    trace.state[1][r6] = M31(values[1]);
    trace.state[2][r6] = M31(partial);
    trace.state[0][r7] = M31(partial);
    trace.state[1][r7] = M31(values[2]);
    // 30-bit decomposition of `partial` in disjoint cells:
    // bits 0..16 in row +6 cols 3..19, bits 16..30 in row +7 cols 2..16.
    for bit in 0..30 {
        let b = M31((partial >> (bit as u32)) & 1);
        if bit < 16 {
            trace.state[3 + bit][r6] = b;
        } else {
            trace.state[2 + (bit - 16)][r7] = b;
        }
    }
}

fn write_input_occupancy_24(
    trace: &mut Trace24,
    second_occupied: M31,
    selected_second: bool,
) {
    trace.state[0][INPUT_OCCUPANCY_ROW_24] = second_occupied;
    trace.state[1][INPUT_OCCUPANCY_ROW_24] = M31(u32::from(selected_second));
}

fn note_input_24(owner: &Digest24, salt: &Digest24, value: u32, asset: M31) -> [M31; 22] {
    let mut out = [M31::ZERO; 22];
    out[..10].copy_from_slice(owner);
    out[10..20].copy_from_slice(salt);
    out[20] = M31(value);
    out[21] = asset;
    out
}

fn build_common_24(
    trace: &mut Trace24,
    input: &PairInputNoteWitness24,
    asset: M31,
) -> Result<(Digest24, Digest24, Digest24, [M31; 24]), ()> {
    if !crate::poseidon24::digest24_canonical(&input.auth_secret)
        || !crate::poseidon24::digest24_canonical(&input.nullifier_key)
    {
        return Err(());
    }
    let ak = write_sponge_24(trace, 3, crate::poseidon24::AUTH_DOMAIN, &input.auth_secret);
    let mut pre = [M31::ZERO; 24];
    pre[10..20].copy_from_slice(&ak);
    pre[23] = crate::poseidon24::OWNER_TWEAK;
    let mut absorb = [M31::ZERO; POSEIDON24_RATE];
    absorb[..10].copy_from_slice(&input.nullifier_key);
    let out = write_permutation_24(trace, 0, pre, absorb);
    let owner: Digest24 = [
        out[0], out[1], out[2], out[3], out[4],
        out[5], out[6], out[7], out[8], out[9],
    ];
    let inp = note_input_24(&owner, &input.salt, input.value, asset);
    let input_leaf = write_sponge_24(trace, 1, DOMAIN_NOTE, &inp);
    if input.selected_second && input.pair_leaf.second_occupied == M31::ZERO {
        return Err(());
    }
    if input.pair_leaf.second_occupied != M31::ZERO && input.pair_leaf.second_occupied != M31::ONE {
        return Err(());
    }
    let sel_bit = M31(u32::from(input.selected_second));
    let other = if input.selected_second {
        input.pair_leaf.first_commitment
    } else {
        input.pair_leaf.second_commitment
    };
    let expected_sel = if input.selected_second {
        input.pair_leaf.second_commitment
    } else {
        input.pair_leaf.first_commitment
    };
    if input_leaf != expected_sel {
        return Err(());
    }
    let (left, right) = ordered_24(input_leaf, other, sel_bit);
    write_path_aux_24(trace, 0, sel_bit, input_leaf, left, right);
    let mut current = write_pair_leaf_24(
        trace,
        4,
        left,
        right,
        input.pair_leaf.second_occupied != M31::ZERO,
    );
    if current != input.pair_leaf.leaf_digest() {
        return Err(());
    }
    for level in 0..20 {
        let bit = M31((input.membership_index >> (level as u32)) & 1);
        let sib = input.membership_siblings[level];
        let (l, r) = ordered_24(current, sib, bit);
        write_path_aux_24(trace, 1 + level, bit, current, l, r);
        current = write_node_24(trace, 5 + level, l, r);
    }
    // Super-root 3 levels (blocks 54, 55, 56; path levels 21, 22, 23).
    for level in 0..3 {
        let bit = M31(u32::from((input.input_lane >> (level as u32)) & 1));
        let sib = input.super_root_siblings[level];
        let (l, r) = ordered_24(current, sib, bit);
        write_path_aux_24(trace, 21 + level, bit, current, l, r);
        current = write_node_24(trace, 54 + level, l, r);
    }
    let mut nf_in = [M31::ZERO; 20];
    nf_in[..10].copy_from_slice(&input.nullifier_key);
    nf_in[10..20].copy_from_slice(&input.salt);
    let nf_state = write_sponge_state_24(trace, 25, DOMAIN_NULLIFIER, &nf_in);
    let nullifier = [
        nf_state[0], nf_state[1], nf_state[2], nf_state[3], nf_state[4],
        nf_state[5], nf_state[6], nf_state[7], nf_state[8], nf_state[9],
    ];
    Ok((current, nullifier, input_leaf, nf_state))
}

fn build_late_append_24(
    trace: &mut Trace24,
    snapshot: PairLiveSnapshot24,
    output_pair: Digest24,
) -> Result<PairVerifiedAfterstate24, ()> {
    if snapshot.sequence != snapshot.next_pair_index {
        return Err(());
    }
    let source = IncrementalMerkleTree24 {
        next_leaf_index: snapshot.next_pair_index,
        root: snapshot.current_root,
        frontier: snapshot.frontier,
    };
    source.validate()?;
    let (next, _) = source.append_one(output_pair)?;
    let mut current = output_pair;
    for level in 0..20 {
        let bit = M31(((snapshot.next_pair_index >> (level as u32)) & 1) as u32);
        let sib = if bit == M31::ZERO {
            PAIR_EMPTY_ROOTS_24[level]
        } else {
            snapshot.frontier[level]
        };
        let (l, r) = ordered_24(current, sib, bit);
        current = write_node_24(trace, 34 + level, l, r);
    }
    if current != next.root {
        return Err(());
    }
    Ok(PairVerifiedAfterstate24 {
        next_pair_index: next.next_leaf_index,
        next_root: next.root,
        next_frontier: next.frontier,
    })
}

pub fn build_transfer_trace_24(
    public: &PrivateTransferPublic24,
    input: &PairInputNoteWitness24,
    recipient: &OutputNoteWitness24,
    change: &OutputNoteWitness24,
    snapshot: PairLiveSnapshot24,
    output_lane: u8,
    checkpoint_sequence: u64,
) -> Result<(Trace24, PairForestTerminalStatement24), ()> {
    PaymentPublic24::PrivateTransfer(*public).validate()?;
    if input.value == 0
        || input.value >= VALUE_LIMIT
        || recipient.value == 0
        || recipient.value >= VALUE_LIMIT
        || change.value >= VALUE_LIMIT
        || recipient
            .value
            .checked_add(change.value)
            .and_then(|s| s.checked_add(public.fee_amount))
            != Some(input.value)
    {
        return Err(());
    }
    let mut trace = Trace24::zero();
    let (anchor, nullifier, input_cm, nf_state) =
        build_common_24(&mut trace, input, public.asset_id)?;
    if anchor != public.anchor_root || nullifier != public.nullifier {
        return Err(());
    }
    let mut chg_salt_absorb = [M31::ZERO; POSEIDON24_RATE];
    chg_salt_absorb[0] = DOMAIN_CHANGE_SALT;
    let chg_salt_st = write_permutation_24(&mut trace, 29, nf_state, chg_salt_absorb);
    let change_salt = extract_packed_salt_24(&chg_salt_st);

    let mut rec_salt_absorb = [M31::ZERO; POSEIDON24_RATE];
    rec_salt_absorb[0] = DOMAIN_RECIPIENT_SALT;
    let rec_salt_st = write_permutation_24(&mut trace, 32, nf_state, rec_salt_absorb);
    let recipient_salt = extract_packed_salt_24(&rec_salt_st);

    let rec_in = note_input_24(&recipient.owner_key, &recipient_salt, recipient.value, public.asset_id);
    let rec_cm = write_sponge_24(&mut trace, 27, DOMAIN_NOTE, &rec_in);
    let chg_in = note_input_24(&change.owner_key, &change_salt, change.value, public.asset_id);
    let chg_cm = write_sponge_24(&mut trace, 30, DOMAIN_NOTE, &chg_in);
    let _ = input_cm;
    if rec_cm != public.recipient_commitment || chg_cm != public.change_commitment {
        return Err(());
    }
    let _output_leaf = PairLeafWitness24::two_outputs(rec_cm, chg_cm)?;
    let output_pair = write_pair_leaf_24(&mut trace, 33, rec_cm, chg_cm, true);
    write_value_aux_24(&mut trace, [input.value, recipient.value, change.value]);
    write_input_occupancy_24(&mut trace, input.pair_leaf.second_occupied, input.selected_second);
    let afterstate = build_late_append_24(&mut trace, snapshot, output_pair)?;
    let stmt = PairForestTerminalStatement24 {
        payment: PaymentPublic24::PrivateTransfer(*public),
        transition: PairLatePublicStatement24 {
            live_snapshot: snapshot,
            candidate_afterstate: afterstate,
            output_lane,
            checkpoint_sequence,
        },
    };
    Ok((trace, stmt))
}

pub fn build_withdrawal_trace_24(
    public: &WithdrawalPublic24,
    input: &PairInputNoteWitness24,
    change: &OutputNoteWitness24,
    snapshot: PairLiveSnapshot24,
    output_lane: u8,
    checkpoint_sequence: u64,
) -> Result<(Trace24, PairForestTerminalStatement24), ()> {
    PaymentPublic24::Withdrawal(*public).validate()?;
    if input.value == 0
        || input.value >= VALUE_LIMIT
        || change.value >= VALUE_LIMIT
        || public
            .amount
            .checked_add(change.value)
            .and_then(|s| s.checked_add(public.fee_amount))
            != Some(input.value)
    {
        return Err(());
    }
    let mut trace = Trace24::zero();
    let (anchor, nullifier, input_cm, nf_state) =
        build_common_24(&mut trace, input, public.asset_id)?;
    if anchor != public.anchor_root || nullifier != public.nullifier {
        return Err(());
    }
    let _ = write_permutation_24(&mut trace, 27, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    let _ = write_permutation_24(&mut trace, 28, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    let mut chg_salt_absorb = [M31::ZERO; POSEIDON24_RATE];
    chg_salt_absorb[0] = DOMAIN_CHANGE_SALT;
    let chg_salt_st = write_permutation_24(&mut trace, 29, nf_state, chg_salt_absorb);
    let change_salt = extract_packed_salt_24(&chg_salt_st);
    let chg_in = note_input_24(&change.owner_key, &change_salt, change.value, public.asset_id);
    let chg_cm = write_sponge_24(&mut trace, 30, DOMAIN_NOTE, &chg_in);
    let _ = write_permutation_24(&mut trace, 32, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    let _ = input_cm;
    if chg_cm != public.change_commitment {
        return Err(());
    }
    let _output_leaf = PairLeafWitness24::single_output(chg_cm)?;
    let output_pair = write_pair_leaf_24(&mut trace, 33, chg_cm, [M31::ZERO; 10], false);
    write_value_aux_24(&mut trace, [input.value, public.amount, change.value]);
    write_input_occupancy_24(&mut trace, input.pair_leaf.second_occupied, input.selected_second);
    let afterstate = build_late_append_24(&mut trace, snapshot, output_pair)?;
    let stmt = PairForestTerminalStatement24 {
        payment: PaymentPublic24::Withdrawal(*public),
        transition: PairLatePublicStatement24 {
            live_snapshot: snapshot,
            candidate_afterstate: afterstate,
            output_lane,
            checkpoint_sequence,
        },
    };
    Ok((trace, stmt))
}

/// Exact predicate identifying relation-free cells of the 27 base columns
/// (`state[0..24]` and `aux[0..3]`). Row 1023 is free in every column and is
/// copy-inactive, serving as the dependent balancing cell for `apply_hiding_noise_24`
/// and `trace_guard_w24`.
pub const fn is_free_base_cell_24(row: usize, col: usize) -> bool {
    if row >= TRACE_ROWS_24 || col >= BASE_COLS_24 {
        return false;
    }
    let blk = row >> 4u32;
    let loc = row & 15;
    if col < STATE_COLS_24 {
        if blk < 57 {
            loc >= 13
        } else if blk < 63 {
            match loc {
                1 | 5 | 9 | 13 => col >= 11,
                2 | 6 | 10 | 14 => col >= 20,
                _ => true,
            }
        } else {
            const B63_FREE: [usize; 16] = [
                11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 4, 11, 0, 11, 0,
            ];
            col >= B63_FREE[loc]
        }
    } else {
        !(blk < 57 && loc >= 2 && loc <= 5)
    }
}

/// Fill every relation-free cell of `state[0..24]` and `aux[0..3]` (`row < 1023`) with
/// uniform M31 noise, then inactive-balance each of the 27 base columns on the dependent
/// copy-inactive free cell `row = 1023` so its sum over all copy-inactive rows is zero.
/// Constrained cells are never touched.
pub fn apply_hiding_noise_24<F: aspis_core::Digest32>(
    trace: &mut Trace24,
    hash: F,
    seed: &[u8; 32],
) {
    let mut counter = 0u64;
    fn draw<F: aspis_core::Digest32>(hash: F, seed: &[u8; 32], counter: &mut u64) -> M31 {
        loop {
            let block = hash.digest(&[b"UNPROVED:V2:F5W24:TRACE-NOISE", seed, &counter.to_le_bytes()]);
            *counter += 1;
            let mut i = 0;
            let mut w = P;
            while i < 8 && w == P {
                w = u32::from_le_bytes(block[4*i..4*i+4].try_into().unwrap()) & 0x7fff_ffff;
                i += 1;
            }
            if w < P { break M31(w); }
        }
    }
    for col in 0..BASE_COLS_24 {
        for row in 0..(TRACE_ROWS_24 - 1) {
            if is_free_base_cell_24(row, col) {
                let v = draw(hash, seed, &mut counter);
                if col < STATE_COLS_24 {
                    trace.state[col][row] = v;
                } else {
                    trace.aux[col - STATE_COLS_24][row] = v;
                }
            }
        }
        // Inactive-balance base column `col` on row 1023 (free in all 27 cols, copy-inactive).
        let mut inactive_sum = M31::ZERO;
        for row in 0..(TRACE_ROWS_24 - 1) {
            if super::f5w24_copy::ACTIVE_ROW_MASKS_24[row >> 4u32] & (1u16 << ((row & 15) as u32)) == 0 {
                let v = if col < STATE_COLS_24 {
                    trace.state[col][row]
                } else {
                    trace.aux[col - STATE_COLS_24][row]
                };
                inactive_sum = inactive_sum.add(v);
            }
        }
        let balance = M31::ZERO.sub(inactive_sum);
        if col < STATE_COLS_24 {
            trace.state[col][TRACE_ROWS_24 - 1] = balance;
        } else {
            trace.aux[col - STATE_COLS_24][TRACE_ROWS_24 - 1] = balance;
        }
        #[cfg(debug_assertions)]
        {
            let mut check = M31::ZERO;
            for row in 0..TRACE_ROWS_24 {
                if super::f5w24_copy::ACTIVE_ROW_MASKS_24[row >> 4u32] & (1u16 << ((row & 15) as u32)) == 0 {
                    let v = if col < STATE_COLS_24 {
                        trace.state[col][row]
                    } else {
                        trace.aux[col - STATE_COLS_24][row]
                    };
                    check = check.add(v);
                }
            }
            debug_assert_eq!(check, M31::ZERO);
        }
    }
}
