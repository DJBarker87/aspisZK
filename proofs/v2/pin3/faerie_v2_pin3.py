#!/usr/bin/env python3
"""Aspis V2-PIN-3 Faerie Gold overlay (width-24 derived salts + empty-slot rejection).

Applies on top of a reconstructed V2-PIN-2 tree:
  - `--mode verifier-pool`: applies on top of `pin2/prepare_v2_pin2.sh`
    (verifier + Pool + statement + format + weights + rank).
  - `--mode prover`: applies on top of `prepare_v2_zkfix.sh` + `v2_private_rank.py` +
    `extract/rewrite.py --prover` + `extract/prover.py`
    (statement + format + weights + rank, preserving Aeneas-translatable prover forms).

Implements `docs/v2-128/FAERIE-V2.md` verbatim without modifying any file in
`v2-pin1.sha256` or `v2-pin2.sha256`.
"""
from __future__ import annotations

import argparse
import hashlib
import struct
from pathlib import Path

P = (1 << 31) - 1
TAU = [3, 4, 2, 0, 1]


def compute_recipient_salt_offset_24() -> list[int]:
    h0 = hashlib.sha256(b"Aspis/FaerieGold/recipient-offset/v2/0").digest()
    h1 = hashlib.sha256(b"Aspis/FaerieGold/recipient-offset/v2/1").digest()
    raw = h0 + h1[:8]
    vals = [struct.unpack("<I", raw[4 * i : 4 * i + 4])[0] % P for i in range(10)]
    expected = [
        0x7BDADEE9,
        0x3BE856F4,
        0x2BC8F149,
        0x5EE51F40,
        0x0472058A,
        0x35AFF69E,
        0x630EA046,
        0x30F37B3C,
        0x09BDD504,
        0x520438DA,
    ]
    assert vals == expected, f"offset mismatch: {vals} != {expected}"
    assert all(0 < x < P for x in vals)
    return vals


def s2_row(j: int) -> int:
    out = 0
    for d in range(5):
        out |= ((j >> (2 * d)) & 3) << (2 * TAU[d])
    return out


def rep_once(s: str, old: str, new: str, label: str) -> str:
    cnt = s.count(old)
    assert cnt == 1, f"{label}: expected 1 occurrence, got {cnt}: {old[:140]!r}"
    return s.replace(old, new, 1)


def build_copy_schedule_24_pin3():
    """Build the 139-link, 16-pattern, 211-active-row width-24 Faerie Gold copy schedule."""
    TAG_BASE = 0x4400_0000
    raw = []

    def add(wk, wl, prow, ppat, crow, cpat):
        raw.append((wk, wl, prow, ppat, crow, cpat))

    # 1. Sponge carries (4): (1->2), (25->26), (27->28 transfer), (30->31)
    add(0, 0, 1 * 16 + 11, 0, 2 * 16, 0)
    add(0, 0, 25 * 16 + 11, 0, 26 * 16, 0)
    add(1, 0, 27 * 16 + 11, 0, 28 * 16, 0)
    add(0, 0, 30 * 16 + 11, 0, 31 * 16, 0)

    # 2. OwnerOutput, NullifierKey, InputSaltHead (4 limbs @ 10..14), InputSaltTail (6 limbs @ 0..6)
    add(0, 0, 0 * 16 + 11, 1, 1 * 16 + 12, 1)
    add(0, 0, 0 * 16 + 12, 1, 25 * 16 + 12, 1)
    add(0, 0, 1 * 16 + 12, 5, 25 * 16 + 12, 5)
    add(0, 0, 2 * 16 + 12, 6, 26 * 16 + 12, 6)

    # 3. Value sources (3) & conservation (4)
    add(0, 0, 2 * 16 + 12, 10, 1008, 11)
    add(1, 0, 28 * 16 + 12, 10, 1010, 11)
    add(0, 0, 31 * 16 + 12, 10, 1012, 11)
    add(0, 0, 1008, 11, 1014, 7)
    add(0, 0, 1010, 11, 1014, 8)
    add(0, 0, 1012, 11, 1015, 8)
    add(0, 0, 1014, 9, 1015, 7)

    # 4. Input occupancy & output occupancy + output pair (6)
    path0_base = 57 * 16 + 1  # row 913
    add(0, 0, 4 * 16, 4, 1017, 3)
    add(0, 0, path0_base, 7, 1017, 12)
    add(1, 0, 31 * 16 + 11, 1, 1018, 3)
    add(1, 0, 28 * 16 + 11, 1, 33 * 16 + 12, 1)
    add(2, 0, 31 * 16 + 11, 1, 33 * 16 + 12, 1)
    add(0, 0, 1018, 3, 33 * 16, 4)

    # 5. Late append path (20 levels x 2 = 40 links)
    for level in range(20):
        prev_out = (33 + level) * 16 + 11
        target = 34 + level
        add(3, level, prev_out, 1, target * 16 + 12, 1)
        add(4, level, prev_out, 1, target * 16, 4)

    # 6. Private membership + super-root paths (24 levels x 3 = 72 links)
    path_locals = [1, 5, 9, 13]
    for level in range(24):
        aux = 57 * 16 + (level // 4) * 16 + path_locals[level % 4]
        target = (4 + level) if level <= 20 else (33 + level)
        if level == 0:
            prev_block = 2
        elif level <= 21:
            prev_block = 4 + (level - 1)
        else:
            prev_block = 33 + (level - 1)
        add(0, 0, prev_block * 16 + 11, 1, aux, 2)
        add(0, 0, aux + 1, 1, target * 16 + 12, 1)
        add(0, 0, aux + 1, 4, target * 16, 4)

    # 7. Faerie Gold derived output salts (4) & empty-slot sentinels (2)
    # Patterns 13: 14..18 (4 limbs), 14: 18..24 (6 limbs), 15: [9] (1 limb)
    add(0, 0, 26 * 16 + 11, 13, 30 * 16 + 12, 5)  # 133: ChangeSaltHead (427 -> 492)
    add(0, 0, 26 * 16 + 11, 14, 31 * 16 + 12, 6)  # 134: ChangeSaltTail (427 -> 508)
    add(1, 0, 30 * 16 + 12, 5, 27 * 16 + 12, 5)   # 135: RecipientSaltHead (492 + d[0..4] -> 444)
    add(1, 0, 31 * 16 + 12, 6, 28 * 16 + 12, 6)   # 136: RecipientSaltTail (508 + d[4..10] -> 460)
    add(0, 0, 2 * 16 + 11, 15, 1019, 7)           # 137: InputCmSentinel (43[9] -> 1019[0])
    add(0, 0, 33 * 16 + 12, 15, 1019, 9)          # 138: FirstOutputCmSentinel (540[9] -> 1019[2])

    assert len(raw) == 139, len(raw)

    prod_cnt = [0] * 1024
    cons_cnt = [0] * 1024
    links = []
    for idx, (wk, wl, prow, ppat, crow, cpat) in enumerate(raw):
        pslot = prod_cnt[prow]
        cslot = cons_cnt[crow]
        assert pslot < 2, f"producer overflow on row {prow}"
        assert cslot < 2, f"consumer overflow on row {crow}"
        prod_cnt[prow] += 1
        cons_cnt[crow] += 1
        links.append((TAG_BASE + idx, wk, wl, prow, pslot, ppat, crow, cslot, cpat))

    # Assert exact producer slots for offset links 135 (row 492 -> pslot 0) and 136 (row 508 -> pslot 1)
    assert links[135][0] == 0x4400_0087 and links[135][3] == 492 and links[135][4] == 0
    assert links[136][0] == 0x4400_0088 and links[136][3] == 508 and links[136][4] == 1

    active_masks = [0] * 64
    active_count = 0
    for r in range(1024):
        if prod_cnt[r] > 0 or cons_cnt[r] > 0:
            active_masks[r >> 4] |= 1 << (r & 15)
            active_count += 1
    assert active_count == 211, active_count

    inactive_unique = []
    inactive_groups = []
    for b in range(64):
        imask = (~active_masks[b]) & 0xFFFF
        if imask not in inactive_unique:
            inactive_unique.append(imask)
        inactive_groups.append(inactive_unique.index(imask))

    active_unique = sorted({m for m in active_masks if m != 0})
    active_mask_blocks = [
        [b for b in range(64) if active_masks[b] == m] for m in active_unique
    ]

    gl_pairs = [[] for _ in range(4)]
    gpl_triples = [[] for _ in range(4)]
    tag_terms = {}
    for tag, wk, wl, prow, pslot, ppat, crow, cslot, cpat in links:
        for grp, row, pat in ((pslot, prow, ppat), (2 + cslot, crow, cpat)):
            loc = row & 15
            blk = row >> 4
            if loc not in gl_pairs[grp]:
                gl_pairs[grp].append(loc)
            if (pat, loc) not in gpl_triples[grp]:
                gpl_triples[grp].append((pat, loc))
            tag_terms.setdefault((grp, loc), []).append((blk, tag))

    for g in range(4):
        gl_pairs[g].sort()
        gpl_triples[g].sort()

    gl_index = {}
    gl_groups, gl_locals, gl_offsets = [], [], [0]
    for g in range(4):
        for loc in gl_pairs[g]:
            gl_index[(g, loc)] = len(gl_groups)
            gl_groups.append(g)
            gl_locals.append(loc)
        gl_offsets.append(len(gl_groups))

    gpl_index = {}
    gpl_groups, gpl_pats, gpl_locs, gpl_offsets = [], [], [], [0]
    for g in range(4):
        for pat, loc in gpl_triples[g]:
            gpl_index[(g, pat, loc)] = len(gpl_groups)
            gpl_groups.append(g)
            gpl_pats.append(pat)
            gpl_locs.append(loc)
        gpl_offsets.append(len(gpl_groups))

    tag_offsets = [0]
    tag_blocks = []
    tag_vals = []
    for coord in range(len(gl_groups)):
        g = gl_groups[coord]
        loc = gl_locals[coord]
        for blk, tag in tag_terms[(g, loc)]:
            tag_blocks.append(blk)
            tag_vals.append(tag)
        tag_offsets.append(len(tag_blocks))

    return {
        "links": links,
        "active_masks": active_masks,
        "active_count": active_count,
        "inactive_unique": inactive_unique,
        "inactive_groups": inactive_groups,
        "active_unique": active_unique,
        "active_mask_blocks": active_mask_blocks,
        "gl_index": gl_index,
        "gl_groups": gl_groups,
        "gl_locals": gl_locals,
        "gl_offsets": gl_offsets,
        "gpl_index": gpl_index,
        "gpl_groups": gpl_groups,
        "gpl_pats": gpl_pats,
        "gpl_locs": gpl_locs,
        "gpl_offsets": gpl_offsets,
        "tag_offsets": tag_offsets,
        "tag_blocks": tag_blocks,
        "tag_vals": tag_vals,
    }


def patch_poseidon24(root: Path, offset: list[int]) -> None:
    p = root / "crates/aspis-statement/src/poseidon24.rs"
    s = p.read_text()

    offset_str = ",\n    ".join(f"M31(0x{v:08x})" for v in offset)
    additions = f"""
pub const DOMAIN_DEPOSIT_SALT: M31 = M31(0x4153_0006);

/// Fixed nonzero 10-limb offset digest for Faerie Gold recipient salts (`FAERIE-V2.md` §2.2):
/// SHA-256("Aspis/FaerieGold/recipient-offset/v2/0") || SHA-256(".../v2/1")[0..8],
/// decoded as little-endian u32 words reduced modulo M31.
pub const RECIPIENT_SALT_OFFSET_24: Digest24 = [
    {offset_str},
];

pub fn hash_fields_state_24(domain: M31, input: &[M31]) -> [M31; POSEIDON24_WIDTH] {{
    let mut st = [M31::ZERO; 24];
    st[POSEIDON24_RATE] = domain;
    st[POSEIDON24_RATE + 1] = M31(input.len() as u32);
    if input.is_empty() {{
        permute24(&mut st);
    }} else {{
        let mut offset = 0;
        while offset < input.len() {{
            let end = core::cmp::min(offset + POSEIDON24_RATE, input.len());
            let mut lane = 0;
            while offset + lane < end {{
                st[lane] = st[lane].add(input[offset + lane]);
                lane += 1;
            }}
            permute24(&mut st);
            offset = end;
        }}
    }}
    st
}}
"""
    s = rep_once(
        s,
        """pub fn hash_fields_24(domain: M31, input: &[M31]) -> Digest24 {
    let mut st = [M31::ZERO; 24];
    st[POSEIDON24_RATE] = domain;
    st[POSEIDON24_RATE + 1] = M31(input.len() as u32);
    if input.is_empty() {
        permute24(&mut st);
    } else {
        let mut offset = 0;
        while offset < input.len() {
            let end = core::cmp::min(offset + POSEIDON24_RATE, input.len());
            let mut lane = 0;
            while offset + lane < end {
                st[lane] = st[lane].add(input[offset + lane]);
                lane += 1;
            }
            permute24(&mut st);
            offset = end;
        }
    }
    core::array::from_fn(|i| st[i])
}""",
        additions.lstrip("\n")
        + """
pub fn hash_fields_24(domain: M31, input: &[M31]) -> Digest24 {
    let st = hash_fields_state_24(domain, input);
    [
        st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7], st[8], st[9],
    ]
}""",
        "poseidon24 hash_fields_24",
    )

    s = rep_once(
        s,
        """pub fn derive_nullifier_24(nullifier_key: &Digest24, salt: &Digest24) -> Digest24 {
    let mut input = [M31::ZERO; 20];
    input[..10].copy_from_slice(nullifier_key);
    input[10..20].copy_from_slice(salt);
    hash_fields_24(DOMAIN_NULLIFIER, &input)
}""",
        """/// Full 24-lane final state of the width-24 nullifier sponge (`FAERIE-V2.md` §2.1).
/// Rate lanes `0..10` form the public nullifier; capacity lanes `14..24` derive output salts.
pub fn derive_nullifier_state_24(nullifier_key: &Digest24, salt: &Digest24) -> [M31; 24] {
    let mut input = [M31::ZERO; 20];
    input[..10].copy_from_slice(nullifier_key);
    input[10..20].copy_from_slice(salt);
    hash_fields_state_24(DOMAIN_NULLIFIER, &input)
}

pub fn derive_nullifier_24(nullifier_key: &Digest24, salt: &Digest24) -> Digest24 {
    let st = derive_nullifier_state_24(nullifier_key, salt);
    [
        st[0], st[1], st[2], st[3], st[4], st[5], st[6], st[7], st[8], st[9],
    ]
}

/// Derive Faerie Gold `(change_salt, recipient_salt)` from the final 24-lane nullifier state.
pub fn output_salts_from_state_24(st: &[M31; 24]) -> (Digest24, Digest24) {
    let mut change = [M31::ZERO; POSEIDON24_DIGEST_ELEMS];
    let mut recipient = [M31::ZERO; POSEIDON24_DIGEST_ELEMS];
    let mut i = 0;
    while i < POSEIDON24_DIGEST_ELEMS {
        let cap = st[POSEIDON24_RATE + i];
        change[i] = cap;
        recipient[i] = cap.add(RECIPIENT_SALT_OFFSET_24[i]);
        i += 1;
    }
    (change, recipient)
}

/// Derive Faerie Gold `(change_salt, recipient_salt)` from the spent note's `(nk, salt)`.
pub fn derive_output_salts_24(
    nullifier_key: &Digest24,
    salt: &Digest24,
) -> (Digest24, Digest24) {
    let st = derive_nullifier_state_24(nullifier_key, salt);
    output_salts_from_state_24(&st)
}

/// Valid width-24 deposit position: `lane_id < 8` and `leaf_index < 2^20`.
#[inline]
pub const fn is_valid_deposit_position_24(lane_id: u8, leaf_index: u64) -> bool {
    (lane_id as usize) < 8 && leaf_index < (1u64 << 20)
}

/// Deterministic public width-24 deposit salt (`FAERIE-V2.md` §2.3):
/// one width-24 Poseidon2 permutation under `DOMAIN_DEPOSIT_SALT = 0x4153_0006`.
pub fn derive_deposit_salt_24(lane_id: u8, leaf_index: u64) -> Digest24 {
    assert!(is_valid_deposit_position_24(lane_id, leaf_index));
    hash_fields_24(
        DOMAIN_DEPOSIT_SALT,
        &[M31(u32::from(lane_id)), M31(leaf_index as u32)],
    )
}""",
        "poseidon24 derive_nullifier_24",
    )

    p.write_text(s)


def patch_pair_forest_accounts(root: Path) -> None:
    """Bump Pool master/lane/checkpoint account versions 2 -> 3 matching V1 commit 9ef6d2922b8.

    Because `POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING` embeds all three version bytes,
    this isolates V2-PIN-3 Pool master accounts so pre-fix V2-PIN-2 Pool state fails closed.
    """
    p = root / "crates/aspis-statement/src/pool_v1/pair_forest_accounts.rs"
    s = p.read_text()
    s = rep_once(
        s,
        """pub const POOL_V1_PAIR_FOREST_MASTER_MAGIC: [u8; 4] = *b"ASM8";
pub const POOL_V1_PAIR_FOREST_MASTER_VERSION: u8 = 2;
pub const POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES: usize = 384;

pub const POOL_V1_PAIR_FOREST_LANE_MAGIC: [u8; 4] = *b"ASL8";
pub const POOL_V1_PAIR_FOREST_LANE_VERSION: u8 = 2;
pub const POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES: usize = 80;
pub const POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES: usize =
    POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES + POOL_V1_TREE_STATE_ACCOUNT_BYTES;

pub const POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC: [u8; 4] = *b"ASC8";
pub const POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION: u8 = 2;
pub const POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES: usize = 192;

/// Separate binding for the account forest.  Existing V1 single-tree images
/// must fail closed rather than acquire these semantics by reinterpretation.""",
        """pub const POOL_V1_PAIR_FOREST_MASTER_MAGIC: [u8; 4] = *b"ASM8";
pub const POOL_V1_PAIR_FOREST_MASTER_VERSION: u8 = 3;
pub const POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES: usize = 384;

pub const POOL_V1_PAIR_FOREST_LANE_MAGIC: [u8; 4] = *b"ASL8";
pub const POOL_V1_PAIR_FOREST_LANE_VERSION: u8 = 3;
pub const POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES: usize = 80;
pub const POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES: usize =
    POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES + POOL_V1_TREE_STATE_ACCOUNT_BYTES;

pub const POOL_V1_PAIR_FOREST_CHECKPOINT_MAGIC: [u8; 4] = *b"ASC8";
pub const POOL_V1_PAIR_FOREST_CHECKPOINT_VERSION: u8 = 3;
pub const POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES: usize = 192;

/// Account forest binding for the Faerie Gold derived-salt relation.
/// The embedded version bytes distinguish PIN-3 accounts from earlier forests.""",
        "pair_forest_accounts version bump 2->3",
    )
    p.write_text(s)


def patch_types(root: Path) -> None:
    p = root / "crates/aspis-statement/src/pool_v1/f5w24_types.rs"
    s = p.read_text()

    # D1 format isolation: bump width-24 root-page, lane, and checkpoint account versions (1 -> 2)
    s = rep_once(
        s,
        "pub const ROOT_PAGE_24_VERSION: u8 = 1;",
        "pub const ROOT_PAGE_24_VERSION: u8 = 2;",
        "f5w24_types ROOT_PAGE_24_VERSION 1->2",
    )

    s = rep_once(
        s,
        """pub const MAGIC_LANE_24: &[u8; 8] = b"ASPF24L1";
pub const MAGIC_CHECKPOINT_24: &[u8; 8] = b"ASPF24C1";""",
        """pub const MAGIC_LANE_24: &[u8; 8] = b"ASPF24L1";
pub const LANE_ACCOUNT_24_VERSION: u8 = 2;
pub const MAGIC_CHECKPOINT_24: &[u8; 8] = b"ASPF24C2";
pub const CHECKPOINT_ACCOUNT_24_VERSION: u8 = 2;""",
        "f5w24_types lane/checkpoint version bump 1->2",
    )

    s = rep_once(
        s,
        """        out[0..8].copy_from_slice(MAGIC_LANE_24);
        out[8] = 1;""",
        """        out[0..8].copy_from_slice(MAGIC_LANE_24);
        out[8] = LANE_ACCOUNT_24_VERSION;""",
        "f5w24_types lane encode version",
    )

    s = rep_once(
        s,
        """            || &bytes[0..8] != MAGIC_LANE_24
            || bytes[8] != 1""",
        """            || &bytes[0..8] != MAGIC_LANE_24
            || bytes[8] != LANE_ACCOUNT_24_VERSION""",
        "f5w24_types lane decode version",
    )

    s = rep_once(
        s,
        """                    || !digest24_canonical(&p.recipient_commitment)
                    || !digest24_canonical(&p.change_commitment)
                    || p.fee_amount >= VALUE_LIMIT""",
        """                    || !digest24_canonical(&p.recipient_commitment)
                    || p.recipient_commitment[9] == M31::ZERO
                    || !digest24_canonical(&p.change_commitment)
                    || p.change_commitment[9] == M31::ZERO
                    || p.fee_amount >= VALUE_LIMIT""",
        "f5w24_types transfer validate sentinel",
    )

    s = rep_once(
        s,
        """                    || !digest24_canonical(&p.change_commitment)
                    || p.fee_amount >= VALUE_LIMIT""",
        """                    || !digest24_canonical(&p.change_commitment)
                    || p.change_commitment[9] == M31::ZERO
                    || p.fee_amount >= VALUE_LIMIT""",
        "f5w24_types withdrawal validate sentinel",
    )

    s = rep_once(
        s,
        """    pub fn single_output(first: Digest24) -> Result<Self, ()> {
        if !digest24_canonical(&first) {
            return Err(());
        }""",
        """    pub fn single_output(first: Digest24) -> Result<Self, ()> {
        if !digest24_canonical(&first) || first[9] == M31::ZERO {
            return Err(());
        }""",
        "f5w24_types single_output sentinel",
    )

    s = rep_once(
        s,
        """    pub fn two_outputs(first: Digest24, second: Digest24) -> Result<Self, ()> {
        if !digest24_canonical(&first) || !digest24_canonical(&second) || second[9] == M31::ZERO {
            return Err(());
        }""",
        """    pub fn two_outputs(first: Digest24, second: Digest24) -> Result<Self, ()> {
        if !digest24_canonical(&first)
            || first[9] == M31::ZERO
            || !digest24_canonical(&second)
            || second[9] == M31::ZERO
        {
            return Err(());
        }""",
        "f5w24_types two_outputs sentinel",
    )

    s = rep_once(
        s,
        """#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutputNoteWitness24 {
    pub owner_key: Digest24,
    pub value: u32,
    pub salt: Digest24,
}""",
        """/// Faerie Gold output note witness (`FAERIE-V2.md` §2.2): salts are derived in-circuit
/// from the nullifier sponge capacity lanes and are no longer free witness inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutputNoteWitness24 {
    pub owner_key: Digest24,
    pub value: u32,
}""",
        "f5w24_types OutputNoteWitness24",
    )

    p.write_text(s)


def patch_trace(root: Path, mode: str) -> None:
    p = root / "crates/aspis-statement/src/pool_v1/f5w24_trace.rs"
    s = p.read_text()

    s = rep_once(
        s,
        """use crate::poseidon24::{
    derive_nullifier_24, derive_owner_key_24, merkle_node_compress_24, note_commitment_24,
    permute24_with_quad_trace, Digest24, PAIR_EMPTY_ROOTS_24, POSEIDON24_RATE, POSEIDON24_WIDTH,
};""",
        """use crate::poseidon24::{
    derive_nullifier_24, derive_owner_key_24, merkle_node_compress_24, note_commitment_24,
    output_salts_from_state_24, permute24_with_quad_trace, Digest24, PAIR_EMPTY_ROOTS_24,
    POSEIDON24_RATE, POSEIDON24_WIDTH,
};""",
        "f5w24_trace imports",
    )

    s = rep_once(
        s,
        """pub const INPUT_OCCUPANCY_ROW_24: usize = 63 * 16 + 9; // 1017
pub const OUTPUT_OCCUPANCY_ROW_24: usize = 63 * 16 + 10; // 1018""",
        """pub const INPUT_OCCUPANCY_ROW_24: usize = 63 * 16 + 9; // 1017
pub const OUTPUT_OCCUPANCY_ROW_24: usize = 63 * 16 + 10; // 1018
pub const SENTINEL_ROW_24: usize = 63 * 16 + 11; // 1019""",
        "f5w24_trace SENTINEL_ROW_24",
    )

    s = rep_once(
        s,
        """fn write_sponge_24(
    trace: &mut Trace24,
    block_start: usize,
    domain: M31,
    input: &[M31],
) -> Digest24 {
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
    core::array::from_fn(|i| state[i])
}""",
        """fn write_sponge_state_24(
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

fn write_sentinels_24(trace: &mut Trace24, input_cm_lane9: M31, first_out_cm_lane9: M31) {
    trace.state[0][SENTINEL_ROW_24] = input_cm_lane9;
    trace.state[1][SENTINEL_ROW_24] = m31_inv_24(input_cm_lane9);
    trace.state[2][SENTINEL_ROW_24] = first_out_cm_lane9;
    trace.state[3][SENTINEL_ROW_24] = m31_inv_24(first_out_cm_lane9);
}""",
        "f5w24_trace write_sponge_state_24 + sentinels",
    )

    s = rep_once(
        s,
        """fn build_common_24(
    trace: &mut Trace24,
    input: &PairInputNoteWitness24,
    asset: M31,
) -> Result<(Digest24, Digest24), ()> {
    let owner = write_sponge_24(trace, 0, DOMAIN_OWNER_KEY, &input.nullifier_key);
    let inp = note_input_24(&owner, &input.salt, input.value, asset);
    let input_leaf = write_sponge_24(trace, 1, DOMAIN_NOTE, &inp);
    // Block 3 is canonical zero-input permutation (unused 3rd block slot).
    let _ = write_permutation_24(trace, 3, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);""",
        """fn build_common_24(
    trace: &mut Trace24,
    input: &PairInputNoteWitness24,
    asset: M31,
) -> Result<(Digest24, Digest24, Digest24, [M31; 24]), ()> {
    let owner = write_sponge_24(trace, 0, DOMAIN_OWNER_KEY, &input.nullifier_key);
    let inp = note_input_24(&owner, &input.salt, input.value, asset);
    let input_leaf = write_sponge_24(trace, 1, DOMAIN_NOTE, &inp);
    if input_leaf[9] == M31::ZERO {
        return Err(());
    }
    // Block 3 is canonical zero-input permutation (unused 3rd block slot).
    let _ = write_permutation_24(trace, 3, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);""",
        "f5w24_trace build_common_24 header",
    )

    s = rep_once(
        s,
        """    let mut nf_in = [M31::ZERO; 20];
    nf_in[..10].copy_from_slice(&input.nullifier_key);
    nf_in[10..20].copy_from_slice(&input.salt);
    let nullifier = write_sponge_24(trace, 25, DOMAIN_NULLIFIER, &nf_in);
    Ok((current, nullifier))
}""",
        """    let mut nf_in = [M31::ZERO; 20];
    nf_in[..10].copy_from_slice(&input.nullifier_key);
    nf_in[10..20].copy_from_slice(&input.salt);
    let nf_state = write_sponge_state_24(trace, 25, DOMAIN_NULLIFIER, &nf_in);
    let nullifier = [
        nf_state[0], nf_state[1], nf_state[2], nf_state[3], nf_state[4],
        nf_state[5], nf_state[6], nf_state[7], nf_state[8], nf_state[9],
    ];
    Ok((current, nullifier, input_leaf, nf_state))
}""",
        "f5w24_trace build_common_24 tail",
    )

    s = rep_once(
        s,
        """    let mut trace = Trace24::zero();
    let (anchor, nullifier) = build_common_24(&mut trace, input, public.asset_id)?;
    if anchor != public.anchor_root || nullifier != public.nullifier {
        return Err(());
    }
    let rec_in = note_input_24(&recipient.owner_key, &recipient.salt, recipient.value, public.asset_id);
    let rec_cm = write_sponge_24(&mut trace, 27, DOMAIN_NOTE, &rec_in);
    let _ = write_permutation_24(&mut trace, 29, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    let chg_in = note_input_24(&change.owner_key, &change.salt, change.value, public.asset_id);
    let chg_cm = write_sponge_24(&mut trace, 30, DOMAIN_NOTE, &chg_in);
    let _ = write_permutation_24(&mut trace, 32, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    if rec_cm != public.recipient_commitment || chg_cm != public.change_commitment {
        return Err(());
    }
    let output_leaf = PairLeafWitness24::two_outputs(rec_cm, chg_cm)?;
    let output_pair = write_node_24(&mut trace, 33, rec_cm, chg_cm);
    write_value_aux_24(&mut trace, [input.value, recipient.value, change.value]);
    write_occupancy_24(&mut trace, INPUT_OCCUPANCY_ROW_24, input.pair_leaf, Some(input.selected_second));
    write_occupancy_24(&mut trace, OUTPUT_OCCUPANCY_ROW_24, output_leaf, None);""",
        """    let mut trace = Trace24::zero();
    let (anchor, nullifier, input_cm, nf_state) =
        build_common_24(&mut trace, input, public.asset_id)?;
    if anchor != public.anchor_root || nullifier != public.nullifier {
        return Err(());
    }
    let (change_salt, recipient_salt) = output_salts_from_state_24(&nf_state);
    let rec_in = note_input_24(&recipient.owner_key, &recipient_salt, recipient.value, public.asset_id);
    let rec_cm = write_sponge_24(&mut trace, 27, DOMAIN_NOTE, &rec_in);
    let _ = write_permutation_24(&mut trace, 29, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    let chg_in = note_input_24(&change.owner_key, &change_salt, change.value, public.asset_id);
    let chg_cm = write_sponge_24(&mut trace, 30, DOMAIN_NOTE, &chg_in);
    let _ = write_permutation_24(&mut trace, 32, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    if rec_cm != public.recipient_commitment
        || chg_cm != public.change_commitment
        || rec_cm[9] == M31::ZERO
        || chg_cm[9] == M31::ZERO
    {
        return Err(());
    }
    let output_leaf = PairLeafWitness24::two_outputs(rec_cm, chg_cm)?;
    let output_pair = write_node_24(&mut trace, 33, rec_cm, chg_cm);
    write_value_aux_24(&mut trace, [input.value, recipient.value, change.value]);
    write_occupancy_24(&mut trace, INPUT_OCCUPANCY_ROW_24, input.pair_leaf, Some(input.selected_second));
    write_occupancy_24(&mut trace, OUTPUT_OCCUPANCY_ROW_24, output_leaf, None);
    write_sentinels_24(&mut trace, input_cm[9], rec_cm[9]);""",
        "f5w24_trace build_transfer_trace_24",
    )

    s = rep_once(
        s,
        """    let mut trace = Trace24::zero();
    let (anchor, nullifier) = build_common_24(&mut trace, input, public.asset_id)?;
    if anchor != public.anchor_root || nullifier != public.nullifier {
        return Err(());
    }
    for blk in 27..=29 {
        let _ = write_permutation_24(&mut trace, blk, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    }
    let chg_in = note_input_24(&change.owner_key, &change.salt, change.value, public.asset_id);
    let chg_cm = write_sponge_24(&mut trace, 30, DOMAIN_NOTE, &chg_in);
    let _ = write_permutation_24(&mut trace, 32, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    if chg_cm != public.change_commitment {
        return Err(());
    }
    let output_leaf = PairLeafWitness24::single_output(chg_cm)?;
    let output_pair = write_node_24(&mut trace, 33, chg_cm, [M31::ZERO; 10]);
    write_value_aux_24(&mut trace, [input.value, public.amount, change.value]);
    write_occupancy_24(&mut trace, INPUT_OCCUPANCY_ROW_24, input.pair_leaf, Some(input.selected_second));
    write_occupancy_24(&mut trace, OUTPUT_OCCUPANCY_ROW_24, output_leaf, None);""",
        """    let mut trace = Trace24::zero();
    let (anchor, nullifier, input_cm, nf_state) =
        build_common_24(&mut trace, input, public.asset_id)?;
    if anchor != public.anchor_root || nullifier != public.nullifier {
        return Err(());
    }
    let (change_salt, _recipient_salt) = output_salts_from_state_24(&nf_state);
    for blk in 27..=29 {
        let _ = write_permutation_24(&mut trace, blk, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    }
    let chg_in = note_input_24(&change.owner_key, &change_salt, change.value, public.asset_id);
    let chg_cm = write_sponge_24(&mut trace, 30, DOMAIN_NOTE, &chg_in);
    let _ = write_permutation_24(&mut trace, 32, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    if chg_cm != public.change_commitment || chg_cm[9] == M31::ZERO {
        return Err(());
    }
    let output_leaf = PairLeafWitness24::single_output(chg_cm)?;
    let output_pair = write_node_24(&mut trace, 33, chg_cm, [M31::ZERO; 10]);
    write_value_aux_24(&mut trace, [input.value, public.amount, change.value]);
    write_occupancy_24(&mut trace, INPUT_OCCUPANCY_ROW_24, input.pair_leaf, Some(input.selected_second));
    write_occupancy_24(&mut trace, OUTPUT_OCCUPANCY_ROW_24, output_leaf, None);
    write_sentinels_24(&mut trace, input_cm[9], chg_cm[9]);""",
        "f5w24_trace build_withdrawal_trace_24",
    )

    s = rep_once(
        s,
        """            const B63_FREE: [usize; 16] = [
                11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 0, 11, 0, 11, 0,
            ];""",
        """            const B63_FREE: [usize; 16] = [
                11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 4, 11, 0, 11, 0,
            ];""",
        "f5w24_trace B63_FREE",
    )

    p.write_text(s)


def render_f5w24_copy_rs_pin3(sched: dict, mode: str) -> str:
    links = sched["links"]
    active_masks = sched["active_masks"]
    inactive_unique = sched["inactive_unique"]
    inactive_groups = sched["inactive_groups"]
    active_unique = sched["active_unique"]
    active_mask_blocks = sched["active_mask_blocks"]
    gl_index = sched["gl_index"]
    gl_groups = sched["gl_groups"]
    gl_locals = sched["gl_locals"]
    gl_offsets = sched["gl_offsets"]
    gpl_index = sched["gpl_index"]
    gpl_groups = sched["gpl_groups"]
    gpl_pats = sched["gpl_pats"]
    gpl_locs = sched["gpl_locs"]
    gpl_offsets = sched["gpl_offsets"]
    tag_offsets = sched["tag_offsets"]
    tag_blocks = sched["tag_blocks"]
    tag_vals = sched["tag_vals"]

    n_links = len(links)
    n_gl = len(gl_groups)
    n_gpl = len(gpl_groups)
    n_scratch = n_gl + n_gpl

    # Render DenseDot Selectors24::active (flat unrolled additions, Aeneas-translatable)
    active_lines = ["        let mut dot = DenseDot::new();"]
    for idx_m, (m, blks) in enumerate(zip(active_unique, active_mask_blocks)):
        low_bits = [bit for bit in range(16) if (m >> bit) & 1]
        low_expr = f"self.low[{low_bits[0]}]" + "".join(
            f".add(self.low[{b}])" for b in low_bits[1:]
        )
        if len(blks) <= 6:
            high_expr = f"self.high[{blks[0]}]" + "".join(
                f".add(self.high[{b}])" for b in blks[1:]
            )
            active_lines.append(f"        dot.push({high_expr}, {low_expr});")
        else:
            var = f"s_grp{idx_m}"
            active_lines.append(f"        let mut {var} = self.high[{blks[0]}];")
            for b in blks[1:]:
                active_lines.append(f"        {var} = {var}.add(self.high[{b}]);")
            active_lines.append(f"        dot.push({var}, {low_expr});")
    active_lines.append("        dot.finish()")
    active_body = "\n".join(active_lines)

    link_lines = []
    for tag, wk, wl, prow, pslot, ppat, crow, cslot, cpat in links:
        p_gl = gl_index[(pslot, prow & 15)]
        p_gpl = gpl_index[(pslot, ppat, prow & 15)]
        c_gl = gl_index[(2 + cslot, crow & 15)]
        c_gpl = gpl_index[(2 + cslot, cpat, crow & 15)]
        link_lines.append(
            f"    CopyLink24 {{ tag: {tag}, wk: {wk}, wl: {wl}, "
            f"p_row: {prow}, p_slot: {pslot}, p_pat: {ppat}, p_gl: {p_gl}, p_gpl: {p_gpl}, "
            f"c_row: {crow}, c_slot: {cslot}, c_pat: {cpat}, c_gl: {c_gl}, c_gpl: {c_gpl} }},"
        )
    links_str = "\n".join(link_lines)

    # Host helper function: use Aeneas-translatable form in both modes (flat loops, fn slice_sum)
    helper_body = r'''/// Host-side F-valued copy helper column `H` (1,024 entries; nonzero on active copy rows).
#[cfg(not(target_os = "solana"))]
pub fn build_copy_helper_f5w24(
    trace_state: &[Vec<M31>; POSEIDON24_WIDTH],
    append_index: u64,
    variant: Variant24,
    lambda: QM31,
    chi: QM31,
) -> [QM31; 1024] {
    fn slice_sum(
        trace_state: &[Vec<M31>; 24],
        powers: &[QM31; 24],
        row: usize,
        start: usize,
        len: usize,
    ) -> QM31 {
        let mut acc = QM31::ZERO;
        let mut k = 0usize;
        while k < len {
            acc = acc.add(powers[k].mul_m31(trace_state[start + k][row]));
            k += 1;
        }
        acc
    }

    let mut powers = [QM31::ZERO; 24];
    let mut p = lambda;
    let mut i = 0usize;
    while i < 24 {
        powers[i] = p;
        p = p.mul(lambda);
        i += 1;
    }
    let (off_head, off_tail) = recipient_salt_offsets_24(lambda);

    let mut helper = [QM31::ZERO; 1024];
    let mut idx = 0usize;
    while idx < COPY_LINKS_24_COUNT {
        let link = COPY_LINKS_24[idx];
        if link_weight_24(link.wk, link.wl, append_index, variant) {
            let tag = QM31::from_m31(M31(link.tag));
            let prow = usize::from(link.p_row);
            let crow = usize::from(link.c_row);
            let p_pat_val = match link.p_pat {
                0 => slice_sum(trace_state, &powers, prow, 0, 24),
                1 => slice_sum(trace_state, &powers, prow, 0, 10),
                2 => slice_sum(trace_state, &powers, prow, 1, 10),
                3 => slice_sum(trace_state, &powers, prow, 2, 10),
                4 => slice_sum(trace_state, &powers, prow, 10, 10),
                5 => slice_sum(trace_state, &powers, prow, 10, 4),
                6 => slice_sum(trace_state, &powers, prow, 0, 6),
                7 => powers[0].mul_m31(trace_state[0][prow]),
                8 => powers[0].mul_m31(trace_state[1][prow]),
                9 => powers[0].mul_m31(trace_state[2][prow]),
                10 => powers[0].mul_m31(trace_state[6][prow]),
                11 => powers[0].mul_m31(trace_state[10][prow]),
                12 => powers[0].mul_m31(trace_state[12][prow]),
                13 => slice_sum(trace_state, &powers, prow, 14, 4),
                14 => slice_sum(trace_state, &powers, prow, 18, 6),
                15 => powers[0].mul_m31(trace_state[9][prow]),
                _ => QM31::ZERO,
            };
            let c_pat_val = match link.c_pat {
                0 => slice_sum(trace_state, &powers, crow, 0, 24),
                1 => slice_sum(trace_state, &powers, crow, 0, 10),
                2 => slice_sum(trace_state, &powers, crow, 1, 10),
                3 => slice_sum(trace_state, &powers, crow, 2, 10),
                4 => slice_sum(trace_state, &powers, crow, 10, 10),
                5 => slice_sum(trace_state, &powers, crow, 10, 4),
                6 => slice_sum(trace_state, &powers, crow, 0, 6),
                7 => powers[0].mul_m31(trace_state[0][crow]),
                8 => powers[0].mul_m31(trace_state[1][crow]),
                9 => powers[0].mul_m31(trace_state[2][crow]),
                10 => powers[0].mul_m31(trace_state[6][crow]),
                11 => powers[0].mul_m31(trace_state[10][crow]),
                12 => powers[0].mul_m31(trace_state[12][crow]),
                13 => slice_sum(trace_state, &powers, crow, 14, 4),
                14 => slice_sum(trace_state, &powers, crow, 18, 6),
                15 => powers[0].mul_m31(trace_state[9][crow]),
                _ => QM31::ZERO,
            };
            let p_off = if link.tag == RECIPIENT_SALT_HEAD_TAG {
                off_head
            } else if link.tag == RECIPIENT_SALT_TAIL_TAG {
                off_tail
            } else {
                QM31::ZERO
            };
            let p_ep = tag.add(p_pat_val).add(p_off);
            let c_ep = tag.add(c_pat_val);
            debug_assert_eq!(
                p_ep, c_ep,
                "copy link {} mismatch: p=({},{}) c=({},{})",
                link.tag - 0x4400_0000, prow, link.p_pat, crow, link.c_pat
            );
            let pd = chi.sub(p_ep);
            let cd = chi.sub(c_ep);
            if pd != QM31::ZERO {
                helper[prow] = helper[prow].add(pd.try_inv().unwrap());
            }
            if cd != QM31::ZERO {
                helper[crow] = helper[crow].sub(cd.try_inv().unwrap());
            }
        }
        idx += 1;
    }
    helper
}'''

    return f'''#![allow(dead_code, unused_imports)]
//! Width-24 139-link LogUp copy terminal & host helper builder in native F (`V2-PIN-3`).
//!
//! Extends the 133-link `V2-PIN-2` schedule with the 4 Faerie Gold output-salt links
//! (`ChangeSaltHead/Tail`, `RecipientSaltHead/Tail` with constant offset `RECIPIENT_SALT_OFFSET_24`)
//! and 2 empty-slot sentinel links (`InputCmSentinel`, `FirstOutputCmSentinel` -> row `1019`).
//! Preserves `opt8` lazy u64 accumulation, factored 16-pattern CSE, and Aeneas translatability.

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use super::f5_field::*;
use crate::poseidon24::{{POSEIDON24_WIDTH, RECIPIENT_SALT_OFFSET_24}};

pub const COPY_LINKS_24_COUNT: usize = {n_links};
pub const COPY_PATTERNS_24_COUNT: usize = 16;
pub const COPY_ACTIVE_ROWS_24_COUNT: usize = {sched["active_count"]};

pub const RECIPIENT_SALT_HEAD_TAG: u32 = 0x4400_0087;
pub const RECIPIENT_SALT_TAIL_TAG: u32 = 0x4400_0088;
pub const RECIPIENT_SALT_HEAD_PRODUCER_ROW: usize = 30 * 16 + 12; // 492 (prod slot 0)
pub const RECIPIENT_SALT_TAIL_PRODUCER_ROW: usize = 31 * 16 + 12; // 508 (prod slot 1)

pub const ACTIVE_ROW_MASKS_24: [u16; 64] = {active_masks!r};
pub const INACTIVE_ROW_GROUPS_24: [u8; 64] = {inactive_groups!r};
pub const INACTIVE_GROUP_MASKS_24: [u16; {len(inactive_unique)}] = {inactive_unique!r};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variant24 {{
    PrivateTransfer,
    Withdrawal,
}}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CopyTerminal24 {{
    pub residual: QM31,
    pub active: QM31,
}}

#[derive(Clone, Copy)]
pub struct CopyLink24 {{
    pub tag: u32,
    pub wk: u8,
    pub wl: u8,
    pub p_row: u16,
    pub p_slot: u8,
    pub p_pat: u8,
    pub p_gl: u8,
    pub p_gpl: u8,
    pub c_row: u16,
    pub c_slot: u8,
    pub c_pat: u8,
    pub c_gl: u8,
    pub c_gpl: u8,
}}

pub const COPY_LINKS_24: [CopyLink24; COPY_LINKS_24_COUNT] = [
{links_str}
];

const N_GL: usize = {n_gl};
const N_GPL: usize = {n_gpl};
const N_SCRATCH: usize = {n_scratch};

const GL_LOCALS: [u8; N_GL] = {gl_locals!r};
const GL_OFFSETS: [usize; 5] = {gl_offsets!r};
const GPL_PATS: [u8; N_GPL] = {gpl_pats!r};
const GPL_LOCALS: [u8; N_GPL] = {gpl_locs!r};
const GPL_OFFSETS: [usize; 5] = {gpl_offsets!r};
const TAG_OFFSETS: [u16; N_GL + 1] = {tag_offsets!r};
const TAG_BLOCKS: [u8; {len(tag_blocks)}] = {tag_blocks!r};
const TAG_VALS: [u32; {len(tag_vals)}] = {tag_vals!r};

#[inline(always)]
fn lift_m31(v: M31) -> QM31 {{
    QM31::from_m31(v)
}}

/// Precompute `(offset_head(lambda), offset_tail(lambda))` for links 135 and 136
/// (`sum_{{k=0..4}} lam^(k+1)*d[k]` and `sum_{{k=0..6}} lam^(k+1)*d[4+k]`) using pure `ScalarDot`.
#[inline(always)]
fn recipient_salt_offsets_from_powers(powers: &[QM31; 10]) -> (QM31, QM31) {{
    let mut dh = ScalarDot::new();
    dh.push(powers[0], RECIPIENT_SALT_OFFSET_24[0]);
    dh.push(powers[1], RECIPIENT_SALT_OFFSET_24[1]);
    dh.push(powers[2], RECIPIENT_SALT_OFFSET_24[2]);
    dh.push(powers[3], RECIPIENT_SALT_OFFSET_24[3]);

    let mut dt = ScalarDot::new();
    dt.push(powers[0], RECIPIENT_SALT_OFFSET_24[4]);
    dt.push(powers[1], RECIPIENT_SALT_OFFSET_24[5]);
    dt.push(powers[2], RECIPIENT_SALT_OFFSET_24[6]);
    dt.push(powers[3], RECIPIENT_SALT_OFFSET_24[7]);
    dt.push(powers[4], RECIPIENT_SALT_OFFSET_24[8]);
    dt.push(powers[5], RECIPIENT_SALT_OFFSET_24[9]);

    (dh.finish(), dt.finish())
}}

#[inline(never)]
fn recipient_salt_offsets_24(lambda: QM31) -> (QM31, QM31) {{
    let p_lam = Prepared::new(lambda);
    let mut powers = [QM31::ZERO; 10];
    powers[0] = lambda;
    let mut i = 1usize;
    while i < 6 {{
        powers[i] = p_lam.mul(powers[i - 1]);
        i += 1;
    }}
    recipient_salt_offsets_from_powers(&powers)
}}

pub struct Selectors24 {{
    pub high: [QM31; 64],
    pub low: [QM31; 16],
}}

impl Selectors24 {{
    fn expand<const N: usize>(coords: &[QM31]) -> [QM31; N] {{
        let mut out = [QM31::ZERO; N];
        out[0] = QM31::ONE;
        let mut len = 1usize;
        let mut bit = 0usize;
        while bit < coords.len() {{
            let x = Prepared::new(coords[bit]);
            let mut idx = len;
            while idx > 0 {{
                idx -= 1;
                let parent = out[idx];
                let right = x.mul(parent);
                out[2 * idx] = parent.sub(right);
                out[2 * idx + 1] = right;
            }}
            len <<= 1u32;
            bit += 1;
        }}
        out
    }}

    pub fn boxed_at_point(point: &[QM31; 10]) -> Box<Self> {{
        let high = Self::expand::<64>(&point[..6]);
        let low = Self::expand::<16>(&point[6..]);
        Box::new(Self {{ high, low }})
    }}

    #[inline(always)]
    pub fn row(&self, row: usize) -> QM31 {{
        self.high[row >> 4u32].mul(self.low[row & 15])
    }}

    #[inline(never)]
    pub fn active(&self) -> QM31 {{
{active_body}
    }}
}}

/// Compute all 16 windowed patterns plus `(offset_head(lambda), offset_tail(lambda))`
/// reusing the shared `powers[0..10]` table.
#[inline(never)]
fn pattern_values_and_offsets_24(
    z: &[QM31; POSEIDON24_WIDTH],
    lambda: QM31,
) -> ([QM31; COPY_PATTERNS_24_COUNT], QM31, QM31) {{
    let p_lam = Prepared::new(lambda);
    let mut powers = [QM31::ZERO; 10];
    powers[0] = lambda;
    let mut i = 1;
    while i < 10 {{
        powers[i] = p_lam.mul(powers[i - 1]);
        i += 1;
    }}
    let (off_head, off_tail) = recipient_salt_offsets_from_powers(&powers);

    let lz0 = p_lam.mul(z[0]);
    let lz1 = p_lam.mul(z[1]);
    let lz2 = p_lam.mul(z[2]);
    let lz6 = p_lam.mul(z[6]);
    let lz9 = p_lam.mul(z[9]);
    let lz10 = p_lam.mul(z[10]);
    let lz12 = p_lam.mul(z[12]);

    // w2_4 = sum_{{k=0..4}} lam^(k+1) z[2+k]
    let mut d = DenseDot::new();
    d.push(powers[1], z[3]);
    d.push(powers[2], z[4]);
    d.push(powers[3], z[5]);
    let w2_4 = lz2.add(d.finish());

    // w2_tail = lam^5 z[6] + lam^6 z[7] + lam^7 z[8] + lam^8 z[9]
    let mut d = DenseDot::new();
    d.push(powers[4], z[6]);
    d.push(powers[5], z[7]);
    d.push(powers[6], z[8]);
    d.push(powers[7], z[9]);
    let w2_tail = d.finish();

    let t9 = powers[8].mul(z[10]);
    let t10 = powers[9].mul(z[11]);
    let w2_prefix = w2_4.add(w2_tail).add(t9);
    let w2 = w2_prefix.add(t10);
    let w1 = p_lam.mul(z[1].add(w2_prefix));
    let w0_6 = p_lam.mul(z[0].add(p_lam.mul(z[1].add(w2_4))));
    let w0 = w0_6.add(powers[1].mul(w2_tail));

    // w10_4 = sum_{{k=0..4}} lam^(k+1) z[10+k]
    let mut d = DenseDot::new();
    d.push(powers[1], z[11]);
    d.push(powers[2], z[12]);
    d.push(powers[3], z[13]);
    let w10_4 = lz10.add(d.finish());

    // w14_4 = sum_{{k=0..4}} lam^(k+1) z[14+k] (pattern 13: cap(S)[0..4])
    let mut d = DenseDot::new();
    d.push(powers[0], z[14]);
    d.push(powers[1], z[15]);
    d.push(powers[2], z[16]);
    d.push(powers[3], z[17]);
    let w14_4 = d.finish();

    // w18_2 = lam*z[18] + lam^2*z[19]
    let mut d = DenseDot::new();
    d.push(powers[0], z[18]);
    d.push(powers[1], z[19]);
    let w18_2 = d.finish();

    // tail4 = sum_{{k=0..4}} lam^(k+1) z[20+k]
    let mut d = DenseDot::new();
    d.push(powers[0], z[20]);
    d.push(powers[1], z[21]);
    d.push(powers[2], z[22]);
    d.push(powers[3], z[23]);
    let tail4 = d.finish();

    // w10 = w10_4 + lam^4 * w14_4 + lam^8 * w18_2
    let mut d = DenseDot::new();
    d.push(powers[3], w14_4);
    d.push(powers[7], w18_2);
    let w10 = w10_4.add(d.finish());

    // w18_6 = w18_2 + lam^2 * tail4 (pattern 14: cap(S)[4..10])
    let w18_6 = w18_2.add(powers[1].mul(tail4));

    let lam20 = powers[9].square();
    let mut d = DenseDot::new();
    d.push(powers[9], w10);
    d.push(lam20, tail4);
    let full24 = w0.add(d.finish());

    (
        [
            full24, // 0: 0..24
            w0,     // 1: 0..10
            w1,     // 2: 1..11
            w2,     // 3: 2..12
            w10,    // 4: 10..20
            w10_4,  // 5: 10..14
            w0_6,   // 6: 0..6
            lz0,    // 7: [0]
            lz1,    // 8: [1]
            lz2,    // 9: [2]
            lz6,    // 10: [6]
            lz10,   // 11: [10]
            lz12,   // 12: [12]
            w14_4,  // 13: 14..18
            w18_6,  // 14: 18..24
            lz9,    // 15: [9]
        ],
        off_head,
        off_tail,
    )
}}

#[inline(always)]
fn link_weight_24(wk: u8, wl: u8, append_index: u64, variant: Variant24) -> bool {{
    match wk {{
        0 => true,
        1 => matches!(variant, Variant24::PrivateTransfer),
        2 => matches!(variant, Variant24::Withdrawal),
        3 => ((append_index >> u32::from(wl)) & 1) == 0,
        4 => ((append_index >> u32::from(wl)) & 1) == 1,
        _ => false,
    }}
}}

#[inline(never)]
fn copy_residual_24(
    p_val: [QM31; 2],
    p_wt: [QM31; 2],
    c_val: [QM31; 2],
    c_wt: [QM31; 2],
    helper: QM31,
    chi: QM31,
) -> QM31 {{
    let d0 = chi.sub(p_val[0]);
    let d1 = chi.sub(p_val[1]);
    let d2 = chi.sub(c_val[0]);
    let d3 = chi.sub(c_val[1]);
    let pd = d0.mul(d1);
    let cd = d2.mul(d3);
    let pn = p_wt[0].mul(d1).add(p_wt[1].mul(d0));
    let cn = c_wt[0].mul(d3).add(c_wt[1].mul(d2));
    let unmuted = pd.mul(helper.mul(cd).add(cn)).sub(cd.mul(pn));
    pd.mul(cd).mul(unmuted)
}}

#[inline(never)]
pub fn evaluate_with_selectors_24(
    openings: &[QM31; POSEIDON24_WIDTH],
    h_z: QM31,
    selectors: &Selectors24,
    lambda: QM31,
    chi: QM31,
    append_index: u64,
    variant: Variant24,
) -> CopyTerminal24 {{
    let (patterns, off_head, off_tail) = pattern_values_and_offsets_24(openings, lambda);
    let mut scratch = vec![QM31::ZERO; N_SCRATCH];

    let mut idx = 0usize;
    while idx < COPY_LINKS_24_COUNT {{
        let link = COPY_LINKS_24[idx];
        let active = link_weight_24(link.wk, link.wl, append_index, variant);
        let ph = selectors.high[usize::from(link.p_row >> 4u32)];
        let ch = selectors.high[usize::from(link.c_row >> 4u32)];
        if active {{
            let pg = usize::from(link.p_gl);
            let cg = usize::from(link.c_gl);
            scratch[pg] = scratch[pg].add(ph);
            scratch[cg] = scratch[cg].add(ch);
        }}
        let ppg = N_GL + usize::from(link.p_gpl);
        let cpg = N_GL + usize::from(link.c_gpl);
        scratch[ppg] = scratch[ppg].add(ph);
        scratch[cpg] = scratch[cpg].add(ch);
        idx += 1;
    }}

    let mut values = [QM31::ZERO; 4];
    let mut weights = [QM31::ZERO; 4];

    let mut g = 0usize;
    while g < 4 {{
        let mut wt_acc = QM31::ZERO;
        let mut tag_acc = QM31::ZERO;
        let mut c = GL_OFFSETS[g];
        let c_end = GL_OFFSETS[g + 1];
        while c < c_end {{
            let low = selectors.low[usize::from(GL_LOCALS[c])];
            wt_acc = wt_acc.add(low.mul(scratch[c]));
            let t0 = usize::from(TAG_OFFSETS[c]);
            let t1 = usize::from(TAG_OFFSETS[c + 1]);
            let mut dot = ScalarDot::new();
            let mut t = t0;
            while t < t1 {{
                dot.push(selectors.high[usize::from(TAG_BLOCKS[t])], M31(TAG_VALS[t]));
                t += 1;
            }}
            tag_acc = tag_acc.add(low.mul(dot.finish()));
            c += 1;
        }}
        weights[g] = wt_acc;

        let mut pat_acc = tag_acc;
        let mut pc = GPL_OFFSETS[g];
        let pc_end = GPL_OFFSETS[g + 1];
        while pc < pc_end {{
            let hs = scratch[N_GL + pc];
            let low = selectors.low[usize::from(GPL_LOCALS[pc])];
            let pv = patterns[usize::from(GPL_PATS[pc])];
            pat_acc = pat_acc.add(hs.mul(low).mul(pv));
            pc += 1;
        }}
        values[g] = pat_acc;
        g += 1;
    }}

    // Add Faerie Gold recipient-salt producer offsets (link 135 @ row 492 p0, link 136 @ row 508 p1)
    values[0] = values[0].add(selectors.row(RECIPIENT_SALT_HEAD_PRODUCER_ROW).mul(off_head));
    values[1] = values[1].add(selectors.row(RECIPIENT_SALT_TAIL_PRODUCER_ROW).mul(off_tail));

    let active = selectors.active();
    let residual = active.mul(copy_residual_24(
        [values[0], values[1]],
        [weights[0], weights[1]],
        [values[2], values[3]],
        [weights[2], weights[3]],
        h_z,
        chi,
    ));
    CopyTerminal24 {{ residual, active }}
}}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CopyPairTerminal24 {{
    pub residual1: QM31,
    pub residual2: QM31,
    pub active: QM31,
}}

/// Evaluate two independent copy checks `(lambda1, chi1, h1_z)` and `(lambda2, chi2, h2_z)`
/// while computing selectors, link weights, tags, and pattern-selector products ONCE.
#[inline(never)]
pub fn evaluate_pair_with_selectors_24(
    openings: &[QM31; POSEIDON24_WIDTH],
    h1_z: QM31,
    h2_z: QM31,
    selectors: &Selectors24,
    lambda1: QM31,
    chi1: QM31,
    lambda2: QM31,
    chi2: QM31,
    append_index: u64,
    variant: Variant24,
) -> CopyPairTerminal24 {{
    let mut scratch_raw = vec![[0u64; 5]; N_SCRATCH];
    let mut idx = 0usize;
    while idx < COPY_LINKS_24_COUNT {{
        let link = COPY_LINKS_24[idx];
        let active = link_weight_24(link.wk, link.wl, append_index, variant);
        let ph = selectors.high[usize::from(link.p_row >> 4u32)].0;
        let ch = selectors.high[usize::from(link.c_row >> 4u32)].0;
        if active {{
            let dst = &mut scratch_raw[usize::from(link.p_gl)];
            dst[0] += ph[0] as u64; dst[1] += ph[1] as u64; dst[2] += ph[2] as u64; dst[3] += ph[3] as u64; dst[4] += ph[4] as u64;
            let dst = &mut scratch_raw[usize::from(link.c_gl)];
            dst[0] += ch[0] as u64; dst[1] += ch[1] as u64; dst[2] += ch[2] as u64; dst[3] += ch[3] as u64; dst[4] += ch[4] as u64;
        }}
        let dst = &mut scratch_raw[N_GL + usize::from(link.p_gpl)];
        dst[0] += ph[0] as u64; dst[1] += ph[1] as u64; dst[2] += ph[2] as u64; dst[3] += ph[3] as u64; dst[4] += ph[4] as u64;
        let dst = &mut scratch_raw[N_GL + usize::from(link.c_gpl)];
        dst[0] += ch[0] as u64; dst[1] += ch[1] as u64; dst[2] += ch[2] as u64; dst[3] += ch[3] as u64; dst[4] += ch[4] as u64;
        idx += 1;
    }}
    let mut scratch = vec![QM31::ZERO; N_SCRATCH];
    let mut k = 0usize;
    while k < N_SCRATCH {{
        let r = scratch_raw[k];
        scratch[k] = QM31([
            aspis_core::field::quintic::red1(r[0]),
            aspis_core::field::quintic::red1(r[1]),
            aspis_core::field::quintic::red1(r[2]),
            aspis_core::field::quintic::red1(r[3]),
            aspis_core::field::quintic::red1(r[4]),
        ]);
        k += 1;
    }}
    drop(scratch_raw);

    let (pat1, oh1, ot1) = pattern_values_and_offsets_24(openings, lambda1);
    let (pat2, oh2, ot2) = pattern_values_and_offsets_24(openings, lambda2);
    let mut weights = [QM31::ZERO; 4];
    let mut values1 = [QM31::ZERO; 4];
    let mut values2 = [QM31::ZERO; 4];

    const TAG_BASE: u64 = 0x4400_0000;
    let mut g = 0usize;
    while g < 4 {{
        let mut wt_dot = DenseDot::new();
        let mut tag_dot = DenseDot::new();
        let mut c = GL_OFFSETS[g];
        let c_end = GL_OFFSETS[g + 1];
        while c < c_end {{
            let low = selectors.low[usize::from(GL_LOCALS[c])];
            wt_dot.push(low, scratch[c]);
            let t0 = usize::from(TAG_OFFSETS[c]);
            let t1 = usize::from(TAG_OFFSETS[c + 1]);
            let (mut sh0, mut sh1, mut sh2, mut sh3, mut sh4) = (0u64, 0u64, 0u64, 0u64, 0u64);
            let (mut sd0, mut sd1, mut sd2, mut sd3, mut sd4) = (0u64, 0u64, 0u64, 0u64, 0u64);
            let mut t = t0;
            while t < t1 {{
                let h = selectors.high[usize::from(TAG_BLOCKS[t])].0;
                let d = (TAG_VALS[t] - 0x4400_0000) as u64;
                let h0 = h[0] as u64; sh0 += h0; sd0 += h0 * d;
                let h1 = h[1] as u64; sh1 += h1; sd1 += h1 * d;
                let h2 = h[2] as u64; sh2 += h2; sd2 += h2 * d;
                let h3 = h[3] as u64; sh3 += h3; sd3 += h3 * d;
                let h4 = h[4] as u64; sh4 += h4; sd4 += h4 * d;
                t += 1;
            }}
            let tag_sum = QM31([
                red_u64(fold_m31(sh0) * TAG_BASE + sd0),
                red_u64(fold_m31(sh1) * TAG_BASE + sd1),
                red_u64(fold_m31(sh2) * TAG_BASE + sd2),
                red_u64(fold_m31(sh3) * TAG_BASE + sd3),
                red_u64(fold_m31(sh4) * TAG_BASE + sd4),
            ]);
            tag_dot.push(low, tag_sum);
            c += 1;
        }}
        weights[g] = wt_dot.finish();
        let tag_acc = tag_dot.finish();

        let mut pat_sel = [[0u64; 5]; COPY_PATTERNS_24_COUNT];
        let mut pat_mask = 0u16;
        let mut pc = GPL_OFFSETS[g];
        let pc_end = GPL_OFFSETS[g + 1];
        while pc < pc_end {{
            let hs = scratch[N_GL + pc];
            let low = selectors.low[usize::from(GPL_LOCALS[pc])];
            let p_idx = usize::from(GPL_PATS[pc]);
            let r = hs.mul_raw(low);
            pat_sel[p_idx][0] += r[0];
            pat_sel[p_idx][1] += r[1];
            pat_sel[p_idx][2] += r[2];
            pat_sel[p_idx][3] += r[3];
            pat_sel[p_idx][4] += r[4];
            pat_mask |= 1u16 << (p_idx as u32);
            pc += 1;
        }}
        let mut d1 = DenseDot::new();
        let mut d2 = DenseDot::new();
        let mut p_idx = 0usize;
        while p_idx < COPY_PATTERNS_24_COUNT {{
            if (pat_mask >> (p_idx as u32)) & 1 != 0 {{
                let r = pat_sel[p_idx];
                let s = QM31([
                    aspis_core::field::quintic::red1(r[0]),
                    aspis_core::field::quintic::red1(r[1]),
                    aspis_core::field::quintic::red1(r[2]),
                    aspis_core::field::quintic::red1(r[3]),
                    aspis_core::field::quintic::red1(r[4]),
                ]);
                d1.push(s, pat1[p_idx]);
                d2.push(s, pat2[p_idx]);
            }}
            p_idx += 1;
        }}
        values1[g] = tag_acc.add(d1.finish());
        values2[g] = tag_acc.add(d2.finish());
        g += 1;
    }}

    // Add Faerie Gold recipient-salt producer offsets (link 135 @ row 492 p0, link 136 @ row 508 p1)
    let s492 = selectors.row(RECIPIENT_SALT_HEAD_PRODUCER_ROW);
    let s508 = selectors.row(RECIPIENT_SALT_TAIL_PRODUCER_ROW);
    values1[0] = values1[0].add(s492.mul(oh1));
    values1[1] = values1[1].add(s508.mul(ot1));
    values2[0] = values2[0].add(s492.mul(oh2));
    values2[1] = values2[1].add(s508.mul(ot2));

    let active = selectors.active();
    let residual1 = active.mul(copy_residual_24(
        [values1[0], values1[1]],
        [weights[0], weights[1]],
        [values1[2], values1[3]],
        [weights[2], weights[3]],
        h1_z,
        chi1,
    ));
    let residual2 = active.mul(copy_residual_24(
        [values2[0], values2[1]],
        [weights[0], weights[1]],
        [values2[2], values2[3]],
        [weights[2], weights[3]],
        h2_z,
        chi2,
    ));
    CopyPairTerminal24 {{
        residual1,
        residual2,
        active,
    }}
}}

#[cfg(not(target_os = "solana"))]
pub fn evaluate_literal_24(
    openings: &[QM31; POSEIDON24_WIDTH],
    h_z: QM31,
    selectors: &Selectors24,
    lambda: QM31,
    chi: QM31,
    append_index: u64,
    variant: Variant24,
) -> CopyTerminal24 {{
    let (patterns, off_head, off_tail) = pattern_values_and_offsets_24(openings, lambda);
    let mut p_val = [QM31::ZERO; 2];
    let mut p_wt = [QM31::ZERO; 2];
    let mut c_val = [QM31::ZERO; 2];
    let mut c_wt = [QM31::ZERO; 2];
    for link in COPY_LINKS_24 {{
        let act = link_weight_24(link.wk, link.wl, append_index, variant);
        let ps = selectors.row(usize::from(link.p_row));
        let cs = selectors.row(usize::from(link.c_row));
        let pslot = usize::from(link.p_slot);
        let cslot = usize::from(link.c_slot);
        let p_off = if link.tag == RECIPIENT_SALT_HEAD_TAG {{
            off_head
        }} else if link.tag == RECIPIENT_SALT_TAIL_TAG {{
            off_tail
        }} else {{
            QM31::ZERO
        }};
        p_val[pslot] = p_val[pslot].add(
            ps.mul(lift_m31(M31(link.tag)).add(patterns[usize::from(link.p_pat)]).add(p_off)),
        );
        c_val[cslot] = c_val[cslot].add(
            cs.mul(lift_m31(M31(link.tag)).add(patterns[usize::from(link.c_pat)])),
        );
        if act {{
            p_wt[pslot] = p_wt[pslot].add(ps);
            c_wt[cslot] = c_wt[cslot].add(cs);
        }}
    }}
    let active = selectors.active();
    CopyTerminal24 {{
        residual: active.mul(copy_residual_24(p_val, p_wt, c_val, c_wt, h_z, chi)),
        active,
    }}
}}

{helper_body}
'''


def patch_terminal(root: Path) -> None:
    p = root / "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs"
    s = p.read_text()
    s = rep_once(
        s,
        """    // selected_second is at z[12] on input row 1017
    add_preweighted(
        packed,
        13,
        &[input
            .mul(z[12].mul(QM31::ONE.sub(occ)))
            .add(output.mul(occ.sub(lift_m31(expected))))],
    );
}""",
        """    // selected_second is at z[12] on input row 1017
    add_preweighted(
        packed,
        13,
        &[input
            .mul(z[12].mul(QM31::ONE.sub(occ)))
            .add(output.mul(occ.sub(lift_m31(expected))))],
    );
    // Faerie Gold empty-slot sentinels on row 1019 (lanes 14, 15 -> packed[3] slots 2, 3):
    //   z[0] * z[1] - 1 = 0  (spent input commitment lane 9 nonzero)
    //   z[2] * z[3] - 1 = 0  (first output commitment lane 9 nonzero)
    let sent = sel.row(16 * VALUE_AUX_BLOCK + 11);
    let sent_vals = [
        z[0].mul(z[1]).sub(QM31::ONE),
        z[2].mul(z[3]).sub(QM31::ONE),
    ];
    add_preweighted_shared(packed, 14, &sent_vals, sent);
}""",
        "f5w24_terminal add_occupancy_lanes_24 sentinels",
    )
    p.write_text(s)


def patch_format(root: Path) -> None:
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_format.rs"
    s = p.read_text()
    s = rep_once(
        s,
        'pub const MAGIC: &[u8; 8] = b"ASPIS5BG";',
        'pub const MAGIC: &[u8; 8] = b"ASPIS5FG";',
        "f5w24_format MAGIC",
    )
    s = rep_once(
        s,
        'pub const DOMAIN_TAG: &[u8] = b"v2-f5h-a2t-gaff-b21-q21";',
        'pub const DOMAIN_TAG: &[u8] = b"v2-f5h-a2t-gaff-b21-q21-fg";',
        "f5w24_format DOMAIN_TAG",
    )
    p.write_text(s)

    vp = root / "crates/aspis-r1-cost-probe/src/f5w24_verify.rs"
    if vp.exists():
        vs = vp.read_text()
        if "let mut hdr = [0u8; 80];" in vs:
            vs = rep_once(
                vs,
                "let mut hdr = [0u8; 80];",
                "let mut hdr = [0u8; 96];",
                "f5w24_verify hdr buf for 26-byte DOMAIN_TAG",
            )
            vp.write_text(vs)


def patch_weights(root: Path, active_masks: list[int]) -> None:
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_weights.rs"
    s = p.read_text()

    block_masks = []
    for blk in range(64):
        m = 0
        for loc in range(16):
            j = (blk << 4) | loc
            r = s2_row(j)
            active = (active_masks[r >> 4] >> (r & 15)) & 1
            if not active:
                m |= 1 << loc
        block_masks.append(m)

    unique_masks: list[int] = []
    groups: list[int] = []
    for m in block_masks:
        if m not in unique_masks:
            unique_masks.append(m)
        groups.append(unique_masks.index(m))

    ng = len(unique_masks)

    # Replace S2_INACTIVE_GROUPS and S2_INACTIVE_MASKS
    g_start = s.index("pub const S2_INACTIVE_GROUPS: [u8; 64] = [")
    g_end = s.index("#[inline(always)]\npub fn powers_f")
    new_consts = (
        f"pub const S2_INACTIVE_GROUPS: [u8; 64] = {groups!r};\n"
        f"pub const S2_INACTIVE_MASKS: [u16; {ng}] = {unique_masks!r};\n\n"
    )
    s = s[:g_start] + new_consts + s[g_end:]

    # Replace inactive_groups_f
    ig_start = s.index("fn inactive_groups_f(")
    ig_end = s.index("#[inline(never)]\nfn accum_inactive_and_mask_f")
    new_ig = (
        f"fn inactive_groups_f(eq: &[F; 64]) -> [F; {ng}] {{\n"
        f"    let mut groups = [F::ZERO; {ng}];\n"
        f"    let mut j = 0;\n"
        f"    while j < 64 {{\n"
        f"        let g = S2_INACTIVE_GROUPS[j] as usize;\n"
        f"        groups[g] = groups[g].add(eq[j]);\n"
        f"        j += 1;\n"
        f"    }}\n"
        f"    groups\n"
        f"}}\n\n"
    )
    s = s[:ig_start] + new_ig + s[ig_end:]

    # Replace the m[v][u] = ... block inside accum_inactive_and_mask_f
    # m[v][u] = sum_{g: (unique_masks[g] >> (4*u + v)) & 1 != 0} groups[g]
    a_start = s.index("    let groups = inactive_groups_f(eq);\n")
    a_end = s.index("    let mut i = 0;\n", a_start)

    # Deduplicate identical group-index sets across the 16 (u, v) cells for minimal F::add count
    cell_sets = {}
    unique_sets: list[tuple[int, ...]] = []
    for u in range(4):
        for v in range(4):
            bit = 4 * u + v
            gs = tuple(g for g, mask in enumerate(unique_masks) if (mask >> bit) & 1)
            cell_sets[(v, u)] = gs
            if gs not in unique_sets:
                unique_sets.append(gs)

    lines = ["    let groups = inactive_groups_f(eq);"]
    set_var = {}
    for idx_s, gs in enumerate(unique_sets):
        var = f"s{idx_s}"
        set_var[gs] = var
        if not gs:
            expr = "F::ZERO"
        else:
            expr = f"groups[{gs[0]}]" + "".join(f".add(groups[{g}])" for g in gs[1:])
        lines.append(f"    let {var} = {expr};")
    for u in range(4):
        for v in range(4):
            lines.append(f"    m[{v}][{u}] = {set_var[cell_sets[(v, u)]]};")
    lines.append("")
    s = s[:a_start] + "\n".join(lines) + "\n" + s[a_end:]

    p.write_text(s)


def patch_rank(root: Path, mode: str) -> None:
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_rank.rs"
    s = p.read_text()
    if mode == "prover":
        s = rep_once(
            s,
            "assert!(na == 207 && ns == 280);",
            "assert!(na == 211 && ns == 280);",
            "f5w24_rank prover na==211",
        )
        s = rep_once(
            s,
            "/// Group sizes in elimination order are 744, 280, 1,634 and 414.",
            "/// Group sizes in elimination order are 744, 280, 1,626 and 422.",
            "f5w24_rank prover group sizes doc",
        )
    else:
        s = rep_once(
            s,
            "assert_eq!((0..1024).filter(|&j| active(j)).count(), 207);",
            "assert_eq!((0..1024).filter(|&j| active(j)).count(), 211);",
            "f5w24_rank verifier-pool active==211",
        )
    p.write_text(s)


def patch_pool_w24(root: Path) -> None:
    p = root / "programs/aspis-pool/src/pair_forest_w24.rs"
    s = p.read_text()

    # 1. Constants: AS2D v2 header = 64 bytes, DOMAIN_DEPOSIT_SALT_24 = 0x4153_0006
    s = rep_once(
        s,
        """pub const POOL_V24_DEPOSIT_HEADER_BYTES: usize = 96;
pub const POOL_V24_DEPOSIT_INSTRUCTION_BYTES: usize = POOL_V24_DEPOSIT_HEADER_BYTES;
pub const POOL_V24_DEPOSIT_MAX_BYTES: usize =
    POOL_V24_DEPOSIT_HEADER_BYTES + POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES;""",
        """pub const POOL_V24_DEPOSIT_INSTRUCTION_VERSION: u8 = 2;
pub const POOL_V24_DEPOSIT_HEADER_BYTES: usize = 64;
pub const POOL_V24_DEPOSIT_INSTRUCTION_BYTES: usize = POOL_V24_DEPOSIT_HEADER_BYTES;
pub const POOL_V24_DEPOSIT_MAX_BYTES: usize =
    POOL_V24_DEPOSIT_HEADER_BYTES + POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES;""",
        "pool_w24 deposit header constants",
    )

    s = rep_once(
        s,
        "const DOMAIN_NOTE_24: M31 = M31(0x4153_0003);",
        "const DOMAIN_NOTE_24: M31 = M31(0x4153_0003);\nconst DOMAIN_DEPOSIT_SALT_24: M31 = M31(0x4153_0006);",
        "pool_w24 DOMAIN_DEPOSIT_SALT_24",
    )

    # 2. Add Aeneas-translatable derive_deposit_salt_24_pool next to note_commitment_24_pool
    s = rep_once(
        s,
        "fn note_commitment_24_pool(",
        """/// Deterministic Pool-derived deposit salt (`FAERIE-V2.md` §2.3):
/// one width-24 Poseidon2 permutation on `[lane_id, leaf_index, 0^12, DOMAIN_DEPOSIT_SALT_24, 2, 0^8]`.
fn derive_deposit_salt_24_pool(lane_id: u8, leaf_index: u64) -> Digest24 {
    let mut st = [M31::ZERO; 24];
    st[0] = M31(u32::from(lane_id));
    st[1] = M31(leaf_index as u32);
    st[POSEIDON24_RATE] = DOMAIN_DEPOSIT_SALT_24;
    st[POSEIDON24_RATE + 1] = M31(2u32);
    permute24_pool(&mut st);
    digest_from_state_24(&st)
}

fn note_commitment_24_pool(""",
        "pool_w24 derive_deposit_salt_24_pool",
    )

    # 3. Replace AS2D encoder, request struct, and decoder with AS2D v2 (64-byte header)
    s = rep_once(
        s,
        """/// Encode a width-24 deposit instruction with optional opaque encrypted-note payload
/// (`0..=POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES`, parity with V1 `deposit_transport.rs`).
pub fn encode_pair_forest_deposit_w24_instruction_with_payload(
    owner_key: &Digest24,
    salt: &Digest24,
    amount: u32,
    encrypted_note_payload: &[u8],
) -> Result<Vec<u8>, ProgramError> {
    if amount == 0 || amount >= aspis_statement::VALUE_LIMIT {
        return Err(PoolV1ProgramError::InvalidDepositAmount.into());
    }
    if encrypted_note_payload.len() > POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES {
        return Err(PoolV1ProgramError::InvalidEncryptedNotePayload.into());
    }
    if !digest24_canonical(owner_key) || !digest24_canonical(salt) {
        return Err(ProgramError::InvalidInstructionData);
    }
    let payload_len = encrypted_note_payload.len() as u16;
    let mut out = vec![0u8; POOL_V24_DEPOSIT_HEADER_BYTES + encrypted_note_payload.len()];
    out[0..4].copy_from_slice(&POOL_V24_DEPOSIT_MAGIC);
    out[4] = crate::instruction::POOL_V1_INSTRUCTION_VERSION;
    out[5] = 0;
    out[6] = ROOT_PAGE_24_DIGEST_VER;
    out[7] = 0;
    out[8..48].copy_from_slice(&encode_digest24_canonical(owner_key));
    out[48..88].copy_from_slice(&encode_digest24_canonical(salt));
    out[88..92].copy_from_slice(&amount.to_le_bytes());
    out[92..94].copy_from_slice(&payload_len.to_le_bytes());
    out[94..96].copy_from_slice(&[0u8; 2]);
    if !encrypted_note_payload.is_empty() {
        out[POOL_V24_DEPOSIT_HEADER_BYTES..].copy_from_slice(encrypted_note_payload);
    }
    Ok(out)
}

/// Encode a width-24 deposit instruction with empty encrypted-note payload (96 bytes, magic `AS2D`).
pub fn encode_pair_forest_deposit_w24_instruction(
    owner_key: &Digest24,
    salt: &Digest24,
    amount: u32,
) -> Result<[u8; POOL_V24_DEPOSIT_HEADER_BYTES], ProgramError> {
    let encoded =
        encode_pair_forest_deposit_w24_instruction_with_payload(owner_key, salt, amount, &[])?;
    let mut out = [0u8; POOL_V24_DEPOSIT_HEADER_BYTES];
    out.copy_from_slice(&encoded);
    Ok(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestDepositW24Request {
    pub owner_key: Digest24,
    pub salt: Digest24,
    pub amount: u32,
    pub encrypted_note_payload_len: u16,
}

/// Decode `AS2D` deposit instruction with optional opaque encrypted-note payload
/// (`pair_forest.rs:335-339`, `deposit_transport.rs:107-167`).
pub fn decode_pair_forest_deposit_w24_instruction(
    bytes: &[u8],
) -> Result<PairForestDepositW24Request, ProgramError> {
    if bytes.len() < POOL_V24_DEPOSIT_HEADER_BYTES
        || bytes[0..4] != POOL_V24_DEPOSIT_MAGIC[..]
        || bytes[4] != crate::instruction::POOL_V1_INSTRUCTION_VERSION
        || bytes[5] != 0
        || bytes[6] != ROOT_PAGE_24_DIGEST_VER
        || bytes[7] != 0
        || bytes[94] != 0
        || bytes[95] != 0
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let declared_payload_len_u16 = u16::from_le_bytes([bytes[92], bytes[93]]);
    let declared_payload_len = usize::from(declared_payload_len_u16);
    if declared_payload_len > POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES {
        return Err(PoolV1ProgramError::InvalidEncryptedNotePayload.into());
    }
    if bytes.len() != POOL_V24_DEPOSIT_HEADER_BYTES + declared_payload_len
        || bytes.len() > POOL_V24_DEPOSIT_MAX_BYTES
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let owner_key = decode_digest24_canonical(bytes[8..48].try_into().unwrap())
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let salt = decode_digest24_canonical(bytes[48..88].try_into().unwrap())
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let amount = u32::from_le_bytes(bytes[88..92].try_into().unwrap());
    if amount == 0 || amount >= aspis_statement::VALUE_LIMIT {
        return Err(PoolV1ProgramError::InvalidDepositAmount.into());
    }
    Ok(PairForestDepositW24Request {
        owner_key,
        salt,
        amount,
        encrypted_note_payload_len: declared_payload_len_u16,
    })
}""",
        """/// Encode a width-24 Faerie Gold `AS2D` v2 deposit instruction (`FAERIE-V2.md` §5.1)
/// with depositor-chosen `lane_id`, `expected_leaf_index`, and optional opaque encrypted-note payload.
pub fn encode_pair_forest_deposit_w24_instruction_with_payload(
    owner_key: &Digest24,
    amount: u32,
    lane_id: u8,
    expected_leaf_index: u64,
    encrypted_note_payload: &[u8],
) -> Result<Vec<u8>, ProgramError> {
    if amount == 0 || amount >= aspis_statement::VALUE_LIMIT {
        return Err(PoolV1ProgramError::InvalidDepositAmount.into());
    }
    if encrypted_note_payload.len() > POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES {
        return Err(PoolV1ProgramError::InvalidEncryptedNotePayload.into());
    }
    if !digest24_canonical(owner_key)
        || usize::from(lane_id) >= LANE_COUNT_24
        || expected_leaf_index >= PAIR_CAPACITY_24
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let payload_len = encrypted_note_payload.len() as u16;
    let mut out = vec![0u8; POOL_V24_DEPOSIT_HEADER_BYTES + encrypted_note_payload.len()];
    out[0..4].copy_from_slice(&POOL_V24_DEPOSIT_MAGIC);
    out[4] = POOL_V24_DEPOSIT_INSTRUCTION_VERSION;
    out[5] = 0;
    out[6] = ROOT_PAGE_24_DIGEST_VER;
    out[7] = 0;
    out[8..48].copy_from_slice(&encode_digest24_canonical(owner_key));
    out[48..52].copy_from_slice(&amount.to_le_bytes());
    out[52] = lane_id;
    out[53] = 0;
    out[54..56].copy_from_slice(&payload_len.to_le_bytes());
    out[56..64].copy_from_slice(&expected_leaf_index.to_le_bytes());
    if !encrypted_note_payload.is_empty() {
        out[POOL_V24_DEPOSIT_HEADER_BYTES..].copy_from_slice(encrypted_note_payload);
    }
    Ok(out)
}

/// Encode a width-24 Faerie Gold `AS2D` v2 deposit instruction with empty encrypted-note payload (64 bytes).
pub fn encode_pair_forest_deposit_w24_instruction(
    owner_key: &Digest24,
    amount: u32,
    lane_id: u8,
    expected_leaf_index: u64,
) -> Result<[u8; POOL_V24_DEPOSIT_HEADER_BYTES], ProgramError> {
    let encoded = encode_pair_forest_deposit_w24_instruction_with_payload(
        owner_key,
        amount,
        lane_id,
        expected_leaf_index,
        &[],
    )?;
    let mut out = [0u8; POOL_V24_DEPOSIT_HEADER_BYTES];
    out.copy_from_slice(&encoded);
    Ok(out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestDepositW24Request {
    pub owner_key: Digest24,
    pub amount: u32,
    pub lane_id: u8,
    pub expected_leaf_index: u64,
    pub encrypted_note_payload_len: u16,
}

/// Decode `AS2D` v2 deposit instruction (`FAERIE-V2.md` §5.1, `pair_forest.rs:335-339`,
/// `codex/fg-deposit-20261211:deposit_transport.rs:107-167`).
pub fn decode_pair_forest_deposit_w24_instruction(
    bytes: &[u8],
) -> Result<PairForestDepositW24Request, ProgramError> {
    if bytes.len() < POOL_V24_DEPOSIT_HEADER_BYTES
        || bytes[0..4] != POOL_V24_DEPOSIT_MAGIC[..]
        || bytes[4] != POOL_V24_DEPOSIT_INSTRUCTION_VERSION
        || bytes[5] != 0
        || bytes[6] != ROOT_PAGE_24_DIGEST_VER
        || bytes[7] != 0
        || bytes[53] != 0
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let declared_payload_len_u16 = u16::from_le_bytes([bytes[54], bytes[55]]);
    let declared_payload_len = usize::from(declared_payload_len_u16);
    if declared_payload_len > POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES {
        return Err(PoolV1ProgramError::InvalidEncryptedNotePayload.into());
    }
    if bytes.len() != POOL_V24_DEPOSIT_HEADER_BYTES + declared_payload_len
        || bytes.len() > POOL_V24_DEPOSIT_MAX_BYTES
    {
        return Err(ProgramError::InvalidInstructionData);
    }
    let owner_key = decode_digest24_canonical(bytes[8..48].try_into().unwrap())
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let amount = u32::from_le_bytes(bytes[48..52].try_into().unwrap());
    if amount == 0 || amount >= aspis_statement::VALUE_LIMIT {
        return Err(PoolV1ProgramError::InvalidDepositAmount.into());
    }
    let lane_id = bytes[52];
    if usize::from(lane_id) >= LANE_COUNT_24 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let expected_leaf_index = u64::from_le_bytes(bytes[56..64].try_into().unwrap());
    if expected_leaf_index >= PAIR_CAPACITY_24 {
        return Err(ProgramError::InvalidInstructionData);
    }
    Ok(PairForestDepositW24Request {
        owner_key,
        amount,
        lane_id,
        expected_leaf_index,
        encrypted_note_payload_len: declared_payload_len_u16,
    })
}""",
        "pool_w24 AS2D v2 codec",
    )

    # 4. Update compute_deposit_append_w24 and load_deposit_inputs_24
    s = rep_once(
        s,
        """/// Helper to compute deposit append in its own SBF stack frame (`pair_forest.rs:1126-1158`).
#[inline(never)]
fn compute_deposit_append_w24(
    master_key: &Pubkey,
    lane: &PairForestLaneState24,
    owner_key: &Digest24,
    amount: u32,
    asset_id: aspis_core::field::M31,
    salt: &Digest24,
) -> Result<(u8, u64, Digest24, Box<[u8; LANE_ACCOUNT_24_BYTES]>), ProgramError> {
    let commitment = note_commitment_24_pool(owner_key, amount, asset_id, salt);
    let lane_id = pair_forest_output_lane_24(&commitment)
        .map_err(|_| PoolV1ProgramError::NonCanonicalLeaf)?;
    if !digest24_canonical(&commitment) {
        return Err(PoolV1ProgramError::NonCanonicalLeaf.into());
    }
    let zero_digest = [M31::ZERO; 10];
    let leaf_digest = merkle_node_compress_24_pool(&commitment, &zero_digest);
    let next_tree = append_one_24_pool(&lane.tree, leaf_digest)?;
    let next_seq = next_tree.next_leaf_index;
    let next_root = next_tree.root;
    let next_lane = Box::new(PairForestLaneState24 {
        master: master_key.to_bytes(),
        lane_id,
        bump: lane.bump,
        tree: next_tree,
    });
    let next_lane_image = Box::new(next_lane.encode());
    Ok((lane_id, next_seq, next_root, next_lane_image))
}""",
        """/// Helper to compute Faerie Gold deposit salt, commitment, empty-slot rejection, and append
/// in its own SBF stack frame (`FAERIE-V2.md` §5.2, `codex/fg-deposit-20261211:pair_forest.rs:1312-1340`).
#[inline(never)]
fn compute_deposit_append_w24(
    master_key: &Pubkey,
    lane: &PairForestLaneState24,
    lane_id: u8,
    owner_key: &Digest24,
    amount: u32,
    asset_id: aspis_core::field::M31,
) -> Result<(u64, Digest24, Box<[u8; LANE_ACCOUNT_24_BYTES]>), ProgramError> {
    let salt = derive_deposit_salt_24_pool(lane_id, lane.tree.next_leaf_index);
    let commitment = note_commitment_24_pool(owner_key, amount, asset_id, &salt);
    if !digest24_canonical(&commitment) || commitment[9] == M31::ZERO {
        return Err(PoolV1ProgramError::NonCanonicalLeaf.into());
    }
    let zero_digest = [M31::ZERO; 10];
    let leaf_digest = merkle_node_compress_24_pool(&commitment, &zero_digest);
    let next_tree = append_one_24_pool(&lane.tree, leaf_digest)?;
    let next_seq = next_tree.next_leaf_index;
    let next_root = next_tree.root;
    let next_lane = Box::new(PairForestLaneState24 {
        master: master_key.to_bytes(),
        lane_id,
        bump: lane.bump,
        tree: next_tree,
    });
    let next_lane_image = Box::new(next_lane.encode());
    Ok((next_seq, next_root, next_lane_image))
}""",
        "pool_w24 compute_deposit_append_w24",
    )

    s = rep_once(
        s,
        """    if lane.tree.next_leaf_index >= PAIR_CAPACITY_24 {
        return Err(PoolV1ProgramError::TreeFull.into());
    }

    let (lane_id, next_seq, next_root, next_lane_image) = compute_deposit_append_w24(
        master_acct.key,
        &lane,
        &req.owner_key,
        req.amount,
        master.identity.asset_id,
        &req.salt,
    )?;
    if master.initialized_lane_mask & (1u8 << u32::from(lane_id)) == 0 {
        return Err(PoolV1ProgramError::StateHistoryMismatch.into());
    }
    if !stored_bump_address_matches(
        &[
            POOL_V1_PAIR_FOREST_LANE_SEED,
            master_acct.key.as_ref(),
            &[lane_id],
            &[lane.bump],
        ],
        program_id,
        lane_acct.key,
    ) {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }
    if lane.master != master_acct.key.to_bytes() || lane.lane_id != lane_id {
        return Err(PoolV1ProgramError::StateHistoryMismatch.into());
    }""",
        """    let lane_id = req.lane_id;
    if master.initialized_lane_mask & (1u8 << u32::from(lane_id)) == 0 {
        return Err(PoolV1ProgramError::StateHistoryMismatch.into());
    }
    if !stored_bump_address_matches(
        &[
            POOL_V1_PAIR_FOREST_LANE_SEED,
            master_acct.key.as_ref(),
            &[lane_id],
            &[lane.bump],
        ],
        program_id,
        lane_acct.key,
    ) {
        return Err(PoolV1ProgramError::InvalidPoolStateAddress.into());
    }
    if lane.master != master_acct.key.to_bytes() || lane.lane_id != lane_id {
        return Err(PoolV1ProgramError::StateHistoryMismatch.into());
    }
    if lane.tree.next_leaf_index >= PAIR_CAPACITY_24 {
        return Err(PoolV1ProgramError::TreeFull.into());
    }
    if req.expected_leaf_index != lane.tree.next_leaf_index {
        return Err(PoolV1ProgramError::StaleDepositLeafIndex.into());
    }

    let (next_seq, next_root, next_lane_image) = compute_deposit_append_w24(
        master_acct.key,
        &lane,
        lane_id,
        &req.owner_key,
        req.amount,
        master.identity.asset_id,
    )?;""",
        "pool_w24 load_deposit_inputs_24",
    )

    p.write_text(s)


def format_u8_32(digest: bytes) -> str:
    r1 = ", ".join(f"0x{b:02x}" for b in digest[:16])
    r2 = ", ".join(f"0x{b:02x}" for b in digest[16:])
    return f"[\n    {r1},\n    {r2},\n]"


def patch_adapter_w24(root: Path) -> None:
    """Bump V2-PIN-3 adapter PROFILE_BINDING and RELEASE_BINDING (D1 format isolation)."""
    p = root / "programs/r1-cost-probe/src/r1_pool_adapter_w24.rs"
    s = p.read_text()

    unsalted_profile = hashlib.sha256(
        b"aspis:v2-pin3:faerie-gold:f5w24:unsalted:profile-binding:v3"
    ).digest()
    unsalted_release = hashlib.sha256(
        b"aspis:v2-pin3:faerie-gold:f5w24:unsalted:release-binding:v3"
    ).digest()
    salted_profile = hashlib.sha256(
        b"aspis:v2-pin3:faerie-gold:f5w24:profile-binding:v3"
    ).digest()
    salted_release = hashlib.sha256(
        b"aspis:v2-pin3:faerie-gold:f5w24:release-binding:v3"
    ).digest()

    assert salted_profile.hex() == "f4913821941e84949fc4f76d01ea5c15d5855db46e77b0682a1543898c51d869"
    assert salted_release.hex() == "3a865fe1a4c465e875aad1016b5ad2c78ce5d8d59ab2fefee7c950ea13a1014f"

    old_block = """// Deployment bindings matching release `r1_pool_adapter.rs:68-105`.
#[cfg(not(feature = "private-leaf-salts"))]
const PROFILE_BINDING: [u8; 32] = [
    0x08, 0xa0, 0x5d, 0x51, 0x66, 0x4f, 0x91, 0xf7, 0x5d, 0x85, 0x51, 0xb8, 0xfc, 0x6f, 0xf6, 0x36,
    0xb8, 0x6b, 0x17, 0xb9, 0x32, 0x26, 0xaa, 0x9d, 0x4b, 0xf8, 0x75, 0x11, 0x4a, 0xd2, 0xbf, 0xe4,
];
#[cfg(not(feature = "private-leaf-salts"))]
const RELEASE_BINDING: [u8; 32] = [
    0x5c, 0x6c, 0x5c, 0xd1, 0xf8, 0x44, 0x8b, 0x6e, 0xb5, 0x30, 0xa8, 0xdd, 0xf0, 0x07, 0x38, 0x01,
    0x86, 0xb7, 0x51, 0xdb, 0x5f, 0x0f, 0x9a, 0xdf, 0xf9, 0x3d, 0x12, 0x5b, 0x51, 0xfe, 0xcb, 0x55,
];
#[cfg(feature = "private-leaf-salts")]
const PROFILE_BINDING: [u8; 32] = [
    0x7e, 0xb0, 0xf1, 0x0d, 0x80, 0xaf, 0xab, 0x5b, 0xac, 0x95, 0x68, 0x00, 0xb9, 0x38, 0x83, 0x10,
    0xd1, 0x38, 0xce, 0x5e, 0xc0, 0x2c, 0x0d, 0xf8, 0xe2, 0x08, 0xee, 0xb7, 0x5e, 0xc5, 0x86, 0x6e,
];
#[cfg(feature = "private-leaf-salts")]
const RELEASE_BINDING: [u8; 32] = [
    0xab, 0xec, 0x85, 0x1c, 0xce, 0x3f, 0xc5, 0xe1, 0x57, 0x4e, 0xda, 0xf2, 0xe7, 0x24, 0x82, 0x13,
    0xcc, 0x45, 0x3d, 0x30, 0x59, 0x20, 0x17, 0x23, 0x4e, 0x7d, 0x5c, 0xcb, 0x4e, 0x87, 0xf2, 0x19,
];"""

    new_block = (
        "// V2-PIN-3 Faerie Gold deployment bindings (isolated from V2-PIN-1 / V2-PIN-2).\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const PROFILE_BINDING: [u8; 32] = {format_u8_32(unsalted_profile)};\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const RELEASE_BINDING: [u8; 32] = {format_u8_32(unsalted_release)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const PROFILE_BINDING: [u8; 32] = {format_u8_32(salted_profile)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const RELEASE_BINDING: [u8; 32] = {format_u8_32(salted_release)};"
    )

    s = rep_once(s, old_block, new_block, "r1_pool_adapter_w24 PROFILE/RELEASE bindings")
    p.write_text(s)


def patch_pool_error(root: Path) -> None:
    """Add distinct `StaleDepositLeafIndex = 0x4153_203A` error code matching V1 `c47705babd4`."""
    p = root / "programs/aspis-pool/src/error.rs"
    s = p.read_text()
    s = rep_once(
        s,
        """    InvalidDeliveryCarrier = 0x4153_2038,
    DeliveryDigestMismatch = 0x4153_2039,
}""",
        """    InvalidDeliveryCarrier = 0x4153_2038,
    DeliveryDigestMismatch = 0x4153_2039,
    StaleDepositLeafIndex = 0x4153_203A,
}""",
        "pool error.rs StaleDepositLeafIndex",
    )
    p.write_text(s)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path, help="Reconstructed V2-PIN-2 source root")
    parser.add_argument(
        "--mode",
        choices=("verifier-pool", "prover"),
        default="verifier-pool",
        help="Target tree mode (default: verifier-pool)",
    )
    args = parser.parse_args()
    root = args.root.resolve()

    offset = compute_recipient_salt_offset_24()
    sched = build_copy_schedule_24_pin3()

    patch_poseidon24(root, offset)
    patch_pair_forest_accounts(root)
    patch_types(root)
    patch_trace(root, args.mode)
    (root / "crates/aspis-statement/src/pool_v1/f5w24_copy.rs").write_text(
        render_f5w24_copy_rs_pin3(sched, args.mode)
    )
    patch_terminal(root)
    patch_format(root)
    patch_weights(root, sched["active_masks"])
    patch_rank(root, args.mode)
    if args.mode == "verifier-pool":
        patch_adapter_w24(root)
        patch_pool_error(root)
        patch_pool_w24(root)

    print(
        f"Applied faerie_v2_pin3.py ({args.mode}) cleanly: "
        f"{len(sched['links'])} links, 16 patterns, {sched['active_count']} active rows, "
        f"{len(sched['gl_groups'])} gl coords, {len(sched['gpl_groups'])} gpl coords."
    )


if __name__ == "__main__":
    main()
