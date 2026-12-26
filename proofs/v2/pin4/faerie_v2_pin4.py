#!/usr/bin/env python3
"""Aspis V2-PIN-4 candidate overlay: Option D1 (`B1_packed`) of SALT-OPTIONS.md.

Layers on top of a reconstructed V2-PIN-3 tree (`pin3/prepare_v2_pin3.sh` or
`pin3/prepare_v2_pin3_prover.sh`) without modifying any file in `v2-pin1.sha256`,
`v2-pin2.sha256`, or `pin3/`. Leaves `programs/aspis-pool/`,
`pair_forest_accounts.rs`, and `f5w24_types.rs` completely untouched so the Pool
SBF v3 ELF (`f1eb3289...`) and `AspisV2Pool` extraction stay unchanged.

Changes implemented (Option D1 / `B1_packed`):
  - `poseidon24.rs`: remove `RECIPIENT_SALT_OFFSET_24`; add
    `DOMAIN_CHANGE_SALT = M31(0x4153_0007)` and
    `DOMAIN_RECIPIENT_SALT = M31(0x4153_0008)`; compute parallel two-block
    domain-separated squeezes `T = permute24(S + [DOM, 0^23])` with packed lane
    extraction `s = T[10..14] || T[0..6]`.
  - `f5w24_trace.rs`: repurpose unused Block 29 (`Always`, change salt) and
    Block 32 (`PrivateTransfer`, recipient salt; dummy zero on `Withdrawal`).
  - `f5w24_copy.rs`: 141 links, 14 patterns (patterns 13/14 `w14_4`/`w18_6`
    removed; sentinel `[9]` moves to pattern 13), 215 active rows (+4: rows
    464, 475, 512, 523), zero constant-offset arithmetic, `N_GL = 32`,
    `N_GPL = 51`.
  - `f5w24_terminal.rs`: unfix Block 29 (Always) and Block 32 (PrivateTransfer)
    on initial row `low[0]`; enforce absorb row `low[12]` lane 0 to
    `DOMAIN_CHANGE_SALT` / `DOMAIN_RECIPIENT_SALT` and lanes `1..24` to zero.
  - `f5w24_format.rs`: `MAGIC = b"ASPIS5F4"`,
    `DOMAIN_TAG = b"v2-f5h-a2t-gaff-b21-q21-fg4"` (27 bytes, fits 96-byte hdr).
  - `f5w24_weights.rs`: regenerate `S2_INACTIVE_GROUPS` and `S2_INACTIVE_MASKS`
    (`14 -> 13` unique masks) for the 215-active-row schedule.
  - `f5w24_rank.rs`: update active-row assertion `211 -> 215` (and prover doc
    group sizes `1,626 and 422 -> 1,618 and 430`).
  - `r1_pool_adapter_w24.rs` (`--mode verifier-pool` only): bump
    `PROFILE_BINDING` and `RELEASE_BINDING` to deterministic V2-PIN-4 SHA-256
    constants so V2-PIN-3 registry entries fail closed.
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path

TAU = [3, 4, 2, 0, 1]


def s2_row(j: int) -> int:
    out = 0
    for d in range(5):
        out |= ((j >> (2 * d)) & 3) << (2 * TAU[d])
    return out


def rep_once(s: str, old: str, new: str, label: str) -> str:
    cnt = s.count(old)
    assert cnt == 1, f"{label}: expected 1 occurrence, got {cnt}: {old[:140]!r}"
    return s.replace(old, new, 1)


def build_copy_schedule_24_pin4():
    """Build the 141-link, 14-pattern, 215-active-row Option D1 (`B1_packed`) copy schedule."""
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

    # 7. Option D1 (`B1_packed`) parallel domain-separated salt squeezes (6) & sentinels (2)
    # Patterns 0..12 match V2-PIN-2; Pattern 13 = [9] (sentinel limb cm[9]).
    add(0, 0, 26 * 16 + 11, 0, 29 * 16, 0)         # 133: ChangeSaltCarry (427 -> 464)
    add(1, 0, 26 * 16 + 11, 0, 32 * 16, 0)         # 134: RecipientSaltCarry (427 -> 512)
    add(0, 0, 29 * 16 + 11, 5, 30 * 16 + 12, 5)    # 135: ChangeSaltHead (475[10..14] -> 492[10..14])
    add(0, 0, 29 * 16 + 11, 6, 31 * 16 + 12, 6)    # 136: ChangeSaltTail (475[0..6] -> 508[0..6])
    add(1, 0, 32 * 16 + 11, 5, 27 * 16 + 12, 5)    # 137: RecipientSaltHead (523[10..14] -> 444[10..14])
    add(1, 0, 32 * 16 + 11, 6, 28 * 16 + 12, 6)    # 138: RecipientSaltTail (523[0..6] -> 460[0..6])
    add(0, 0, 2 * 16 + 11, 13, 1019, 7)            # 139: InputCmSentinel (43[9] -> 1019[0])
    add(0, 0, 33 * 16 + 12, 13, 1019, 9)           # 140: FirstOutputCmSentinel (540[9] -> 1019[2])

    assert len(raw) == 141, len(raw)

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

    active_masks = [0] * 64
    active_count = 0
    for r in range(1024):
        if prod_cnt[r] > 0 or cons_cnt[r] > 0:
            active_masks[r >> 4] |= 1 << (r & 15)
            active_count += 1
    assert active_count == 215, active_count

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

    assert len(gl_groups) == 32, len(gl_groups)
    assert len(gpl_groups) == 51, len(gpl_groups)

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


def patch_poseidon24(root: Path) -> None:
    p = root / "crates/aspis-statement/src/poseidon24.rs"
    s = p.read_text()

    s = rep_once(
        s,
        """pub const DOMAIN_DEPOSIT_SALT: M31 = M31(0x4153_0006);

/// Fixed nonzero 10-limb offset digest for Faerie Gold recipient salts (`FAERIE-V2.md` §2.2):
/// SHA-256("Aspis/FaerieGold/recipient-offset/v2/0") || SHA-256(".../v2/1")[0..8],
/// decoded as little-endian u32 words reduced modulo M31.
pub const RECIPIENT_SALT_OFFSET_24: Digest24 = [
    M31(0x7bdadee9),
    M31(0x3be856f4),
    M31(0x2bc8f149),
    M31(0x5ee51f40),
    M31(0x0472058a),
    M31(0x35aff69e),
    M31(0x630ea046),
    M31(0x30f37b3c),
    M31(0x09bdd504),
    M31(0x520438da),
];""",
        """pub const DOMAIN_DEPOSIT_SALT: M31 = M31(0x4153_0006);
pub const DOMAIN_CHANGE_SALT: M31 = M31(0x4153_0007);
pub const DOMAIN_RECIPIENT_SALT: M31 = M31(0x4153_0008);""",
        "poseidon24 domain constants (remove RECIPIENT_SALT_OFFSET_24)",
    )

    s = rep_once(
        s,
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
}""",
        """/// Full 24-lane final state of the width-24 nullifier sponge (`FAERIE-V2.md` §2.1).
/// Rate lanes `0..10` form the public nullifier; parallel domain-separated squeezes
/// from the full state derive mutually independent output salts (Option D1 / `B1_packed`).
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

/// Evaluate one domain-separated output-salt squeeze `T = permute24(S + [domain, 0^23])`.
pub fn derive_salt_state_from_nullifier_state_24(
    nf_state: &[M31; 24],
    domain: M31,
) -> [M31; 24] {
    let mut st = *nf_state;
    st[0] = st[0].add(domain);
    permute24(&mut st);
    st
}

/// Packed Option D1 (`B1_packed`) 10-limb salt slice `T[10..14] || T[0..6]` matching
/// note-commitment absorption patterns `5` (`10..14`) and `6` (`0..6`).
#[inline]
pub fn extract_packed_salt_24(st: &[M31; 24]) -> Digest24 {
    [
        st[10], st[11], st[12], st[13], st[0], st[1], st[2], st[3], st[4], st[5],
    ]
}

/// Derive Option D1 `(change_salt, recipient_salt)` from the final 24-lane nullifier state
/// via parallel domain-separated Poseidon2-24 squeezes (`DOMAIN_CHANGE_SALT`,
/// `DOMAIN_RECIPIENT_SALT`) with `T[10..14] || T[0..6]` lane extraction.
pub fn output_salts_from_state_24(st: &[M31; 24]) -> (Digest24, Digest24) {
    let chg_st = derive_salt_state_from_nullifier_state_24(st, DOMAIN_CHANGE_SALT);
    let rec_st = derive_salt_state_from_nullifier_state_24(st, DOMAIN_RECIPIENT_SALT);
    (extract_packed_salt_24(&chg_st), extract_packed_salt_24(&rec_st))
}""",
        "poseidon24 Option D1 salt squeeze",
    )

    assert "RECIPIENT_SALT_OFFSET_24" not in s
    p.write_text(s)


def patch_trace(root: Path) -> None:
    p = root / "crates/aspis-statement/src/pool_v1/f5w24_trace.rs"
    s = p.read_text()

    s = rep_once(
        s,
        """use crate::poseidon24::{
    derive_nullifier_24, derive_owner_key_24, merkle_node_compress_24, note_commitment_24,
    output_salts_from_state_24, permute24_with_quad_trace, Digest24, PAIR_EMPTY_ROOTS_24,
    POSEIDON24_RATE, POSEIDON24_WIDTH,
};""",
        """use crate::poseidon24::{
    derive_nullifier_24, derive_owner_key_24, extract_packed_salt_24, merkle_node_compress_24,
    note_commitment_24, permute24_with_quad_trace, Digest24, DOMAIN_CHANGE_SALT,
    DOMAIN_RECIPIENT_SALT, PAIR_EMPTY_ROOTS_24, POSEIDON24_RATE, POSEIDON24_WIDTH,
};""",
        "f5w24_trace imports",
    )

    s = rep_once(
        s,
        """    let (change_salt, recipient_salt) = output_salts_from_state_24(&nf_state);
    let rec_in = note_input_24(&recipient.owner_key, &recipient_salt, recipient.value, public.asset_id);
    let rec_cm = write_sponge_24(&mut trace, 27, DOMAIN_NOTE, &rec_in);
    let _ = write_permutation_24(&mut trace, 29, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    let chg_in = note_input_24(&change.owner_key, &change_salt, change.value, public.asset_id);
    let chg_cm = write_sponge_24(&mut trace, 30, DOMAIN_NOTE, &chg_in);
    let _ = write_permutation_24(&mut trace, 32, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);""",
        """    let mut chg_salt_absorb = [M31::ZERO; POSEIDON24_RATE];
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
    let chg_cm = write_sponge_24(&mut trace, 30, DOMAIN_NOTE, &chg_in);""",
        "f5w24_trace build_transfer_trace_24 blocks 29 and 32",
    )

    s = rep_once(
        s,
        """    let (change_salt, _recipient_salt) = output_salts_from_state_24(&nf_state);
    for blk in 27..=29 {
        let _ = write_permutation_24(&mut trace, blk, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    }
    let chg_in = note_input_24(&change.owner_key, &change_salt, change.value, public.asset_id);
    let chg_cm = write_sponge_24(&mut trace, 30, DOMAIN_NOTE, &chg_in);
    let _ = write_permutation_24(&mut trace, 32, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);""",
        """    let _ = write_permutation_24(&mut trace, 27, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    let _ = write_permutation_24(&mut trace, 28, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);
    let mut chg_salt_absorb = [M31::ZERO; POSEIDON24_RATE];
    chg_salt_absorb[0] = DOMAIN_CHANGE_SALT;
    let chg_salt_st = write_permutation_24(&mut trace, 29, nf_state, chg_salt_absorb);
    let change_salt = extract_packed_salt_24(&chg_salt_st);
    let chg_in = note_input_24(&change.owner_key, &change_salt, change.value, public.asset_id);
    let chg_cm = write_sponge_24(&mut trace, 30, DOMAIN_NOTE, &chg_in);
    let _ = write_permutation_24(&mut trace, 32, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);""",
        "f5w24_trace build_withdrawal_trace_24 block 29",
    )

    p.write_text(s)


def render_f5w24_copy_rs_pin4(sched: dict) -> str:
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
                13 => powers[0].mul_m31(trace_state[9][prow]),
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
                13 => powers[0].mul_m31(trace_state[9][crow]),
                _ => QM31::ZERO,
            };
            let p_ep = tag.add(p_pat_val);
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
//! Width-24 141-link LogUp copy terminal & host helper builder in native F (`V2-PIN-4` Option D1).
//!
//! Uses parallel two-block domain-separated Poseidon2-24 squeezes (Blocks 29 and 32)
//! with packed `T[10..14] || T[0..6]` salt extraction reusing existing Patterns 5 and 6
//! (`COPY_PATTERNS_24_COUNT = 14`, zero constant-offset arithmetic) plus the two row-1019
//! empty-slot sentinel links (`InputCmSentinel`, `FirstOutputCmSentinel`).
//! Preserves `opt8` lazy u64 accumulation, factored 14-pattern CSE, and Aeneas translatability.

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use super::f5_field::*;
use crate::poseidon24::POSEIDON24_WIDTH;

pub const COPY_LINKS_24_COUNT: usize = {n_links};
pub const COPY_PATTERNS_24_COUNT: usize = 14;
pub const COPY_ACTIVE_ROWS_24_COUNT: usize = {sched["active_count"]};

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

/// Compute all 14 windowed patterns reusing the shared `powers[0..10]` table.
#[inline(never)]
fn pattern_values_windowed_24(
    z: &[QM31; POSEIDON24_WIDTH],
    lambda: QM31,
) -> [QM31; COPY_PATTERNS_24_COUNT] {{
    let p_lam = Prepared::new(lambda);
    let mut powers = [QM31::ZERO; 10];
    powers[0] = lambda;
    let mut i = 1;
    while i < 10 {{
        powers[i] = p_lam.mul(powers[i - 1]);
        i += 1;
    }}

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

    // w10 = w10_4 + sum_{{k=4..10}} lam^(k+1) z[10+k]
    let mut d = DenseDot::new();
    d.push(powers[4], z[14]);
    d.push(powers[5], z[15]);
    d.push(powers[6], z[16]);
    d.push(powers[7], z[17]);
    d.push(powers[8], z[18]);
    d.push(powers[9], z[19]);
    let w10 = w10_4.add(d.finish());

    // tail4 = sum_{{k=0..4}} lam^(k+1) z[20+k]
    let mut d = DenseDot::new();
    d.push(powers[0], z[20]);
    d.push(powers[1], z[21]);
    d.push(powers[2], z[22]);
    d.push(powers[3], z[23]);
    let tail4 = d.finish();

    let lam20 = powers[9].square();
    let mut d = DenseDot::new();
    d.push(powers[9], w10);
    d.push(lam20, tail4);
    let full24 = w0.add(d.finish());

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
        lz9,    // 13: [9]
    ]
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
    let patterns = pattern_values_windowed_24(openings, lambda);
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

    let pat1 = pattern_values_windowed_24(openings, lambda1);
    let pat2 = pattern_values_windowed_24(openings, lambda2);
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
    let patterns = pattern_values_windowed_24(openings, lambda);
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
        p_val[pslot] = p_val[pslot].add(
            ps.mul(lift_m31(M31(link.tag)).add(patterns[usize::from(link.p_pat)])),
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
        "use crate::poseidon24::{Digest24, PAIR_EMPTY_ROOTS_24, POSEIDON24_RATE};",
        "use crate::poseidon24::{\n    Digest24, DOMAIN_CHANGE_SALT, DOMAIN_RECIPIENT_SALT, PAIR_EMPTY_ROOTS_24, POSEIDON24_RATE,\n};",
        "f5w24_terminal imports",
    )

    s = rep_once(
        s,
        """    let (transfer_first, fixed, chunk_eight_transfer, chunk_fourteen_transfer) = match variant {
        Variant24::PrivateTransfer => (
            sel.high[27],
            sel.high[3].add(sel.high[29]).add(sel.high[32]),
            sel.high[28],
            sel.high[27],
        ),
        Variant24::Withdrawal => (
            QM31::ZERO,
            sel.high[3]
                .add(sel.high[27])
                .add(sel.high[28])
                .add(sel.high[29])
                .add(sel.high[32]),
            QM31::ZERO,
            QM31::ZERO,
        ),
    };""",
        """    // Option D1 (`B1_packed`): Block 29 (Always) computes T_chg from S + [DOMAIN_CHANGE_SALT, 0^23]
    // and Block 32 (PrivateTransfer) computes T_rec from S + [DOMAIN_RECIPIENT_SALT, 0^23].
    let (transfer_first, fixed, rec_salt_blk, chunk_eight_transfer, chunk_fourteen_transfer) = match variant {
        Variant24::PrivateTransfer => (
            sel.high[27],
            sel.high[3],
            sel.high[32],
            sel.high[28],
            sel.high[27],
        ),
        Variant24::Withdrawal => (
            QM31::ZERO,
            sel.high[3]
                .add(sel.high[27])
                .add(sel.high[28])
                .add(sel.high[32]),
            QM31::ZERO,
            QM31::ZERO,
            QM31::ZERO,
        ),
    };""",
        "f5w24_terminal fixed/rec_salt_blk",
    )

    s = rep_once(
        s,
        """    let b0 = fixed;
    let b6 = b0.add(chunk_six);
    let b8 = b6.add(chunk_eight);
    let b10 = b8.add(chunk_ten);
    let b14 = b10.add(chunk_fourteen);

    let p_low12 = Prepared::new(sel.low[12]);
    let s0 = p_low12.mul(b0);
    let s1 = p_low12.mul(b6);
    let s2 = p_low12.mul(b8);
    let s3 = p_low12.mul(b10);
    let s4 = Prepared::new(p_low12.mul(b14));

    packed[6] = packed[6].add(s0.mul(qm31_pack_base4(&z[0..4])));""",
        """    let b0 = fixed.add(sel.high[29]).add(rec_salt_blk);
    let b6 = b0.add(chunk_six);
    let b8 = b6.add(chunk_eight);
    let b10 = b8.add(chunk_ten);
    let b14 = b10.add(chunk_fourteen);

    let p_low12 = Prepared::new(sel.low[12]);
    let s0 = p_low12.mul(b0);
    let s1 = p_low12.mul(b6);
    let s2 = p_low12.mul(b8);
    let s3 = p_low12.mul(b10);
    let s4 = Prepared::new(p_low12.mul(b14));

    let salt_dom = sel.high[29]
        .mul_m31(DOMAIN_CHANGE_SALT)
        .add(rec_salt_blk.mul_m31(DOMAIN_RECIPIENT_SALT));
    let low12_salt_dom = p_low12.mul(salt_dom);

    packed[6] = packed[6]
        .add(s0.mul(qm31_pack_base4(&z[0..4])))
        .sub(qm31_pack_base4(&[low12_salt_dom, QM31::ZERO, QM31::ZERO, QM31::ZERO]));""",
        "f5w24_terminal absorb salt domain tags",
    )

    p.write_text(s)


def patch_format(root: Path) -> None:
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_format.rs"
    s = p.read_text()
    s = rep_once(
        s,
        'pub const MAGIC: &[u8; 8] = b"ASPIS5FG";',
        'pub const MAGIC: &[u8; 8] = b"ASPIS5F4";',
        "f5w24_format MAGIC",
    )
    s = rep_once(
        s,
        'pub const DOMAIN_TAG: &[u8] = b"v2-f5h-a2t-gaff-b21-q21-fg";',
        'pub const DOMAIN_TAG: &[u8] = b"v2-f5h-a2t-gaff-b21-q21-fg4";',
        "f5w24_format DOMAIN_TAG",
    )
    p.write_text(s)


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
    assert ng == 13, f"expected S2_INACTIVE_MASKS == 13 for Option D1, got {ng}"

    g_start = s.index("pub const S2_INACTIVE_GROUPS: [u8; 64] = [")
    g_end = s.index("#[inline(always)]\npub fn powers_f")
    new_consts = (
        f"pub const S2_INACTIVE_GROUPS: [u8; 64] = {groups!r};\n"
        f"pub const S2_INACTIVE_MASKS: [u16; {ng}] = {unique_masks!r};\n\n"
    )
    s = s[:g_start] + new_consts + s[g_end:]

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

    a_start = s.index("    let groups = inactive_groups_f(eq);\n")
    a_end = s.index("    let mut i = 0;\n", a_start)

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
            "assert!(na == 211 && ns == 280);",
            "assert!(na == 215 && ns == 280);",
            "f5w24_rank prover na==215",
        )
        s = rep_once(
            s,
            "/// Group sizes in elimination order are 744, 280, 1,626 and 422.",
            "/// Group sizes in elimination order are 744, 280, 1,618 and 430.",
            "f5w24_rank prover group sizes doc",
        )
    else:
        s = rep_once(
            s,
            "assert_eq!((0..1024).filter(|&j| active(j)).count(), 211);",
            "assert_eq!((0..1024).filter(|&j| active(j)).count(), 215);",
            "f5w24_rank verifier-pool active==215",
        )
    p.write_text(s)


def format_u8_32(digest: bytes) -> str:
    r1 = ", ".join(f"0x{b:02x}" for b in digest[:16])
    r2 = ", ".join(f"0x{b:02x}" for b in digest[16:])
    return f"[\n    {r1},\n    {r2},\n]"


def patch_adapter_w24(root: Path) -> None:
    """Bump V2-PIN-4 adapter PROFILE_BINDING and RELEASE_BINDING (isolated from V2-PIN-3)."""
    p = root / "programs/r1-cost-probe/src/r1_pool_adapter_w24.rs"
    s = p.read_text()

    unsalted_profile = hashlib.sha256(
        b"aspis:v2-pin4:faerie-gold-d1:f5w24:unsalted:profile-binding:v4"
    ).digest()
    unsalted_release = hashlib.sha256(
        b"aspis:v2-pin4:faerie-gold-d1:f5w24:unsalted:release-binding:v4"
    ).digest()
    salted_profile = hashlib.sha256(
        b"aspis:v2-pin4:faerie-gold-d1:f5w24:profile-binding:v4"
    ).digest()
    salted_release = hashlib.sha256(
        b"aspis:v2-pin4:faerie-gold-d1:f5w24:release-binding:v4"
    ).digest()

    assert salted_profile.hex() == "a76c58256431fa209afaf1d748f76935b4ad511eb6be68618e31d5b9d802ac54"
    assert salted_release.hex() == "24b80457b2130ec778fa249cd176b78b9fe32cb776c243f3041492a8973191e5"

    pin3_unsalted_profile = hashlib.sha256(
        b"aspis:v2-pin3:faerie-gold:f5w24:unsalted:profile-binding:v3"
    ).digest()
    pin3_unsalted_release = hashlib.sha256(
        b"aspis:v2-pin3:faerie-gold:f5w24:unsalted:release-binding:v3"
    ).digest()
    pin3_salted_profile = hashlib.sha256(
        b"aspis:v2-pin3:faerie-gold:f5w24:profile-binding:v3"
    ).digest()
    pin3_salted_release = hashlib.sha256(
        b"aspis:v2-pin3:faerie-gold:f5w24:release-binding:v3"
    ).digest()

    old_block = (
        "// V2-PIN-3 Faerie Gold deployment bindings (isolated from V2-PIN-1 / V2-PIN-2).\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const PROFILE_BINDING: [u8; 32] = {format_u8_32(pin3_unsalted_profile)};\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const RELEASE_BINDING: [u8; 32] = {format_u8_32(pin3_unsalted_release)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const PROFILE_BINDING: [u8; 32] = {format_u8_32(pin3_salted_profile)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const RELEASE_BINDING: [u8; 32] = {format_u8_32(pin3_salted_release)};"
    )

    new_block = (
        "// V2-PIN-4 Option D1 deployment bindings (isolated from V2-PIN-1 / V2-PIN-2 / V2-PIN-3).\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const PROFILE_BINDING: [u8; 32] = {format_u8_32(unsalted_profile)};\n"
        '#[cfg(not(feature = "private-leaf-salts"))]\n'
        f"const RELEASE_BINDING: [u8; 32] = {format_u8_32(unsalted_release)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const PROFILE_BINDING: [u8; 32] = {format_u8_32(salted_profile)};\n"
        '#[cfg(feature = "private-leaf-salts")]\n'
        f"const RELEASE_BINDING: [u8; 32] = {format_u8_32(salted_release)};"
    )

    s = rep_once(s, old_block, new_block, "r1_pool_adapter_w24 PIN-4 PROFILE/RELEASE bindings")
    p.write_text(s)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path, help="Reconstructed V2-PIN-3 source root")
    parser.add_argument(
        "--mode",
        choices=("verifier-pool", "prover"),
        default="verifier-pool",
        help="Target tree mode (default: verifier-pool)",
    )
    args = parser.parse_args()
    root = args.root.resolve()

    sched = build_copy_schedule_24_pin4()

    patch_poseidon24(root)
    patch_trace(root)
    (root / "crates/aspis-statement/src/pool_v1/f5w24_copy.rs").write_text(
        render_f5w24_copy_rs_pin4(sched)
    )
    patch_terminal(root)
    patch_format(root)
    patch_weights(root, sched["active_masks"])
    patch_rank(root, args.mode)
    if args.mode == "verifier-pool":
        patch_adapter_w24(root)

    print(
        f"Applied faerie_v2_pin4.py ({args.mode}) cleanly: "
        f"{len(sched['links'])} links, 14 patterns, {sched['active_count']} active rows, "
        f"{len(sched['gl_groups'])} gl coords, {len(sched['gpl_groups'])} gpl coords, "
        f"S2_INACTIVE_MASKS=13."
    )


if __name__ == "__main__":
    main()
