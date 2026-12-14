#!/usr/bin/env python3
"""Overlay B1 for native quintic F = M31[X]/(X^5 - X - 6): width-24 Poseidon2
semantic digest (Plonky3 0.6.1, R_F = 8, R_P = 22, d = 10, c = 10, r = 14) in
`aspis-statement`.

Adds:
  - `crates/aspis-statement/src/poseidon24.rs`
  - `crates/aspis-statement/src/pool_v1/f5w24_types.rs`
  - `crates/aspis-statement/src/pool_v1/f5w24_trace.rs`
  - `crates/aspis-statement/src/pool_v1/f5w24_poseidon.rs`
  - `crates/aspis-statement/src/pool_v1/f5w24_copy.rs`
  - `crates/aspis-statement/src/pool_v1/f5w24_terminal.rs`

Leaves all release modules and Phase A (`f5_*`) modules untouched.
"""
from pathlib import Path

P = (1 << 31) - 1

EXTERNAL_INITIAL_24 = [
    [
        0x1feaba61, 0x53224454, 0x6bceb9e2, 0x5019f9b4, 0x48726592, 0x2b22d0a8, 0x6151bbf9,
        0x2f474b21, 0x2eb5f337, 0x3b645d87, 0x0942cef0, 0x65228c52, 0x78ffb30f, 0x4d2837c8,
        0x0e17ac4f, 0x05546686, 0x046c06cc, 0x0b51c3b6, 0x568db763, 0x38b334e4, 0x57f5acf0,
        0x19d32611, 0x77d02f4b, 0x6c82e9b8,
    ],
    [
        0x7148c1b6, 0x08067c75, 0x46d1e8c9, 0x30973b07, 0x20614f3b, 0x5c3ff851, 0x30503329,
        0x4972e7cc, 0x02d1d8bc, 0x09d5bfa6, 0x097104c0, 0x7ba49a34, 0x4a07c2fc, 0x24c1ee69,
        0x28a6ab41, 0x5d9108a0, 0x3a7851c7, 0x1dd495f9, 0x12b49ff4, 0x7bad5760, 0x5fed64c2,
        0x66f5c96c, 0x7eafbd02, 0x39b3593b,
    ],
    [
        0x4a653b49, 0x75091dc1, 0x56e488e0, 0x1704a355, 0x745e4ff3, 0x392ef16e, 0x31e33fdf,
        0x02c28c66, 0x36c3083a, 0x3104d1fa, 0x5b03cda3, 0x6641e1af, 0x37754b56, 0x396f5af9,
        0x1a1a461a, 0x688e26f2, 0x6f829784, 0x1bb91d69, 0x5b788016, 0x704aa5c5, 0x0181869c,
        0x41211e56, 0x0ce803a0, 0x23bff3a0,
    ],
    [
        0x17fb7064, 0x47317220, 0x76914b53, 0x219c1905, 0x16655528, 0x4df35544, 0x60808465,
        0x3350f833, 0x03bccdc7, 0x0a87180a, 0x017a99f5, 0x6e945726, 0x15445504, 0x780533b1,
        0x3b91bf38, 0x3fc77eb1, 0x4b4d960e, 0x3cd93d2e, 0x0ea4e976, 0x1d5306cc, 0x3a7ac284,
        0x0ec22934, 0x4d979713, 0x51a41c65,
    ],
]

EXTERNAL_FINAL_24 = [
    [
        0x1c662299, 0x057c955a, 0x7ab6c0f2, 0x25a6ad0a, 0x75850b58, 0x48fd3793, 0x0b4366b1,
        0x0fdd0d49, 0x7db419f9, 0x49b9cc0f, 0x48949716, 0x29c35890, 0x76445485, 0x1c27d30c,
        0x10aa7a3b, 0x30f34fb6, 0x6fe06435, 0x02135ecd, 0x6caaba96, 0x3eb290d0, 0x22fd8d3b,
        0x768b1525, 0x5be95814, 0x523d7fe9,
    ],
    [
        0x55e94cec, 0x47c42e1f, 0x1aa53b5e, 0x2fd1fe7e, 0x59230e91, 0x7472da66, 0x6443f2df,
        0x2d9de19d, 0x6f7f6a84, 0x77800430, 0x0f014bc8, 0x7bf3d095, 0x26afd318, 0x582561f7,
        0x5ee3198c, 0x6acc0000, 0x2f315e26, 0x27cac040, 0x2595081e, 0x5963b7da, 0x7e073565,
        0x6cf3f5f1, 0x09f8a3a4, 0x0da8ccfe,
    ],
    [
        0x60be2365, 0x7ed742f5, 0x668b8031, 0x4bb03494, 0x59019333, 0x700e2878, 0x1cc45856,
        0x1d1617f7, 0x7b988da6, 0x4eb4936c, 0x78c9f87e, 0x63ce3e94, 0x7178341b, 0x45bc2f86,
        0x05b775bc, 0x704b0244, 0x29eed278, 0x47f43032, 0x2127b2e5, 0x1997903f, 0x24b3ce03,
        0x0c32298c, 0x7d2b6f3a, 0x17fcaa81,
    ],
    [
        0x72f37fef, 0x3028e7a9, 0x5edd4d96, 0x1f96583b, 0x4cd6918a, 0x14880f0e, 0x69170359,
        0x173cbd33, 0x0969e7f4, 0x6e7f23ab, 0x6182ea87, 0x4dcb1f5c, 0x585fa113, 0x729cb3b6,
        0x01b3a27a, 0x1ba173e7, 0x4b33bcea, 0x63d93bbb, 0x6b3fbf99, 0x6f17e9d1, 0x0c3dd8ba,
        0x0bc1f9a8, 0x64d3f370, 0x465a6a18,
    ],
]

INTERNAL_24 = [
    0x22776a11, 0x5fa34268, 0x1415528d, 0x563fbd14, 0x34f45244, 0x120ea1b6, 0x261368a5, 0x27665ec1,
    0x36be2805, 0x345c4784, 0x17efdcc1, 0x393e6530, 0x6da0b4b8, 0x31e5ded3, 0x675b27ac, 0x0ae88c30,
    0x577841cc, 0x5fe06dec, 0x56b0691a, 0x7242de1f, 0x3c377529, 0x339b7523,
]

PLONKY3_KAT_24 = [
    0x2040f051, 0x7261dbfa, 0x4fbd519e, 0x2320ecaf, 0x039ef27c, 0x48d60ad5, 0x73ca17ff,
    0x6023111a, 0x6c5e31e7, 0x373cd90d, 0x75a3ae11, 0x00ecc878, 0x33a7c097, 0x244c2171,
    0x7552a38e, 0x58d20817, 0x00feecb7, 0x47c43c88, 0x30d3001c, 0x24d09ba6, 0x71f241d9,
    0x1c72ab2e, 0x4749f79d, 0x61ff7579,
]

MERKLE_NODE_TWEAK = 0x4153_1005


def py_ext_linear_24(st):
    for g in range(6):
        s = 4 * g
        a, b, c, d = st[s], st[s + 1], st[s + 2], st[s + 3]
        st[s] = (2 * a + 3 * b + c + d) % P
        st[s + 1] = (a + 2 * b + 3 * c + d) % P
        st[s + 2] = (a + b + 2 * c + 3 * d) % P
        st[s + 3] = (3 * a + b + c + 2 * d) % P
    sums = [sum(st[4 * g + col] for g in range(6)) % P for col in range(4)]
    for i in range(24):
        st[i] = (st[i] + sums[i & 3]) % P


def py_int_linear_24(st):
    s = sum(st) % P
    st[0] = (s - 2 * st[0]) % P
    for i in range(1, 24):
        st[i] = (s + (st[i] << (i - 1))) % P


def py_permute_24(st):
    st = list(st)
    py_ext_linear_24(st)
    for r in range(4):
        for l in range(24):
            st[l] = pow((st[l] + EXTERNAL_INITIAL_24[r][l]) % P, 5, P)
        py_ext_linear_24(st)
    for r in range(22):
        st[0] = pow((st[0] + INTERNAL_24[r]) % P, 5, P)
        py_int_linear_24(st)
    for r in range(4):
        for l in range(24):
            st[l] = pow((st[l] + EXTERNAL_FINAL_24[r][l]) % P, 5, P)
        py_ext_linear_24(st)
    return st


def compute_empty_roots_24():
    assert py_permute_24(list(range(24))) == PLONKY3_KAT_24, "Python Poseidon2-24 KAT mismatch"
    roots = [[0] * 10]
    for _ in range(20):
        prev = roots[-1]
        st = prev + prev + [0, 0, 0, MERKLE_NODE_TWEAK]
        out = py_permute_24(st)
        roots.append(out[:10])
    return roots


def build_copy_schedule_24():
    """Build the exact 133-link width-24 copy schedule and selector-tensor tables.

    Patterns (13 total, zero offset tweaks):
      0:  0..24  (24 limbs, full state sponge carry)
      1:  0..10  (10 limbs, digest at 0)
      2:  1..11  (10 limbs, path current at 1)
      3:  2..12  (10 limbs, occupancy second_commitment at 2)
      4: 10..20  (10 limbs, right child at 10)
      5: 10..14  (4 limbs, input salt head)
      6:  0..6   (6 limbs, input salt tail)
      7:  [0]    (1 limb, lane 0)
      8:  [1]    (1 limb, lane 1)
      9:  [2]    (1 limb, lane 2)
     10:  [6]    (1 limb, lane 6: value in note_commitment absorption)
     11: [10]    (1 limb, lane 10: value in value_aux)
     12: [12]    (1 limb, lane 12: input selected_side in occupancy row 1017)
    """
    TAG_BASE = 0x4400_0000
    # weight_kind: 0 = always 1, 1 = transfer, 2 = withdrawal, 3 = append-left(level), 4 = append-right(level)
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
    # Note: in width-24 note_commitment = [owner(10), salt(10), value(1), asset(1)],
    # perm 1 absorbs [salt[4..10] (0..6), value (6), asset (7)] at rows 2*16+12=44, 28*16+12=460, 31*16+12=508.
    add(0, 0, 2 * 16 + 12, 10, 1008, 11)   # input value
    add(1, 0, 28 * 16 + 12, 10, 1010, 11)  # recipient value (transfer only)
    add(0, 0, 31 * 16 + 12, 10, 1012, 11)  # change value
    add(0, 0, 1008, 11, 1014, 7)           # ConservationInput
    add(0, 0, 1010, 11, 1014, 8)           # ConservationRecipient
    add(0, 0, 1012, 11, 1015, 8)           # ConservationChange
    add(0, 0, 1014, 9, 1015, 7)            # ConservationPartial

    # 4. Input occupancy & output occupancy + output pair (6)
    path0_base = 57 * 16 + 1  # row 913
    add(0, 0, 4 * 16, 4, 1017, 3)          # InputSecondCommitment (block 4 row 0 lanes 10..20 -> row 1017 lanes 2..12)
    add(0, 0, path0_base, 7, 1017, 12)     # InputSelectedSide (row 913 lane 0 -> row 1017 lane 12)
    add(1, 0, 31 * 16 + 11, 1, 1018, 3)    # OutputSecondCommitment (change output @ block 31 -> row 1018, transfer only)
    add(1, 0, 28 * 16 + 11, 1, 33 * 16 + 12, 1)  # OutputPairFirst (recipient @ block 28 -> block 33 left, transfer)
    add(2, 0, 31 * 16 + 11, 1, 33 * 16 + 12, 1)  # OutputPairFirstWithdrawal (change @ block 31 -> block 33 left, withdrawal)
    add(0, 0, 1018, 3, 33 * 16, 4)         # OutputPairSecond (row 1018 -> block 33 right)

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
            prev_block = 2  # input note output is block 2 row 11 in width-24!
        elif level <= 21:
            prev_block = 4 + (level - 1)
        else:
            prev_block = 33 + (level - 1)
        add(0, 0, prev_block * 16 + 11, 1, aux, 2)
        add(0, 0, aux + 1, 1, target * 16 + 12, 1)
        add(0, 0, aux + 1, 4, target * 16, 4)

    assert len(raw) == 133, len(raw)

    # Assign producer/consumer slots (0 or 1) per row and assert capacity <= 2.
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

    # Active row masks
    active_masks = [0] * 64
    active_count = 0
    for r in range(1024):
        if prod_cnt[r] > 0 or cons_cnt[r] > 0:
            active_masks[r >> 4] |= 1 << (r & 15)
            active_count += 1

    # Deduplicated inactive row masks
    inactive_unique = []
    inactive_groups = []
    for b in range(64):
        imask = (~active_masks[b]) & 0xFFFF
        if imask not in inactive_unique:
            inactive_unique.append(imask)
        inactive_groups.append(inactive_unique.index(imask))

    # Deduplicated active row masks for fast selectors.active()
    active_unique = sorted({m for m in active_masks if m != 0})
    active_mask_blocks = [
        [b for b in range(64) if active_masks[b] == m] for m in active_unique
    ]

    # Build selector-tensor basis index maps:
    # 4 groups: 0=prod0, 1=prod1, 2=cons0, 3=cons1
    gl_pairs = [[] for _ in range(4)]      # sorted distinct locals per group
    gpl_triples = [[] for _ in range(4)]   # sorted distinct (pat, local) per group
    tag_terms = {}                         # (group, local) -> list of (block, tag)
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

    # Build tag_coord_offsets and flat arrays (tag_blocks, tag_vals) for all gl coords
    # Note: tag terms are independent of weight! WAIT: check whether tag depends on weight!
    # In f5_copy.rs: tag_value for an endpoint is ALWAYS added with weight 1 (NOT link weight!)
    # because inactive links have weight = 0 in the numerator while their denominator stays (chi - tag - val) != 0!
    tag_offsets = [0]
    tag_blocks = []
    tag_vals = []
    for coord in range(len(gl_groups)):
        g = gl_groups[coord]
        loc = gl_locals[coord]
        terms = tag_terms[(g, loc)]
        for blk, tag in terms:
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


def render_poseidon24_rs(empty_roots):
    def fmt_arr(vals):
        return ", ".join(f"0x{v:08x}" for v in vals)

    ext_init = ",\n".join(f"    [{fmt_arr(row)}]" for row in EXTERNAL_INITIAL_24)
    ext_final = ",\n".join(f"    [{fmt_arr(row)}]" for row in EXTERNAL_FINAL_24)
    internal = fmt_arr(INTERNAL_24)
    roots_str = ",\n".join(
        "    [" + ", ".join(f"M31({v})" for v in r) + "]" for r in empty_roots
    )
    return f'''#![allow(dead_code, unused_imports)]
//! Plonky3 0.6.1 width-24 Poseidon2 over M31 (R_F = 8, R_P = 22, d = 10, c = 10, r = 14).
//!
//! Generic collision scale for 10-limb digests is p^5 ~= 2^155.0; sponge
//! indifferentiability with capacity c = 10 also has inner collision scale p^5 ~= 2^155.0.

use aspis_core::field::{{M31, P}};

use crate::poseidon2::MERKLE_NODE_COMPRESSION_V3_TWEAK;
use crate::spend::{{DOMAIN_NOTE, DOMAIN_NULLIFIER, DOMAIN_OWNER_KEY}};

pub const POSEIDON24_WIDTH: usize = 24;
pub const POSEIDON24_RATE: usize = 14;
pub const POSEIDON24_CAPACITY: usize = 10;
pub const POSEIDON24_DIGEST_ELEMS: usize = 10;
pub const POSEIDON24_DIGEST_BYTES: usize = 40;
pub const POSEIDON24_ROUNDS: usize = 30;

pub type Digest24 = [M31; POSEIDON24_DIGEST_ELEMS];

pub const EXTERNAL_INITIAL_24: [[u32; 24]; 4] = [
{ext_init}
];

pub const EXTERNAL_FINAL_24: [[u32; 24]; 4] = [
{ext_final}
];

pub const INTERNAL_24: [u32; 22] = [{internal}];

pub const INTERNAL_SHIFTS_24: [u8; 23] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
];

pub const PAIR_EMPTY_ROOTS_24: [Digest24; 21] = [
{roots_str}
];

#[inline]
pub fn digest24_canonical(d: &Digest24) -> bool {{
    let mut i = 0;
    while i < POSEIDON24_DIGEST_ELEMS {{
        if d[i].0 >= P {{
            return false;
        }}
        i += 1;
    }}
    true
}}

#[inline]
pub fn encode_digest24_canonical(d: &Digest24) -> [u8; POSEIDON24_DIGEST_BYTES] {{
    let mut out = [0u8; POSEIDON24_DIGEST_BYTES];
    let mut i = 0;
    while i < POSEIDON24_DIGEST_ELEMS {{
        let bytes = d[i].0.to_le_bytes();
        out[4 * i] = bytes[0];
        out[4 * i + 1] = bytes[1];
        out[4 * i + 2] = bytes[2];
        out[4 * i + 3] = bytes[3];
        i += 1;
    }}
    out
}}

#[inline]
pub fn decode_digest24_canonical(bytes: &[u8; POSEIDON24_DIGEST_BYTES]) -> Result<Digest24, ()> {{
    let mut out = [M31::ZERO; POSEIDON24_DIGEST_ELEMS];
    let mut i = 0;
    while i < POSEIDON24_DIGEST_ELEMS {{
        let word = u32::from_le_bytes([
            bytes[4 * i],
            bytes[4 * i + 1],
            bytes[4 * i + 2],
            bytes[4 * i + 3],
        ]);
        if word >= P {{
            return Err(());
        }}
        out[i] = M31(word);
        i += 1;
    }}
    Ok(out)
}}

#[inline]
fn sbox5(x: M31) -> M31 {{
    let x2 = x.mul(x);
    let x4 = x2.mul(x2);
    x4.mul(x)
}}

#[inline]
fn external_linear_24(st: &mut [M31; 24]) {{
    let mut g = 0;
    while g < 6 {{
        let s = 4 * g;
        let a = st[s].0 as u64;
        let b = st[s + 1].0 as u64;
        let c = st[s + 2].0 as u64;
        let d = st[s + 3].0 as u64;
        st[s] = M31::reduce_u62(2 * a + 3 * b + c + d);
        st[s + 1] = M31::reduce_u62(a + 2 * b + 3 * c + d);
        st[s + 2] = M31::reduce_u62(a + b + 2 * c + 3 * d);
        st[s + 3] = M31::reduce_u62(3 * a + b + c + 2 * d);
        g += 1;
    }}
    let mut col = 0;
    while col < 4 {{
        let sum = st[col].0 as u64
            + st[4 + col].0 as u64
            + st[8 + col].0 as u64
            + st[12 + col].0 as u64
            + st[16 + col].0 as u64
            + st[20 + col].0 as u64;
        let mut grp = 0;
        while grp < 6 {{
            let idx = 4 * grp + col;
            st[idx] = M31::reduce_u62(st[idx].0 as u64 + sum);
            grp += 1;
        }}
        col += 1;
    }}
}}

#[inline]
fn internal_linear_24(st: &mut [M31; 24]) {{
    let mut sum = 0u64;
    let mut i = 0;
    while i < 24 {{
        sum += st[i].0 as u64;
        i += 1;
    }}
    let s0 = st[0].0 as u64;
    let p_u64 = P as u64;
    st[0] = M31::reduce_u62(sum + 2 * p_u64 - 2 * s0);
    let mut lane = 1;
    while lane < 24 {{
        let sh = u32::from(INTERNAL_SHIFTS_24[lane - 1]);
        st[lane] = M31::reduce_u62(sum + ((st[lane].0 as u64) << sh));
        lane += 1;
    }}
}}

#[inline]
fn full_round_24(st: &mut [M31; 24], rc: &[u32; 24]) {{
    let mut i = 0;
    while i < 24 {{
        st[i] = sbox5(st[i].add(M31(rc[i])));
        i += 1;
    }}
    external_linear_24(st);
}}

#[inline]
fn internal_round_24(st: &mut [M31; 24], rc: u32) {{
    st[0] = sbox5(st[0].add(M31(rc)));
    internal_linear_24(st);
}}

pub fn permute24(st: &mut [M31; 24]) {{
    external_linear_24(st);
    let mut r = 0;
    while r < 4 {{
        full_round_24(st, &EXTERNAL_INITIAL_24[r]);
        r += 1;
    }}
    let mut r = 0;
    while r < 22 {{
        internal_round_24(st, INTERNAL_24[r]);
        r += 1;
    }}
    let mut r = 0;
    while r < 4 {{
        full_round_24(st, &EXTERNAL_FINAL_24[r]);
        r += 1;
    }}
}}

/// Permute `st` and record the 11 post-transition states `rows[1..=11]` plus
/// the 4 quad-partial intermediate lane-0 witnesses `aux[0..4]` (for local rows 2..=5).
pub fn permute24_with_quad_trace(
    st: &mut [M31; 24],
    rows: &mut [[M31; 24]; 12],
    aux: &mut [[M31; 3]; 4],
) {{
    external_linear_24(st);
    // Row 0 -> Row 1: full rounds 0, 1
    full_round_24(st, &EXTERNAL_INITIAL_24[0]);
    full_round_24(st, &EXTERNAL_INITIAL_24[1]);
    rows[1] = *st;
    // Row 1 -> Row 2: full rounds 2, 3
    full_round_24(st, &EXTERNAL_INITIAL_24[2]);
    full_round_24(st, &EXTERNAL_INITIAL_24[3]);
    rows[2] = *st;
    // Rows 2..=5 -> Rows 3..=6: four quad-partial steps (16 partial rounds)
    let mut q = 0;
    while q < 4 {{
        internal_round_24(st, INTERNAL_24[4 * q]);
        aux[q][0] = st[0];
        internal_round_24(st, INTERNAL_24[4 * q + 1]);
        aux[q][1] = st[0];
        internal_round_24(st, INTERNAL_24[4 * q + 2]);
        aux[q][2] = st[0];
        internal_round_24(st, INTERNAL_24[4 * q + 3]);
        rows[3 + q] = *st;
        q += 1;
    }}
    // Rows 6..=8 -> Rows 7..=9: three double-partial steps (6 partial rounds)
    let mut d = 0;
    while d < 3 {{
        internal_round_24(st, INTERNAL_24[16 + 2 * d]);
        internal_round_24(st, INTERNAL_24[16 + 2 * d + 1]);
        rows[7 + d] = *st;
        d += 1;
    }}
    // Row 9 -> Row 10: final full rounds 0, 1
    full_round_24(st, &EXTERNAL_FINAL_24[0]);
    full_round_24(st, &EXTERNAL_FINAL_24[1]);
    rows[10] = *st;
    // Row 10 -> Row 11: final full rounds 2, 3
    full_round_24(st, &EXTERNAL_FINAL_24[2]);
    full_round_24(st, &EXTERNAL_FINAL_24[3]);
    rows[11] = *st;
}}

pub fn hash_fields_24(domain: M31, input: &[M31]) -> Digest24 {{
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
    core::array::from_fn(|i| st[i])
}}

pub fn derive_owner_key_24(nullifier_key: &Digest24) -> Digest24 {{
    hash_fields_24(DOMAIN_OWNER_KEY, nullifier_key)
}}

pub fn derive_nullifier_24(nullifier_key: &Digest24, salt: &Digest24) -> Digest24 {{
    let mut input = [M31::ZERO; 20];
    input[..10].copy_from_slice(nullifier_key);
    input[10..20].copy_from_slice(salt);
    hash_fields_24(DOMAIN_NULLIFIER, &input)
}}

/// Width-24 note commitment: absorbs `[owner_key(10), salt(10), value(1), asset_id(1)]`
/// (22 limbs = 2 rate-14 permutations; capacity c = 10, generic collision scale p^5 ~= 2^155).
pub fn note_commitment_24(
    owner_key: &Digest24,
    value: u32,
    asset_id: M31,
    salt: &Digest24,
) -> Digest24 {{
    let mut input = [M31::ZERO; 22];
    input[..10].copy_from_slice(owner_key);
    input[10..20].copy_from_slice(salt);
    input[20] = M31(value);
    input[21] = asset_id;
    hash_fields_24(DOMAIN_NOTE, &input)
}}

/// Width-24 fixed-arity Merkle node compression:
/// state = `[left(10), right(10), 0, 0, 0, MERKLE_NODE_COMPRESSION_V3_TWEAK]`.
/// Domain-separated from all rate-14 sponges (which leave lane 23 zero on initial absorption).
pub fn merkle_node_compress_24(left: &Digest24, right: &Digest24) -> Digest24 {{
    let mut st = [M31::ZERO; 24];
    st[..10].copy_from_slice(left);
    st[10..20].copy_from_slice(right);
    st[23] = MERKLE_NODE_COMPRESSION_V3_TWEAK;
    permute24(&mut st);
    core::array::from_fn(|i| st[i])
}}

pub fn pair_forest_global_root_24(lane_roots: &[Digest24; 8]) -> Digest24 {{
    let l1: [Digest24; 4] = core::array::from_fn(|i| {{
        merkle_node_compress_24(&lane_roots[2 * i], &lane_roots[2 * i + 1])
    }});
    let l2: [Digest24; 2] = core::array::from_fn(|i| {{
        merkle_node_compress_24(&l1[2 * i], &l1[2 * i + 1])
    }});
    merkle_node_compress_24(&l2[0], &l2[1])
}}
'''


F5W24_TYPES_RS = r'''#![allow(dead_code, unused_imports)]
//! Self-contained width-24 (10-limb, 40-byte digest) statement, tree, account,
//! request, and return-data codecs for the Aspis V2 quintic protocol.

use alloc::vec::Vec;
use aspis_core::field::{M31, P};
use crate::poseidon24::{
    decode_digest24_canonical, digest24_canonical, encode_digest24_canonical,
    merkle_node_compress_24, Digest24, PAIR_EMPTY_ROOTS_24, POSEIDON24_DIGEST_BYTES,
};
use crate::VALUE_LIMIT;

pub const TREE_DEPTH_24: usize = 20;
pub const PAIR_CAPACITY_24: u64 = 1u64 << TREE_DEPTH_24;
pub const LANE_COUNT_24: usize = 8;

/// Incremental Merkle tree state with 10-limb (40-byte) digests:
/// 8 (next_leaf_index) + 40 (root) + 20 * 40 (frontier) = 848 bytes.
pub const TREE_STATE_24_BYTES: usize = 8 + POSEIDON24_DIGEST_BYTES * (1 + TREE_DEPTH_24);

/// Lane account layout: 80-byte header + 848-byte tree = 928 bytes.
pub const LANE_HEADER_24_BYTES: usize = 80;
pub const LANE_ACCOUNT_24_BYTES: usize = LANE_HEADER_24_BYTES + TREE_STATE_24_BYTES;

/// Checkpoint account layout: 80-byte header + 40-byte global_root + 64-byte lane_seqs + 16 pad = 200 bytes.
pub const CHECKPOINT_ACCOUNT_24_BYTES: usize = 200;

/// Payment statement layout (fixed 316 bytes for both transfer and withdrawal):
/// [0..8]   magic ("ASP24PT1" or "ASP24WD1")
/// [8..40]  pool ([u8; 32])
/// [40..72] deployment_domain ([u8; 32])
/// [72..80] anchor_sequence (u64)
/// [80..84] asset_id (M31 u32)
/// [84..124]  anchor_root (Digest24, 40 B)
/// [124..164] nullifier (Digest24, 40 B)
/// Transfer:
///   [164..204] recipient_commitment (Digest24, 40 B)
///   [204..244] change_commitment (Digest24, 40 B)
///   [244..248] fee_amount (u32)
///   [248..280] fee_payout_token_account ([u8; 32])
///   [280..312] delivery_digest ([u8; 32])
///   [312..316] zero pad (4 B)
/// Withdrawal:
///   [164..168] amount (u32)
///   [168..200] destination_token_account ([u8; 32])
///   [200..204] zero pad (4 B)
///   [204..244] change_commitment (Digest24, 40 B)
///   [244..248] fee_amount (u32)
///   [248..280] fee_payout_token_account ([u8; 32])
///   [280..312] delivery_digest ([u8; 32])
///   [312..316] zero pad (4 B)
pub const PAYMENT_STATEMENT_24_BYTES: usize = 316;
pub const MAGIC_TRANSFER_24: &[u8; 8] = b"ASP24PT1";
pub const MAGIC_WITHDRAWAL_24: &[u8; 8] = b"ASP24WD1";
pub const MAGIC_LANE_24: &[u8; 8] = b"ASPF24L1";
pub const MAGIC_CHECKPOINT_24: &[u8; 8] = b"ASPF24C1";
pub const MAGIC_REQUEST_24: &[u8; 8] = b"ASQ24V01";
pub const MAGIC_RESULT_24: &[u8; 8] = b"ASR24V01";

/// Compact CPI request (ASQ24): 8 (magic) + 32 (profile) + 32 (release) + 32 (pool)
/// + 1 (output_lane) + 8 (checkpoint_seq) + 316 (payment) = 429 bytes.
pub const TERMINAL_REQUEST_24_BYTES: usize = 8 + 32 + 32 + 32 + 1 + 8 + PAYMENT_STATEMENT_24_BYTES;

/// Compact CPI return data (ASR24, <= 1,024-byte Solana MAX_RETURN_DATA limit):
/// 8 (magic) + 32 (binding_hash) + 848 (afterstate: next_pair_index + next_root + 20 frontier) = 888 bytes.
pub const TERMINAL_RESULT_24_BYTES: usize = 8 + 32 + TREE_STATE_24_BYTES;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IncrementalMerkleTree24 {
    pub next_leaf_index: u64,
    pub root: Digest24,
    pub frontier: [Digest24; TREE_DEPTH_24],
}

impl IncrementalMerkleTree24 {
    pub fn empty() -> Self {
        Self {
            next_leaf_index: 0,
            root: PAIR_EMPTY_ROOTS_24[TREE_DEPTH_24],
            frontier: core::array::from_fn(|l| PAIR_EMPTY_ROOTS_24[l]),
        }
    }

    pub fn validate(&self) -> Result<(), ()> {
        if self.next_leaf_index > PAIR_CAPACITY_24 || !digest24_canonical(&self.root) {
            return Err(());
        }
        let mut l = 0;
        while l < TREE_DEPTH_24 {
            if !digest24_canonical(&self.frontier[l]) {
                return Err(());
            }
            if ((self.next_leaf_index >> (l as u32)) & 1) == 0
                && self.frontier[l] != PAIR_EMPTY_ROOTS_24[l]
            {
                return Err(());
            }
            l += 1;
        }
        if self.next_leaf_index == 0 && self.root != PAIR_EMPTY_ROOTS_24[TREE_DEPTH_24] {
            return Err(());
        }
        Ok(())
    }

    pub fn append_one(&self, leaf: Digest24) -> Result<(Self, u64), ()> {
        if self.next_leaf_index >= PAIR_CAPACITY_24 || !digest24_canonical(&leaf) {
            return Err(());
        }
        let index = self.next_leaf_index;
        let mut frontier = self.frontier;
        let mut current = leaf;
        let mut carry_set = false;
        let mut level = 0;
        while level < TREE_DEPTH_24 {
            if ((index >> (level as u32)) & 1) == 0 {
                if !carry_set {
                    frontier[level] = current;
                    carry_set = true;
                }
                current = merkle_node_compress_24(&current, &PAIR_EMPTY_ROOTS_24[level]);
            } else {
                if !carry_set {
                    frontier[level] = PAIR_EMPTY_ROOTS_24[level];
                }
                current = merkle_node_compress_24(&self.frontier[level], &current);
            }
            level += 1;
        }
        Ok((
            Self {
                next_leaf_index: index + 1,
                root: current,
                frontier,
            },
            index,
        ))
    }

    pub fn encode(&self) -> [u8; TREE_STATE_24_BYTES] {
        let mut out = [0u8; TREE_STATE_24_BYTES];
        out[0..8].copy_from_slice(&self.next_leaf_index.to_le_bytes());
        out[8..48].copy_from_slice(&encode_digest24_canonical(&self.root));
        let mut l = 0;
        while l < TREE_DEPTH_24 {
            let s = 48 + 40 * l;
            out[s..s + 40].copy_from_slice(&encode_digest24_canonical(&self.frontier[l]));
            l += 1;
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        if bytes.len() != TREE_STATE_24_BYTES {
            return Err(());
        }
        let next_leaf_index = u64::from_le_bytes(bytes[0..8].try_into().map_err(|_| ())?);
        let root = decode_digest24_canonical(bytes[8..48].try_into().map_err(|_| ())?)?;
        let mut frontier = [[M31::ZERO; 10]; TREE_DEPTH_24];
        let mut l = 0;
        while l < TREE_DEPTH_24 {
            let s = 48 + 40 * l;
            frontier[l] = decode_digest24_canonical(bytes[s..s + 40].try_into().map_err(|_| ())?)?;
            l += 1;
        }
        let tree = Self {
            next_leaf_index,
            root,
            frontier,
        };
        tree.validate()?;
        Ok(tree)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestLaneState24 {
    pub master: [u8; 32],
    pub lane_id: u8,
    pub bump: u8,
    pub tree: IncrementalMerkleTree24,
}

impl PairForestLaneState24 {
    pub fn encode(&self) -> [u8; LANE_ACCOUNT_24_BYTES] {
        let mut out = [0u8; LANE_ACCOUNT_24_BYTES];
        out[0..8].copy_from_slice(MAGIC_LANE_24);
        out[8] = 1;
        out[9] = self.lane_id;
        out[10] = self.bump;
        out[40..72].copy_from_slice(&self.master);
        out[LANE_HEADER_24_BYTES..].copy_from_slice(&self.tree.encode());
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        if bytes.len() != LANE_ACCOUNT_24_BYTES || &bytes[0..8] != MAGIC_LANE_24 || bytes[8] != 1 {
            return Err(());
        }
        let lane_id = bytes[9];
        let bump = bytes[10];
        if usize::from(lane_id) >= LANE_COUNT_24 {
            return Err(());
        }
        let master: [u8; 32] = bytes[40..72].try_into().map_err(|_| ())?;
        if master == [0u8; 32] {
            return Err(());
        }
        let tree = IncrementalMerkleTree24::decode(&bytes[LANE_HEADER_24_BYTES..])?;
        Ok(Self {
            master,
            lane_id,
            bump,
            tree,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestCheckpoint24 {
    pub master: [u8; 32],
    pub deployment_domain: [u8; 32],
    pub sequence: u64,
    pub global_root: Digest24,
    pub lane_sequences: [u64; LANE_COUNT_24],
}

impl PairForestCheckpoint24 {
    pub fn encode(&self) -> [u8; CHECKPOINT_ACCOUNT_24_BYTES] {
        let mut out = [0u8; CHECKPOINT_ACCOUNT_24_BYTES];
        out[0..8].copy_from_slice(MAGIC_CHECKPOINT_24);
        out[8..40].copy_from_slice(&self.master);
        out[40..72].copy_from_slice(&self.deployment_domain);
        out[72..80].copy_from_slice(&self.sequence.to_le_bytes());
        out[80..120].copy_from_slice(&encode_digest24_canonical(&self.global_root));
        let mut i = 0;
        while i < LANE_COUNT_24 {
            let s = 120 + 8 * i;
            out[s..s + 8].copy_from_slice(&self.lane_sequences[i].to_le_bytes());
            i += 1;
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        if bytes.len() != CHECKPOINT_ACCOUNT_24_BYTES || &bytes[0..8] != MAGIC_CHECKPOINT_24 {
            return Err(());
        }
        let master: [u8; 32] = bytes[8..40].try_into().map_err(|_| ())?;
        let deployment_domain: [u8; 32] = bytes[40..72].try_into().map_err(|_| ())?;
        let sequence = u64::from_le_bytes(bytes[72..80].try_into().map_err(|_| ())?);
        let global_root = decode_digest24_canonical(bytes[80..120].try_into().map_err(|_| ())?)?;
        let mut lane_sequences = [0u64; LANE_COUNT_24];
        let mut i = 0;
        while i < LANE_COUNT_24 {
            let s = 120 + 8 * i;
            lane_sequences[i] = u64::from_le_bytes(bytes[s..s + 8].try_into().map_err(|_| ())?);
            i += 1;
        }
        Ok(Self {
            master,
            deployment_domain,
            sequence,
            global_root,
            lane_sequences,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrivateTransferPublic24 {
    pub pool: [u8; 32],
    pub deployment_domain: [u8; 32],
    pub anchor_sequence: u64,
    pub anchor_root: Digest24,
    pub nullifier: Digest24,
    pub asset_id: M31,
    pub recipient_commitment: Digest24,
    pub change_commitment: Digest24,
    pub fee_amount: u32,
    pub fee_payout_token_account: [u8; 32],
    pub delivery_digest: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WithdrawalPublic24 {
    pub pool: [u8; 32],
    pub deployment_domain: [u8; 32],
    pub anchor_sequence: u64,
    pub anchor_root: Digest24,
    pub nullifier: Digest24,
    pub asset_id: M31,
    pub amount: u32,
    pub destination_token_account: [u8; 32],
    pub change_commitment: Digest24,
    pub fee_amount: u32,
    pub fee_payout_token_account: [u8; 32],
    pub delivery_digest: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PaymentPublic24 {
    PrivateTransfer(PrivateTransferPublic24),
    Withdrawal(WithdrawalPublic24),
}

impl PaymentPublic24 {
    pub fn validate(&self) -> Result<(), ()> {
        match *self {
            Self::PrivateTransfer(p) => {
                if p.pool == [0u8; 32]
                    || p.deployment_domain == [0u8; 32]
                    || p.asset_id.0 >= P
                    || !digest24_canonical(&p.anchor_root)
                    || !digest24_canonical(&p.nullifier)
                    || !digest24_canonical(&p.recipient_commitment)
                    || !digest24_canonical(&p.change_commitment)
                    || p.fee_amount >= VALUE_LIMIT
                    || (p.fee_amount == 0) != (p.fee_payout_token_account == [0u8; 32])
                {
                    return Err(());
                }
                Ok(())
            }
            Self::Withdrawal(p) => {
                if p.pool == [0u8; 32]
                    || p.deployment_domain == [0u8; 32]
                    || p.asset_id.0 >= P
                    || p.amount == 0
                    || p.amount >= VALUE_LIMIT
                    || p.destination_token_account == [0u8; 32]
                    || !digest24_canonical(&p.anchor_root)
                    || !digest24_canonical(&p.nullifier)
                    || !digest24_canonical(&p.change_commitment)
                    || p.fee_amount >= VALUE_LIMIT
                    || (p.fee_amount == 0) != (p.fee_payout_token_account == [0u8; 32])
                {
                    return Err(());
                }
                Ok(())
            }
        }
    }

    pub fn encode(&self) -> Result<[u8; PAYMENT_STATEMENT_24_BYTES], ()> {
        self.validate()?;
        let mut out = [0u8; PAYMENT_STATEMENT_24_BYTES];
        match *self {
            Self::PrivateTransfer(p) => {
                out[0..8].copy_from_slice(MAGIC_TRANSFER_24);
                out[8..40].copy_from_slice(&p.pool);
                out[40..72].copy_from_slice(&p.deployment_domain);
                out[72..80].copy_from_slice(&p.anchor_sequence.to_le_bytes());
                out[80..84].copy_from_slice(&p.asset_id.0.to_le_bytes());
                out[84..124].copy_from_slice(&encode_digest24_canonical(&p.anchor_root));
                out[124..164].copy_from_slice(&encode_digest24_canonical(&p.nullifier));
                out[164..204].copy_from_slice(&encode_digest24_canonical(&p.recipient_commitment));
                out[204..244].copy_from_slice(&encode_digest24_canonical(&p.change_commitment));
                out[244..248].copy_from_slice(&p.fee_amount.to_le_bytes());
                out[248..280].copy_from_slice(&p.fee_payout_token_account);
                out[280..312].copy_from_slice(&p.delivery_digest);
            }
            Self::Withdrawal(p) => {
                out[0..8].copy_from_slice(MAGIC_WITHDRAWAL_24);
                out[8..40].copy_from_slice(&p.pool);
                out[40..72].copy_from_slice(&p.deployment_domain);
                out[72..80].copy_from_slice(&p.anchor_sequence.to_le_bytes());
                out[80..84].copy_from_slice(&p.asset_id.0.to_le_bytes());
                out[84..124].copy_from_slice(&encode_digest24_canonical(&p.anchor_root));
                out[124..164].copy_from_slice(&encode_digest24_canonical(&p.nullifier));
                out[164..168].copy_from_slice(&p.amount.to_le_bytes());
                out[168..200].copy_from_slice(&p.destination_token_account);
                out[204..244].copy_from_slice(&encode_digest24_canonical(&p.change_commitment));
                out[244..248].copy_from_slice(&p.fee_amount.to_le_bytes());
                out[248..280].copy_from_slice(&p.fee_payout_token_account);
                out[280..312].copy_from_slice(&p.delivery_digest);
            }
        }
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        if bytes.len() != PAYMENT_STATEMENT_24_BYTES || bytes[312..316] != [0u8; 4] {
            return Err(());
        }
        let pool: [u8; 32] = bytes[8..40].try_into().map_err(|_| ())?;
        let deployment_domain: [u8; 32] = bytes[40..72].try_into().map_err(|_| ())?;
        let anchor_sequence = u64::from_le_bytes(bytes[72..80].try_into().map_err(|_| ())?);
        let asset_raw = u32::from_le_bytes(bytes[80..84].try_into().map_err(|_| ())?);
        if asset_raw >= P {
            return Err(());
        }
        let asset_id = M31(asset_raw);
        let anchor_root = decode_digest24_canonical(bytes[84..124].try_into().map_err(|_| ())?)?;
        let nullifier = decode_digest24_canonical(bytes[124..164].try_into().map_err(|_| ())?)?;
        let change_commitment = decode_digest24_canonical(bytes[204..244].try_into().map_err(|_| ())?)?;
        let fee_amount = u32::from_le_bytes(bytes[244..248].try_into().map_err(|_| ())?);
        let fee_payout_token_account: [u8; 32] = bytes[248..280].try_into().map_err(|_| ())?;
        let delivery_digest: [u8; 32] = bytes[280..312].try_into().map_err(|_| ())?;
        let val = if &bytes[0..8] == MAGIC_TRANSFER_24 {
            let recipient_commitment =
                decode_digest24_canonical(bytes[164..204].try_into().map_err(|_| ())?)?;
            Self::PrivateTransfer(PrivateTransferPublic24 {
                pool,
                deployment_domain,
                anchor_sequence,
                anchor_root,
                nullifier,
                asset_id,
                recipient_commitment,
                change_commitment,
                fee_amount,
                fee_payout_token_account,
                delivery_digest,
            })
        } else if &bytes[0..8] == MAGIC_WITHDRAWAL_24 {
            if bytes[200..204] != [0u8; 4] {
                return Err(());
            }
            let amount = u32::from_le_bytes(bytes[164..168].try_into().map_err(|_| ())?);
            let destination_token_account: [u8; 32] = bytes[168..200].try_into().map_err(|_| ())?;
            Self::Withdrawal(WithdrawalPublic24 {
                pool,
                deployment_domain,
                anchor_sequence,
                anchor_root,
                nullifier,
                asset_id,
                amount,
                destination_token_account,
                change_commitment,
                fee_amount,
                fee_payout_token_account,
                delivery_digest,
            })
        } else {
            return Err(());
        };
        val.validate()?;
        Ok(val)
    }

    pub fn pool(&self) -> [u8; 32] {
        match *self { Self::PrivateTransfer(p) => p.pool, Self::Withdrawal(p) => p.pool }
    }
    pub fn deployment_domain(&self) -> [u8; 32] {
        match *self { Self::PrivateTransfer(p) => p.deployment_domain, Self::Withdrawal(p) => p.deployment_domain }
    }
    pub fn anchor_sequence(&self) -> u64 {
        match *self { Self::PrivateTransfer(p) => p.anchor_sequence, Self::Withdrawal(p) => p.anchor_sequence }
    }
    pub fn anchor_root(&self) -> Digest24 {
        match *self { Self::PrivateTransfer(p) => p.anchor_root, Self::Withdrawal(p) => p.anchor_root }
    }
    pub fn nullifier(&self) -> Digest24 {
        match *self { Self::PrivateTransfer(p) => p.nullifier, Self::Withdrawal(p) => p.nullifier }
    }
    pub fn asset_id(&self) -> M31 {
        match *self { Self::PrivateTransfer(p) => p.asset_id, Self::Withdrawal(p) => p.asset_id }
    }
    pub fn fee_amount(&self) -> u32 {
        match *self { Self::PrivateTransfer(p) => p.fee_amount, Self::Withdrawal(p) => p.fee_amount }
    }
    pub fn fee_payout_token_account(&self) -> [u8; 32] {
        match *self { Self::PrivateTransfer(p) => p.fee_payout_token_account, Self::Withdrawal(p) => p.fee_payout_token_account }
    }
    pub fn delivery_digest(&self) -> [u8; 32] {
        match *self { Self::PrivateTransfer(p) => p.delivery_digest, Self::Withdrawal(p) => p.delivery_digest }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairLiveSnapshot24 {
    pub pool: [u8; 32],
    pub deployment_domain: [u8; 32],
    pub sequence: u64,
    pub next_pair_index: u64,
    pub current_root: Digest24,
    pub frontier: [Digest24; TREE_DEPTH_24],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairVerifiedAfterstate24 {
    pub next_pair_index: u64,
    pub next_root: Digest24,
    pub next_frontier: [Digest24; TREE_DEPTH_24],
}

impl PairVerifiedAfterstate24 {
    pub fn encode(&self) -> [u8; TREE_STATE_24_BYTES] {
        IncrementalMerkleTree24 {
            next_leaf_index: self.next_pair_index,
            root: self.next_root,
            frontier: self.next_frontier,
        }
        .encode()
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        let tree = IncrementalMerkleTree24::decode(bytes)?;
        Ok(Self {
            next_pair_index: tree.next_leaf_index,
            next_root: tree.root,
            next_frontier: tree.frontier,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairLatePublicStatement24 {
    pub live_snapshot: PairLiveSnapshot24,
    pub candidate_afterstate: PairVerifiedAfterstate24,
    pub output_lane: u8,
    pub checkpoint_sequence: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestTerminalStatement24 {
    pub payment: PaymentPublic24,
    pub transition: PairLatePublicStatement24,
}

impl PairForestTerminalStatement24 {
    pub fn encode_public_bytes(&self) -> Result<Vec<u8>, ()> {
        let pay = self.payment.encode()?;
        let live_tree = IncrementalMerkleTree24 {
            next_leaf_index: self.transition.live_snapshot.next_pair_index,
            root: self.transition.live_snapshot.current_root,
            frontier: self.transition.live_snapshot.frontier,
        }
        .encode();
        let after = self.transition.candidate_afterstate.encode();
        let mut out = Vec::with_capacity(8 + PAYMENT_STATEMENT_24_BYTES + 1 + 8 + 8 + 2 * TREE_STATE_24_BYTES);
        out.extend_from_slice(b"ASF24V01");
        out.extend_from_slice(&pay);
        out.push(self.transition.output_lane);
        out.extend_from_slice(&self.transition.checkpoint_sequence.to_le_bytes());
        out.extend_from_slice(&self.transition.live_snapshot.sequence.to_le_bytes());
        out.extend_from_slice(&live_tree);
        out.extend_from_slice(&after);
        Ok(out)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestTerminalRequest24 {
    pub verifier_profile: [u8; 32],
    pub verifier_release: [u8; 32],
    pub pool: [u8; 32],
    pub output_lane: u8,
    pub checkpoint_sequence: u64,
    pub payment: PaymentPublic24,
}

impl PairForestTerminalRequest24 {
    pub fn encode(&self) -> Result<[u8; TERMINAL_REQUEST_24_BYTES], ()> {
        let pay = self.payment.encode()?;
        let mut out = [0u8; TERMINAL_REQUEST_24_BYTES];
        out[0..8].copy_from_slice(MAGIC_REQUEST_24);
        out[8..40].copy_from_slice(&self.verifier_profile);
        out[40..72].copy_from_slice(&self.verifier_release);
        out[72..104].copy_from_slice(&self.pool);
        out[104] = self.output_lane;
        out[105..113].copy_from_slice(&self.checkpoint_sequence.to_le_bytes());
        out[113..113 + PAYMENT_STATEMENT_24_BYTES].copy_from_slice(&pay);
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        if bytes.len() != TERMINAL_REQUEST_24_BYTES || &bytes[0..8] != MAGIC_REQUEST_24 {
            return Err(());
        }
        let verifier_profile: [u8; 32] = bytes[8..40].try_into().map_err(|_| ())?;
        let verifier_release: [u8; 32] = bytes[40..72].try_into().map_err(|_| ())?;
        let pool: [u8; 32] = bytes[72..104].try_into().map_err(|_| ())?;
        let output_lane = bytes[104];
        if usize::from(output_lane) >= LANE_COUNT_24 {
            return Err(());
        }
        let checkpoint_sequence = u64::from_le_bytes(bytes[105..113].try_into().map_err(|_| ())?);
        let payment = PaymentPublic24::decode(&bytes[113..113 + PAYMENT_STATEMENT_24_BYTES])?;
        Ok(Self {
            verifier_profile,
            verifier_release,
            pool,
            output_lane,
            checkpoint_sequence,
            payment,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairForestTerminalResult24 {
    pub binding_hash: [u8; 32],
    pub afterstate: PairVerifiedAfterstate24,
}

impl PairForestTerminalResult24 {
    pub fn encode(&self) -> [u8; TERMINAL_RESULT_24_BYTES] {
        let mut out = [0u8; TERMINAL_RESULT_24_BYTES];
        out[0..8].copy_from_slice(MAGIC_RESULT_24);
        out[8..40].copy_from_slice(&self.binding_hash);
        out[40..40 + TREE_STATE_24_BYTES].copy_from_slice(&self.afterstate.encode());
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ()> {
        if bytes.len() != TERMINAL_RESULT_24_BYTES || &bytes[0..8] != MAGIC_RESULT_24 {
            return Err(());
        }
        let binding_hash: [u8; 32] = bytes[8..40].try_into().map_err(|_| ())?;
        let afterstate = PairVerifiedAfterstate24::decode(&bytes[40..40 + TREE_STATE_24_BYTES])?;
        Ok(Self {
            binding_hash,
            afterstate,
        })
    }
}

/// Compute the 32-byte SHA-256 binding hash for `ASR24` using any 32-byte hash function.
pub fn terminal_result_binding_hash_24<F: Fn(&[&[u8]]) -> [u8; 32]>(
    hash: F,
    profile: &[u8; 32],
    release: &[u8; 32],
    pool: &[u8; 32],
    domain: &[u8; 32],
    output_lane: u8,
    checkpoint_sequence: u64,
    live_sequence: u64,
    payment_bytes: &[u8; PAYMENT_STATEMENT_24_BYTES],
) -> [u8; 32] {
    hash(&[
        b"ASPIS:V2:F5W24:ASR24-BINDING",
        profile,
        release,
        pool,
        domain,
        &[output_lane],
        &checkpoint_sequence.to_le_bytes(),
        &live_sequence.to_le_bytes(),
        payment_bytes,
    ])
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PairLeafWitness24 {
    pub first_commitment: Digest24,
    pub second_occupied: M31,
    pub second_commitment: Digest24,
    pub second_occupancy_inverse: M31,
}

impl PairLeafWitness24 {
    pub fn single_output(first: Digest24) -> Result<Self, ()> {
        if !digest24_canonical(&first) {
            return Err(());
        }
        Ok(Self {
            first_commitment: first,
            second_occupied: M31::ZERO,
            second_commitment: [M31::ZERO; 10],
            second_occupancy_inverse: M31::ZERO,
        })
    }

    pub fn two_outputs(first: Digest24, second: Digest24) -> Result<Self, ()> {
        if !digest24_canonical(&first) || !digest24_canonical(&second) || second[9] == M31::ZERO {
            return Err(());
        }
        let inv = m31_inv(second[9]);
        Ok(Self {
            first_commitment: first,
            second_occupied: M31::ONE,
            second_commitment: second,
            second_occupancy_inverse: inv,
        })
    }

    pub fn leaf_digest(&self) -> Digest24 {
        merkle_node_compress_24(&self.first_commitment, &self.second_commitment)
    }
}

#[inline]
fn m31_inv(a: M31) -> M31 {
    // a^(p-2) mod p, p - 2 = 2^31 - 3 = 0x7fff_fffd
    let mut base = a;
    let mut acc = M31::ONE;
    let mut e = P - 2;
    while e > 0 {
        if e & 1 == 1 {
            acc = acc.mul(base);
        }
        base = base.mul(base);
        e >>= 1;
    }
    acc
}

pub fn pair_forest_deposit_lane_24(commitment: &Digest24) -> Result<u8, ()> {
    if !digest24_canonical(commitment) {
        return Err(());
    }
    Ok((commitment[0].0 as u8) & 7)
}

pub fn pair_forest_output_lane_24(nullifier: &Digest24) -> Result<u8, ()> {
    if !digest24_canonical(nullifier) {
        return Err(());
    }
    Ok((nullifier[0].0 as u8) & 7)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PairInputNoteWitness24 {
    pub nullifier_key: Digest24,
    pub value: u32,
    pub salt: Digest24,
    pub pair_leaf: PairLeafWitness24,
    pub selected_second: bool,
    pub membership_siblings: [Digest24; TREE_DEPTH_24],
    pub membership_index: u32,
    pub input_lane: u8,
    pub super_root_siblings: [Digest24; 3],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutputNoteWitness24 {
    pub owner_key: Digest24,
    pub value: u32,
    pub salt: Digest24,
}
'''


F5W24_TRACE_RS = r'''#![allow(dead_code, unused_imports)]
//! Width-24 (27 base M31 columns = 24 Poseidon2 state + 3 partial-round aux) trace builder
//! and hiding noise injector for the eight-lane pair-forest relation.

use alloc::vec;
use alloc::vec::Vec;
use aspis_core::field::{M31, P};

use crate::poseidon2::MERKLE_NODE_COMPRESSION_V3_TWEAK;
use crate::poseidon24::{
    derive_nullifier_24, derive_owner_key_24, merkle_node_compress_24, note_commitment_24,
    permute24_with_quad_trace, Digest24, PAIR_EMPTY_ROOTS_24, POSEIDON24_RATE, POSEIDON24_WIDTH,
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace24 {
    pub state: [Vec<M31>; STATE_COLS_24],
    pub aux: [Vec<M31>; AUX_COLS_24],
}

impl Trace24 {
    pub fn zero() -> Self {
        Self {
            state: core::array::from_fn(|_| vec![M31::ZERO; TRACE_ROWS_24]),
            aux: core::array::from_fn(|_| vec![M31::ZERO; TRACE_ROWS_24]),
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

fn write_sponge_24(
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
    core::array::from_fn(|i| out[i])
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
    for (idx, raw) in values.into_iter().enumerate() {
        let base = VALUE_AUX_ROW_START_24 + 2 * idx;
        for bit in 0..30 {
            let row = if bit < 10 {
                base
            } else if bit < 20 {
                base + 1
            } else {
                base ^ 12
            };
            trace.state[bit % 10][row] = M31((raw >> bit) & 1);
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
        let b = M31((partial >> bit) & 1);
        if bit < 16 {
            trace.state[3 + bit][r6] = b;
        } else {
            trace.state[2 + (bit - 16)][r7] = b;
        }
    }
}

fn write_occupancy_24(
    trace: &mut Trace24,
    row: usize,
    witness: PairLeafWitness24,
    selected: Option<bool>,
) {
    trace.state[0][row] = witness.second_occupied;
    trace.state[1][row] = witness.second_occupancy_inverse;
    for l in 0..10 {
        trace.state[2 + l][row] = witness.second_commitment[l];
    }
    if let Some(sel) = selected {
        trace.state[12][row] = M31(u32::from(sel));
    }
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
) -> Result<(Digest24, Digest24), ()> {
    let owner = write_sponge_24(trace, 0, DOMAIN_OWNER_KEY, &input.nullifier_key);
    let inp = note_input_24(&owner, &input.salt, input.value, asset);
    let input_leaf = write_sponge_24(trace, 1, DOMAIN_NOTE, &inp);
    // Block 3 is canonical zero-input permutation (unused 3rd block slot).
    let _ = write_permutation_24(trace, 3, [M31::ZERO; 24], [M31::ZERO; POSEIDON24_RATE]);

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
    let mut current = write_node_24(trace, 4, left, right);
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
    let nullifier = write_sponge_24(trace, 25, DOMAIN_NULLIFIER, &nf_in);
    Ok((current, nullifier))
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
        || change.value == 0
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
    write_occupancy_24(&mut trace, OUTPUT_OCCUPANCY_ROW_24, output_leaf, None);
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
        || change.value == 0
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
    write_occupancy_24(&mut trace, OUTPUT_OCCUPANCY_ROW_24, output_leaf, None);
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

/// Fill every relation-free cell of `state[0..24]` and `aux[0..3]` with uniform M31 noise.
/// Constrained cells are never touched.
pub fn apply_hiding_noise_24<F: Fn(&[&[u8]]) -> [u8; 32]>(
    trace: &mut Trace24,
    hash: F,
    seed: &[u8; 32],
) {
    let mut counter = 0u64;
    let mut next_m31 = || -> M31 {
        loop {
            let block = hash(&[b"UNPROVED:V2:F5W24:TRACE-NOISE", seed, &counter.to_le_bytes()]);
            counter += 1;
            for chunk in block.chunks_exact(4) {
                let w = u32::from_le_bytes(chunk.try_into().unwrap()) & 0x7fff_ffff;
                if w < P {
                    return M31(w);
                }
            }
        }
    };
    // 1. Poseidon blocks 0..57: local rows 13, 14, 15 are completely relation-free on all 24 cols.
    for blk in 0..57 {
        for loc in 13..16 {
            let row = blk * 16 + loc;
            for col in 0..24 {
                trace.state[col][row] = next_m31();
            }
        }
    }
    // 2. Path aux blocks 57..63 (rows 912..1008):
    //    local rows 1,5,9,13 use cols 0..11; local rows 2,6,10,14 use cols 0..20;
    //    local rows 1^12=13, 5^12=9, 9^12=5, 13^12=1 overlap base rows;
    //    local rows 0, 3, 4, 7, 8, 11, 12, 15 are completely free on all 24 cols;
    //    cols 20..24 are free on every row of blocks 57..63.
    for blk in 57..63 {
        for loc in 0..16 {
            let row = blk * 16 + loc;
            let free_from = match loc {
                1 | 5 | 9 | 13 => 11,
                2 | 6 | 10 | 14 => 20,
                _ => 0,
            };
            for col in free_from..24 {
                trace.state[col][row] = next_m31();
            }
        }
    }
    // 3. Value & occupancy block 63 (rows 1008..1024):
    //    rows 1008..1014 (loc 0..6): cols 11..24 free;
    //    row 1014 (loc 6): cols 19..24 free; row 1015 (loc 7): cols 16..24 free;
    //    row 1016 (loc 8): cols 11..24 free (bit20..30 of value2 sit at 1012^12=1016? Wait: 4^12=8 -> cols 0..11!);
    //    row 1017 (loc 9): cols 13..24 free;
    //    row 1018 (loc 10): cols 12..24 free;
    //    row 1019 (loc 11): all 24 cols free;
    //    row 1020 (loc 12 = 0^12): cols 11..24 free;
    //    row 1021 (loc 13): all 24 cols free;
    //    row 1022 (loc 14 = 2^12): cols 11..24 free;
    //    row 1023 (loc 15): all 24 cols free.
    let b63_free: [usize; 16] = [11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 0, 11, 0, 11, 0];
    for loc in 0..16 {
        let row = 63 * 16 + loc;
        for col in b63_free[loc]..24 {
            trace.state[col][row] = next_m31();
        }
    }
    // 4. Partial-round auxiliary columns `aux[0..3]`:
    //    ONLY constrained on local rows 2..=5 of blocks 0..57 (228 rows).
    //    All 796 other rows are free.
    for row in 0..TRACE_ROWS_24 {
        let blk = row >> 4;
        let loc = row & 15;
        let constrained = blk < 57 && (2..=5).contains(&loc);
        if !constrained {
            for a in 0..3 {
                trace.aux[a][row] = next_m31();
            }
        }
    }
}
'''


F5W24_POSEIDON_RS = r'''#![allow(dead_code, unused_imports)]
//! Width-24 Plonky3 0.6.1 Poseidon2 AIR terminal in native F = M31[X]/(X^5 - X - 6).
//!
//! 30 rounds (R_F = 8, R_P = 22) packed into 11 transitions per 16-row block:
//!   row 0:     leading 2 full rounds (rate-14 absorption from xor12_z[0..14])
//!   row 1:     2 full rounds (EXTERNAL_INITIAL_24[2..4])
//!   rows 2..5: 4 quad-partial rows (4 partial rounds/row using aux[0..3], degree 5!)
//!   rows 6..8: 3 double-partial rows (2 partial rounds/row, degree 25)
//!   rows 9..10: 4 final full rounds (EXTERNAL_FINAL_24[0..4])
//!   row 11:    final output; row 12: absorption input.
//!
//! Split into `#[inline(never)]` helpers to keep every SBF stack frame < 1.5 KiB.

use super::f5_field::{
    qm31_m31_dot, qm31_pack_base4, qm31_sum_products4, red1, red_u64, Prepared, Quintic as F, M31,
    P_U64,
};
use crate::poseidon24::{
    EXTERNAL_FINAL_24, EXTERNAL_INITIAL_24, INTERNAL_24, INTERNAL_SHIFTS_24, POSEIDON24_RATE,
};

pub const POSEIDON24_PACKED_LANES: usize = 7; // 6 state packed lanes + 1 aux packed lane

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Poseidon24QuadOpeningsF {
    pub z: [F; 24],
    pub succ_z: [F; 24],
    pub xor12_z: [F; 24],
    pub aux: [F; 3],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Poseidon24SelectorsF {
    pub block: F,
    pub local: [F; 16],
}

#[inline(always)]
fn mat4_row_f(input: &[[u32; 5]; 4], output: usize) -> F {
    let mut out = [0u32; 5];
    let mut limb = 0;
    while limb < 5 {
        let a = input[0][limb] as u64;
        let b = input[1][limb] as u64;
        let c = input[2][limb] as u64;
        let d = input[3][limb] as u64;
        let raw = match output {
            0 => 2 * a + 3 * b + c + d,
            1 => a + 2 * b + 3 * c + d,
            2 => a + b + 2 * c + 3 * d,
            _ => 3 * a + b + c + 2 * d,
        };
        out[limb] = red1(raw);
        limb += 1;
    }
    F(out)
}

#[inline(never)]
pub fn external_linear_lazy_24_f(state: &mut [F; 24]) {
    let mut g = 0;
    while g < 6 {
        let s = 4 * g;
        let inp = [state[s].0, state[s + 1].0, state[s + 2].0, state[s + 3].0];
        state[s] = mat4_row_f(&inp, 0);
        state[s + 1] = mat4_row_f(&inp, 1);
        state[s + 2] = mat4_row_f(&inp, 2);
        state[s + 3] = mat4_row_f(&inp, 3);
        g += 1;
    }
    let mut sums = [[0u64; 5]; 4];
    let mut col = 0;
    while col < 4 {
        let mut limb = 0;
        while limb < 5 {
            sums[col][limb] = state[col].0[limb] as u64
                + state[4 + col].0[limb] as u64
                + state[8 + col].0[limb] as u64
                + state[12 + col].0[limb] as u64
                + state[16 + col].0[limb] as u64
                + state[20 + col].0[limb] as u64;
            limb += 1;
        }
        col += 1;
    }
    let mut idx = 0;
    while idx < 24 {
        let c = idx & 3;
        let cur = state[idx].0;
        let mut out = [0u32; 5];
        let mut limb = 0;
        while limb < 5 {
            out[limb] = red1(cur[limb] as u64 + sums[c][limb]);
            limb += 1;
        }
        state[idx] = F(out);
        idx += 1;
    }
}

#[inline(never)]
fn external_linear_packed_24_f(state: &mut [F; 24]) -> [F; 6] {
    external_linear_lazy_24_f(state);
    core::array::from_fn(|g| qm31_pack_base4(&state[4 * g..4 * g + 4]))
}

#[inline(never)]
pub fn internal_linear_lazy_24_f(state: &mut [F; 24]) {
    let mut sums = [0u64; 5];
    let mut lane = 0;
    while lane < 24 {
        let x = state[lane].0;
        sums[0] += x[0] as u64;
        sums[1] += x[1] as u64;
        sums[2] += x[2] as u64;
        sums[3] += x[3] as u64;
        sums[4] += x[4] as u64;
        lane += 1;
    }
    let s0 = state[0].0;
    let mut out0 = [0u32; 5];
    let mut limb = 0;
    while limb < 5 {
        out0[limb] = red_u64(sums[limb] + 2 * P_U64 - 2 * (s0[limb] as u64));
        limb += 1;
    }
    state[0] = F(out0);
    let mut lane = 1;
    while lane < 24 {
        let sh = u32::from(INTERNAL_SHIFTS_24[lane - 1]);
        let cur = state[lane].0;
        let mut out = [0u32; 5];
        let mut limb = 0;
        while limb < 5 {
            out[limb] = red_u64(sums[limb] + ((cur[limb] as u64) << sh));
            limb += 1;
        }
        state[lane] = F(out);
        lane += 1;
    }
}

#[inline(never)]
fn eval_leading_24_f(z: &[F; 24], xor12_z: &[F; 24]) -> [F; 6] {
    let mut st = *z;
    let mut lane = 0;
    while lane < POSEIDON24_RATE {
        st[lane] = st[lane].add(xor12_z[lane]);
        lane += 1;
    }
    external_linear_lazy_24_f(&mut st);
    let mut lane = 0;
    while lane < 24 {
        st[lane] = st[lane].add_m31(EXTERNAL_INITIAL_24[0][lane]).pow5();
        lane += 1;
    }
    external_linear_lazy_24_f(&mut st);
    let mut lane = 0;
    while lane < 24 {
        st[lane] = st[lane].add_m31(EXTERNAL_INITIAL_24[1][lane]).pow5();
        lane += 1;
    }
    external_linear_packed_24_f(&mut st)
}

#[inline(never)]
fn eval_full_24_f(z: &[F; 24], full_w: [F; 3]) -> [F; 6] {
    let mut st = *z;
    let mut lane = 0;
    while lane < 24 {
        let c_even = qm31_m31_dot(
            &full_w,
            &[
                M31(EXTERNAL_INITIAL_24[2][lane]),
                M31(EXTERNAL_FINAL_24[0][lane]),
                M31(EXTERNAL_FINAL_24[2][lane]),
            ],
        );
        st[lane] = st[lane].add(c_even).pow5();
        lane += 1;
    }
    external_linear_lazy_24_f(&mut st);
    let mut lane = 0;
    while lane < 24 {
        let c_odd = qm31_m31_dot(
            &full_w,
            &[
                M31(EXTERNAL_INITIAL_24[3][lane]),
                M31(EXTERNAL_FINAL_24[1][lane]),
                M31(EXTERNAL_FINAL_24[3][lane]),
            ],
        );
        st[lane] = st[lane].add(c_odd).pow5();
        lane += 1;
    }
    external_linear_packed_24_f(&mut st)
}

/// Four partial rounds per row (rows 2..=5) using committed witnesses `aux = [u1, u2, u3]`.
/// Degree in every variable is <= 5. Returns `(packed_state[6], packed_aux_residual)`.
#[inline(never)]
fn eval_quad_24_f(z: &[F; 24], aux: [F; 3], quad_w: [F; 4]) -> ([F; 6], F) {
    let c0 = qm31_m31_dot(
        &quad_w,
        &[
            M31(INTERNAL_24[0]),
            M31(INTERNAL_24[4]),
            M31(INTERNAL_24[8]),
            M31(INTERNAL_24[12]),
        ],
    );
    let c1 = qm31_m31_dot(
        &quad_w,
        &[
            M31(INTERNAL_24[1]),
            M31(INTERNAL_24[5]),
            M31(INTERNAL_24[9]),
            M31(INTERNAL_24[13]),
        ],
    );
    let c2 = qm31_m31_dot(
        &quad_w,
        &[
            M31(INTERNAL_24[2]),
            M31(INTERNAL_24[6]),
            M31(INTERNAL_24[10]),
            M31(INTERNAL_24[14]),
        ],
    );
    let c3 = qm31_m31_dot(
        &quad_w,
        &[
            M31(INTERNAL_24[3]),
            M31(INTERNAL_24[7]),
            M31(INTERNAL_24[11]),
            M31(INTERNAL_24[15]),
        ],
    );

    let mut st = *z;
    // Partial round 1 (degree 5 in z)
    st[0] = st[0].add(c0).pow5();
    internal_linear_lazy_24_f(&mut st);
    let r_u1 = aux[0].sub(st[0]);

    // Partial round 2: feed committed u1 into S-box (degree 5 in u1; st[1..24] stays degree 5)
    st[0] = aux[0].add(c1).pow5();
    internal_linear_lazy_24_f(&mut st);
    let r_u2 = aux[1].sub(st[0]);

    // Partial round 3: feed committed u2 into S-box (degree 5)
    st[0] = aux[1].add(c2).pow5();
    internal_linear_lazy_24_f(&mut st);
    let r_u3 = aux[2].sub(st[0]);

    // Partial round 4: feed committed u3 into S-box (degree 5)
    st[0] = aux[2].add(c3).pow5();
    internal_linear_lazy_24_f(&mut st);

    let packed_state: [F; 6] = core::array::from_fn(|g| qm31_pack_base4(&st[4 * g..4 * g + 4]));
    let packed_aux = qm31_pack_base4(&[r_u1, r_u2, r_u3, F::ZERO]);
    (packed_state, packed_aux)
}

#[inline(never)]
fn eval_double_24_f(z: &[F; 24], double_w: [F; 3]) -> [F; 6] {
    let c_even = qm31_m31_dot(
        &double_w,
        &[
            M31(INTERNAL_24[16]),
            M31(INTERNAL_24[18]),
            M31(INTERNAL_24[20]),
        ],
    );
    let c_odd = qm31_m31_dot(
        &double_w,
        &[
            M31(INTERNAL_24[17]),
            M31(INTERNAL_24[19]),
            M31(INTERNAL_24[21]),
        ],
    );
    let mut st = *z;
    st[0] = st[0].add(c_even).pow5();
    internal_linear_lazy_24_f(&mut st);
    st[0] = st[0].add(c_odd).pow5();
    internal_linear_lazy_24_f(&mut st);
    core::array::from_fn(|g| qm31_pack_base4(&st[4 * g..4 * g + 4]))
}

#[inline(never)]
pub fn evaluate_poseidon24_quad_f(
    openings: &Poseidon24QuadOpeningsF,
    selectors: &Poseidon24SelectorsF,
) -> [F; POSEIDON24_PACKED_LANES] {
    let leading_low = selectors.local[0];
    let full_low = selectors.local[1]
        .add(selectors.local[9])
        .add(selectors.local[10]);
    let quad_low = selectors.local[2]
        .add(selectors.local[3])
        .add(selectors.local[4])
        .add(selectors.local[5]);
    let double_low = selectors.local[6]
        .add(selectors.local[7])
        .add(selectors.local[8]);

    let leading = eval_leading_24_f(&openings.z, &openings.xor12_z);
    let full = eval_full_24_f(
        &openings.z,
        [selectors.local[1], selectors.local[9], selectors.local[10]],
    );
    let (quad, quad_aux) = eval_quad_24_f(
        &openings.z,
        openings.aux,
        [
            selectors.local[2],
            selectors.local[3],
            selectors.local[4],
            selectors.local[5],
        ],
    );
    let dbl = eval_double_24_f(
        &openings.z,
        [selectors.local[6], selectors.local[7], selectors.local[8]],
    );

    let weights = [leading_low, full_low, quad_low, double_low];
    let blk = Prepared::new(selectors.block);

    let mut out = [F::ZERO; POSEIDON24_PACKED_LANES];
    let mut g = 0;
    while g < 6 {
        let s = 4 * g;
        let target = qm31_pack_base4(&openings.succ_z[s..s + 4]);
        out[g] = blk.mul(qm31_sum_products4(
            weights,
            [
                target.sub(leading[g]),
                target.sub(full[g]),
                target.sub(quad[g]),
                target.sub(dbl[g]),
            ],
        ));
        g += 1;
    }
    out[6] = blk.mul(quad_low.mul(quad_aux));
    out
}
'''


def render_f5w24_copy_rs(sched):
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
    n_scratch = n_gl + n_gpl  # weight[0..n_gl] + pattern[0..n_gpl] (tags computed directly!)

    # Format active_mask_basis Rust code
    active_arms = []
    for m, blks in zip(active_unique, active_mask_blocks):
        low_expr = " + ".join(f"self.low[{bit}]" for bit in range(16) if (m >> bit) & 1)
        # Convert to .add chain
        low_bits = [bit for bit in range(16) if (m >> bit) & 1]
        if len(low_bits) > 8:
            comp_bits = [bit for bit in range(16) if not ((m >> bit) & 1)]
            low_chain = "QM31::ONE" + "".join(f".sub(self.low[{b}])" for b in comp_bits)
        else:
            low_chain = f"self.low[{low_bits[0]}]" + "".join(f".add(self.low[{b}])" for b in low_bits[1:])
        high_chain = f"self.high[{blks[0]}]" + "".join(f".add(self.high[{b}])" for b in blks[1:])
        active_arms.append(f"        acc = acc.add(({high_chain}).mul({low_chain}));")
    active_body = "\n".join(active_arms)

    # Emit COPY_LINKS_24 with precomputed gl_coord and gpl_coord!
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

    return f'''#![allow(dead_code, unused_imports)]
//! Width-24 133-link LogUp copy terminal & host helper builder in native F.
//!
//! Uses windowed 10-limb/24-limb pattern CSE and precomputed selector-tensor
//! contraction (zero per-link F*F multiplications).

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use super::f5_field::*;
use crate::poseidon24::POSEIDON24_WIDTH;

pub const COPY_LINKS_24_COUNT: usize = {n_links};
pub const COPY_PATTERNS_24_COUNT: usize = 13;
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
            len <<= 1;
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
        self.high[row >> 4].mul(self.low[row & 15])
    }}

    #[inline(never)]
    pub fn active(&self) -> QM31 {{
        let mut acc = QM31::ZERO;
{active_body}
        acc
    }}
}}

#[inline(always)]
fn window_10(prepared: &[Prepared; 10], z: &[QM31; 24], start: usize) -> QM31 {{
    let mut acc = prepared[0].mul(z[start]);
    let mut i = 1;
    while i < 10 {{
        acc = acc.add(prepared[i].mul(z[start + i]));
        i += 1;
    }}
    acc
}}

#[inline(never)]
fn pattern_values_windowed_24(
    z: &[QM31; POSEIDON24_WIDTH],
    lambda: QM31,
) -> [QM31; COPY_PATTERNS_24_COUNT] {{
    let mut powers = [QM31::ZERO; 10];
    let mut p = lambda;
    let mut i = 0;
    while i < 10 {{
        powers[i] = p;
        p = p.mul(lambda);
        i += 1;
    }}
    let prep: [Prepared; 10] = core::array::from_fn(|k| Prepared::new(powers[k]));
    // Compute window_0 and its 6-limb prefix (pattern 6) together.
    let mut w0_6 = prep[0].mul(z[0]);
    let mut k = 1;
    while k < 6 {{
        w0_6 = w0_6.add(prep[k].mul(z[k]));
        k += 1;
    }}
    let mut w0 = w0_6;
    while k < 10 {{
        w0 = w0.add(prep[k].mul(z[k]));
        k += 1;
    }}
    let w1 = window_10(&prep, z, 1);
    let w2 = window_10(&prep, z, 2);
    // Compute window_10 and its 4-limb prefix (pattern 5) together.
    let mut w10_4 = prep[0].mul(z[10]);
    let mut k = 1;
    while k < 4 {{
        w10_4 = w10_4.add(prep[k].mul(z[10 + k]));
        k += 1;
    }}
    let mut w10 = w10_4;
    while k < 10 {{
        w10 = w10.add(prep[k].mul(z[10 + k]));
        k += 1;
    }}
    let tail4 = prep[0]
        .mul(z[20])
        .add(prep[1].mul(z[21]))
        .add(prep[2].mul(z[22]))
        .add(prep[3].mul(z[23]));
    let lam10 = prep[9];
    let lam20 = Prepared::new(powers[9].square());
    let full24 = w0.add(lam10.mul(w10)).add(lam20.mul(tail4));
    [
        full24,             // 0: 0..24
        w0,                 // 1: 0..10
        w1,                 // 2: 1..11
        w2,                 // 3: 2..12
        w10,                // 4: 10..20
        w10_4,              // 5: 10..14
        w0_6,               // 6: 0..6
        prep[0].mul(z[0]),  // 7: [0]
        prep[0].mul(z[1]),  // 8: [1]
        prep[0].mul(z[2]),  // 9: [2]
        prep[0].mul(z[6]),  // 10: [6]
        prep[0].mul(z[10]), // 11: [10]
        prep[0].mul(z[12]), // 12: [12]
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
        let ph = selectors.high[usize::from(link.p_row >> 4)];
        let ch = selectors.high[usize::from(link.c_row >> 4)];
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
            // Compute tag dot product using ScalarDot (pure u64, zero F*F muls)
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
        p_val[pslot] = p_val[pslot].add(ps.mul(lift_m31(M31(link.tag)).add(patterns[usize::from(link.p_pat)])));
        c_val[cslot] = c_val[cslot].add(cs.mul(lift_m31(M31(link.tag)).add(patterns[usize::from(link.c_pat)])));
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

/// Host-side F-valued copy helper column `H` (1,024 entries; nonzero on active copy rows).
#[cfg(not(target_os = "solana"))]
pub fn build_copy_helper_f5w24(
    trace_state: &[Vec<M31>; POSEIDON24_WIDTH],
    append_index: u64,
    variant: Variant24,
    lambda: QM31,
    chi: QM31,
) -> [QM31; 1024] {{
    let mut powers = [QM31::ZERO; 24];
    let mut p = lambda;
    for slot in &mut powers {{
        *slot = p;
        p = p.mul(lambda);
    }}
    let pat_at = |row: usize, pat: u8| -> QM31 {{
        let slice_sum = |start: usize, len: usize| -> QM31 {{
            let mut acc = QM31::ZERO;
            for k in 0..len {{
                acc = acc.add(powers[k].mul_m31(trace_state[start + k][row]));
            }}
            acc
        }};
        match pat {{
            0 => slice_sum(0, 24),
            1 => slice_sum(0, 10),
            2 => slice_sum(1, 10),
            3 => slice_sum(2, 10),
            4 => slice_sum(10, 10),
            5 => slice_sum(10, 4),
            6 => slice_sum(0, 6),
            7 => powers[0].mul_m31(trace_state[0][row]),
            8 => powers[0].mul_m31(trace_state[1][row]),
            9 => powers[0].mul_m31(trace_state[2][row]),
            10 => powers[0].mul_m31(trace_state[6][row]),
            11 => powers[0].mul_m31(trace_state[10][row]),
            12 => powers[0].mul_m31(trace_state[12][row]),
            _ => QM31::ZERO,
        }}
    }};

    let mut helper = [QM31::ZERO; 1024];
    for link in COPY_LINKS_24 {{
        if !link_weight_24(link.wk, link.wl, append_index, variant) {{
            continue;
        }}
        let tag = QM31::from_m31(M31(link.tag));
        let prow = usize::from(link.p_row);
        let crow = usize::from(link.c_row);
        let p_ep = tag.add(pat_at(prow, link.p_pat));
        let c_ep = tag.add(pat_at(crow, link.c_pat));
        debug_assert_eq!(p_ep, c_ep, "copy link {{}} mismatch: p=({{}},{{}}) c=({{}},{{}})", link.tag - 0x4400_0000, prow, link.p_pat, crow, link.c_pat);
        let pd = chi.sub(p_ep);
        let cd = chi.sub(c_ep);
        if pd != QM31::ZERO {{
            helper[prow] = helper[prow].add(pd.try_inv().unwrap());
        }}
        if cd != QM31::ZERO {{
            helper[crow] = helper[crow].sub(cd.try_inv().unwrap());
        }}
    }}
    helper
}}
'''


F5W24_TERMINAL_RS = r'''#![allow(dead_code, unused_imports)]
//! Complete 29-column width-24 native quintic F semantic terminal.
//!
//! Committed columns (29):
//!   0..24  Poseidon2-24 state
//!   24..27 Partial-round auxiliary columns u1, u2, u3
//!   27     Copy helper H (in F)
//!   28     Sumcheck mask D (in F)
//!
//! Disjoint-row base-4 packing packs all semantic constraints into 24 F-lanes;
//! combined with 7 Poseidon2-24 lanes and 1 Copy lane -> 32 theta-lanes (degree 31).

use super::f5_field::*;
use super::f5w24_copy::{evaluate_with_selectors_24, Selectors24, Variant24};
use super::f5w24_poseidon::{
    evaluate_poseidon24_quad_f, Poseidon24QuadOpeningsF, Poseidon24SelectorsF,
};
use super::f5w24_types::{
    PairForestTerminalStatement24, PairLatePublicStatement24, PaymentPublic24, PAIR_CAPACITY_24,
};
use crate::poseidon2::MERKLE_NODE_COMPRESSION_V3_TWEAK;
use crate::poseidon24::{Digest24, PAIR_EMPTY_ROOTS_24, POSEIDON24_RATE};
use crate::spend::{DOMAIN_NOTE, DOMAIN_NULLIFIER, DOMAIN_OWNER_KEY};
use crate::VALUE_LIMIT;

pub const COLS_W24: usize = 29;
pub const BASE_COLS_W24: usize = 27;
pub const H_COL_W24: usize = 27;
pub const D_COL_W24: usize = 28;
pub const PACKED_SEMANTIC_LANES_W24: usize = 24;
pub const THETA_LANES_W24: usize = 7 + PACKED_SEMANTIC_LANES_W24 + 1; // 32 (degree 31)

const VALUE_AUX_BLOCK: usize = 63;

#[inline(always)]
fn lift_m31(v: M31) -> QM31 {
    QM31::from_m31(v)
}

#[inline(always)]
fn bounded_append_carry(mut index: u64) -> usize {
    let mut carry = 0usize;
    while carry < 20 && (index & 1) == 1 {
        index >>= 1;
        carry += 1;
    }
    carry
}

fn sum_high(sel: &Selectors24, ranges: &[core::ops::Range<usize>]) -> QM31 {
    let mut acc = QM31::ZERO;
    for r in ranges {
        let mut b = r.start;
        while b < r.end {
            acc = acc.add(sel.high[b]);
            b += 1;
        }
    }
    acc
}

fn add_preweighted(packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24], offset: usize, vals: &[QM31]) {
    let mut i = 0;
    while i < vals.len() {
        let lane = offset + i;
        let grp = lane >> 2;
        let slot = lane & 3;
        let mut p = [QM31::ZERO; 4];
        p[slot] = vals[i];
        packed[grp] = packed[grp].add(qm31_pack_base4(&p));
        i += 1;
    }
}

fn add_preweighted_shared(
    packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
    offset: usize,
    vals: &[QM31],
    selector: QM31,
) {
    let mut i = 0;
    while i < vals.len() {
        let base_lane = offset + i;
        let grp = base_lane >> 2;
        let start_slot = base_lane & 3;
        let take = core::cmp::min(4 - start_slot, vals.len() - i);
        let mut p = [QM31::ZERO; 4];
        let mut s = 0;
        while s < take {
            p[start_slot + s] = vals[i + s];
            s += 1;
        }
        packed[grp] = packed[grp].add(selector.mul(qm31_pack_base4(&p)));
        i += take;
    }
}

#[inline(never)]
fn validate_transition_24(
    pool: [u8; 32],
    domain: [u8; 32],
    transition: &PairLatePublicStatement24,
) -> Result<(), ()> {
    let src = transition.live_snapshot;
    let aft = transition.candidate_afterstate;
    if src.pool != pool
        || src.deployment_domain != domain
        || src.sequence != src.next_pair_index
        || src.next_pair_index >= PAIR_CAPACITY_24
        || src.next_pair_index.checked_add(1) != Some(aft.next_pair_index)
    {
        return Err(());
    }
    let idx = src.next_pair_index;
    let carry = bounded_append_carry(idx);
    let mut level = 0;
    while level < 20 {
        if level != carry {
            let expected = if level < carry || ((idx >> (level as u32)) & 1) == 0 {
                PAIR_EMPTY_ROOTS_24[level]
            } else {
                src.frontier[level]
            };
            if aft.next_frontier[level] != expected {
                return Err(());
            }
        }
        level += 1;
    }
    Ok(())
}

/// Initial (lanes 0..24 -> packed[0..6]) and absorption (lanes 24..48 -> packed[6..12]).
#[inline(never)]
fn add_schedule_lanes_24(
    packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
    variant: Variant24,
    z: &[QM31; 24],
    sel: &Selectors24,
) {
    let nodes = sum_high(sel, &[4..25, 33..57]);
    let first_common = sel.high[0]
        .add(sel.high[1])
        .add(sel.high[25])
        .add(sel.high[30]);
    let (transfer_first, fixed, chunk_eight_transfer, chunk_fourteen_transfer) = match variant {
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
    };

    let full_init_sel = sel.low[0].mul(first_common.add(transfer_first).add(fixed));
    let node_init_sel = sel.low[0].mul(nodes);
    let p_full = Prepared::new(full_init_sel);
    let p_full_node = Prepared::new(full_init_sel.add(node_init_sel));

    let note_first = sel.high[1].add(sel.high[30]).add(transfer_first);
    let domain = sel.high[0]
        .mul_m31(DOMAIN_OWNER_KEY)
        .add(note_first.mul_m31(DOMAIN_NOTE))
        .add(sel.high[25].mul_m31(DOMAIN_NULLIFIER));
    let length = sel.high[0]
        .mul_m31(M31(10))
        .add(note_first.mul_m31(M31(22)))
        .add(sel.high[25].mul_m31(M31(20)));
    let low0_dom = sel.low[0].mul(domain);
    let low0_len = sel.low[0].mul(length);
    let node_tweak = node_init_sel.mul_m31(MERKLE_NODE_COMPRESSION_V3_TWEAK);

    // Pack 24 initial lanes directly into packed[0..6]
    let mut g = 0;
    while g < 6 {
        let mut grp = [QM31::ZERO; 4];
        let mut s = 0;
        while s < 4 {
            let lane = 4 * g + s;
            let mut v = if lane < 10 || lane >= 20 {
                p_full_node.mul(z[lane])
            } else {
                p_full.mul(z[lane])
            };
            if lane == POSEIDON24_RATE {
                v = v.sub(low0_dom);
            } else if lane == POSEIDON24_RATE + 1 {
                v = v.sub(low0_len);
            } else if lane == 23 {
                v = v.sub(node_tweak);
            }
            grp[s] = v;
            s += 1;
        }
        packed[g] = packed[g].add(qm31_pack_base4(&grp));
        g += 1;
    }

    // Absorption row (low[12]): 5 lane thresholds (0, 6, 8, 10, 14)
    let chunk_six = sel.high[26];
    let chunk_eight = sel.high[2].add(sel.high[31]).add(chunk_eight_transfer);
    let chunk_ten = sel.high[0].add(nodes);
    let chunk_fourteen = sel.high[1]
        .add(sel.high[25])
        .add(sel.high[30])
        .add(chunk_fourteen_transfer);

    let b0 = fixed;
    let b6 = b0.add(chunk_six);
    let b8 = b6.add(chunk_eight);
    let b10 = b8.add(chunk_ten);
    let b14 = b10.add(chunk_fourteen);

    let scales = [
        Prepared::new(sel.low[12].mul(b0)),
        Prepared::new(sel.low[12].mul(b6)),
        Prepared::new(sel.low[12].mul(b8)),
        Prepared::new(sel.low[12].mul(b10)),
        Prepared::new(sel.low[12].mul(b14)),
    ];
    let mut g = 0;
    while g < 6 {
        let mut grp = [QM31::ZERO; 4];
        let mut s = 0;
        while s < 4 {
            let lane = 4 * g + s;
            let sc = if lane < 6 {
                scales[0]
            } else if lane < 8 {
                scales[1]
            } else if lane < 10 {
                scales[2]
            } else if lane < POSEIDON24_RATE {
                scales[3]
            } else {
                scales[4]
            };
            grp[s] = sc.mul(z[lane]);
            s += 1;
        }
        packed[6 + g] = packed[6 + g].add(qm31_pack_base4(&grp));
        g += 1;
    }
}

/// 24 private path directions on blocks 57..62 (disjoint from absorption blocks 0..56 -> packed[6..12]).
#[inline(never)]
fn add_path_lanes_24(
    packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
    openings: &Poseidon24QuadOpeningsF,
    sel: &Selectors24,
) {
    let path_sel = sum_high(sel, &[57..63]).mul(
        sel.low[1]
            .add(sel.low[5])
            .add(sel.low[9])
            .add(sel.low[13]),
    );
    let bit = openings.z[0];
    let right = path_sel.mul(bit);
    let left = path_sel.sub(right);
    add_preweighted(packed, 24, &[right.mul(bit.sub(QM31::ONE))]);
    let l: [QM31; 10] = core::array::from_fn(|i| openings.succ_z[i].sub(openings.z[1 + i]));
    let r: [QM31; 10] = core::array::from_fn(|i| openings.succ_z[10 + i].sub(openings.z[1 + i]));
    add_preweighted_shared(packed, 25, &l, left);
    add_preweighted_shared(packed, 35, &r, right);
}

#[inline(always)]
fn reconstruct_10_24(v: &[QM31; 24]) -> QM31 {
    let mut acc = v[9];
    let mut i = 9;
    while i > 0 {
        i -= 1;
        acc = acc.add(acc).add(v[i]);
    }
    acc
}

/// Value range & fee conservation on block 63 rows 1008..1015 -> packed[12..21].
#[inline(never)]
fn add_value_lanes_24(
    fee_amount: u32,
    packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
    openings: &Poseidon24QuadOpeningsF,
    sel: &Selectors24,
) {
    let range_sel = sel.high[VALUE_AUX_BLOCK].mul(sel.low[0].add(sel.low[2]).add(sel.low[4]));
    let mut range = [QM31::ZERO; 33];
    let mut i = 0;
    while i < 10 {
        range[i] = openings.z[i].square().sub(openings.z[i]);
        range[10 + i] = openings.succ_z[i].square().sub(openings.succ_z[i]);
        range[20 + i] = openings.xor12_z[i].square().sub(openings.xor12_z[i]);
        i += 1;
    }
    let rec = reconstruct_10_24(&openings.z)
        .add(reconstruct_10_24(&openings.succ_z).mul_m31(M31(1 << 10)))
        .add(reconstruct_10_24(&openings.xor12_z).mul_m31(M31(1 << 20)));
    range[30] = openings.z[10].sub(rec);
    range[31] = openings.succ_z[10];
    range[32] = openings.xor12_z[10];
    add_preweighted_shared(packed, 48, &range, range_sel);

    let cons_sel = sel.row(16 * VALUE_AUX_BLOCK + 6);
    let mut partial = [QM31::ZERO; 31];
    let mut prec = QM31::ZERO;
    let mut bit = 0;
    while bit < 30 {
        let val = if bit < 16 {
            openings.z[3 + bit]
        } else {
            openings.succ_z[2 + (bit - 16)]
        };
        partial[bit] = val.square().sub(val);
        prec = prec.add(val.mul_m31(M31(1u32 << (bit as u32))));
        bit += 1;
    }
    partial[30] = openings.z[2].sub(prec);
    add_preweighted_shared(packed, 48, &partial, cons_sel);

    let cons_eq = [
        cons_sel.mul(openings.z[0].sub(openings.z[1]).sub(openings.z[2])),
        cons_sel.mul(
            openings.succ_z[0]
                .sub(openings.succ_z[1])
                .sub(lift_m31(M31(fee_amount))),
        ),
    ];
    add_preweighted(packed, 81, &cons_eq);
}

/// Input & output occupancy on block 63 rows 1017, 1018 (disjoint from initial blocks 0..56 -> packed[0..4]).
#[inline(never)]
fn add_occupancy_lanes_24(
    packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
    variant: Variant24,
    z: &[QM31; 24],
    sel: &Selectors24,
) {
    let input = sel.row(16 * VALUE_AUX_BLOCK + 9);
    let output = sel.row(16 * VALUE_AUX_BLOCK + 10);
    let expected = match variant {
        Variant24::PrivateTransfer => M31::ONE,
        Variant24::Withdrawal => M31::ZERO,
    };
    let occ = z[0];
    let inv = z[1];
    let both = input.add(output);
    let selected = both.mul(occ);
    let empty = both.sub(selected);
    add_preweighted(
        packed,
        0,
        &[
            selected.mul(occ.sub(QM31::ONE)),
            // second_commitment[9] is at z[11]
            both.mul(z[11].mul(inv).sub(occ)),
        ],
    );
    let empty_vals: [QM31; 11] = core::array::from_fn(|i| if i == 0 { inv } else { z[1 + i] });
    add_preweighted_shared(packed, 2, &empty_vals, empty);
    // selected_second is at z[12] on input row 1017
    add_preweighted(
        packed,
        13,
        &[input
            .mul(z[12].mul(QM31::ONE.sub(occ)))
            .add(output.mul(occ.sub(lift_m31(expected))))],
    );
}

/// Fast 3-bucket selector-tensor public digest contraction (10 limbs -> 3 packed F-lanes at packed[21..24]).
#[inline(never)]
fn add_public_digest_lanes_24(
    packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
    stmt: &PairForestTerminalStatement24,
    z: &[QM31; 24],
    sel: &Selectors24,
) {
    #[inline(always)]
    fn push_digest(dots: &mut [ScalarDot; 10], h: QM31, d: &Digest24) {
        let mut i = 0;
        while i < 10 {
            dots[i].push(h, d[i]);
            i += 1;
        }
    }

    #[inline(always)]
    fn finish_bucket(
        packed: &mut [QM31; PACKED_SEMANTIC_LANES_W24],
        low: QM31,
        h_sum: QM31,
        dots: [ScalarDot; 10],
        z: &[QM31; 24],
        start: usize,
    ) {
        let [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9] = dots;
        let p_low = Prepared::new(low);
        let z0 = qm31_pack_base4(&z[start..start + 4]);
        let z1 = qm31_pack_base4(&z[start + 4..start + 8]);
        let z2 = qm31_pack_base4(&[z[start + 8], z[start + 9], QM31::ZERO, QM31::ZERO]);
        let e0 = qm31_pack_base4(&[d0.finish(), d1.finish(), d2.finish(), d3.finish()]);
        let e1 = qm31_pack_base4(&[d4.finish(), d5.finish(), d6.finish(), d7.finish()]);
        let e2 = qm31_pack_base4(&[d8.finish(), d9.finish(), QM31::ZERO, QM31::ZERO]);
        packed[21] = packed[21].add(p_low.mul(h_sum.mul(z0).sub(e0)));
        packed[22] = packed[22].add(p_low.mul(h_sum.mul(z1).sub(e1)));
        packed[23] = packed[23].add(p_low.mul(h_sum.mul(z2).sub(e2)));
    }

    let src = &stmt.transition.live_snapshot;
    let aft = &stmt.transition.candidate_afterstate;

    // Bucket A: start = 0, local = 11 (anchor@56, nullifier@26, recipient@28, change@31, next_root@53, carry@33+carry)
    let mut a_sum = sel.high[56]
        .add(sel.high[26])
        .add(sel.high[31])
        .add(sel.high[53]);
    let mut a_dots: [ScalarDot; 10] = core::array::from_fn(|_| ScalarDot::new());
    push_digest(&mut a_dots, sel.high[56], &stmt.payment.anchor_root());
    push_digest(&mut a_dots, sel.high[26], &stmt.payment.nullifier());
    match stmt.payment {
        PaymentPublic24::PrivateTransfer(p) => {
            a_sum = a_sum.add(sel.high[28]);
            push_digest(&mut a_dots, sel.high[28], &p.recipient_commitment);
            push_digest(&mut a_dots, sel.high[31], &p.change_commitment);
        }
        PaymentPublic24::Withdrawal(p) => {
            push_digest(&mut a_dots, sel.high[31], &p.change_commitment);
        }
    }
    push_digest(&mut a_dots, sel.high[53], &aft.next_root);
    let carry = bounded_append_carry(src.next_pair_index);
    if carry < 20 {
        let h = sel.high[33 + carry];
        a_sum = a_sum.add(h);
        push_digest(&mut a_dots, h, &aft.next_frontier[carry]);
    }
    finish_bucket(packed, sel.low[11], a_sum, a_dots, z, 0);

    // Bucket B (start = 10, local = 0: empty_root[level]) & Bucket C (start = 0, local = 12: frontier[level])
    let mut b_sum = QM31::ZERO;
    let mut c_sum = QM31::ZERO;
    let mut b_dots: [ScalarDot; 10] = core::array::from_fn(|_| ScalarDot::new());
    let mut c_dots: [ScalarDot; 10] = core::array::from_fn(|_| ScalarDot::new());
    let mut level = 0;
    while level < 20 {
        let h = sel.high[34 + level];
        if ((src.next_pair_index >> (level as u32)) & 1) == 0 {
            b_sum = b_sum.add(h);
            push_digest(&mut b_dots, h, &PAIR_EMPTY_ROOTS_24[level]);
        } else {
            c_sum = c_sum.add(h);
            push_digest(&mut c_dots, h, &src.frontier[level]);
        }
        level += 1;
    }
    finish_bucket(packed, sel.low[0], b_sum, b_dots, z, 10);
    finish_bucket(packed, sel.low[12], c_sum, c_dots, z, 0);
}

#[inline(never)]
fn semantic_packed_24(
    stmt: &PairForestTerminalStatement24,
    openings: &Poseidon24QuadOpeningsF,
    sel: &Selectors24,
) -> [QM31; PACKED_SEMANTIC_LANES_W24] {
    let variant = match stmt.payment {
        PaymentPublic24::PrivateTransfer(_) => Variant24::PrivateTransfer,
        PaymentPublic24::Withdrawal(_) => Variant24::Withdrawal,
    };
    let mut packed = [QM31::ZERO; PACKED_SEMANTIC_LANES_W24];
    add_schedule_lanes_24(&mut packed, variant, &openings.z, sel);
    add_path_lanes_24(&mut packed, openings, sel);
    add_value_lanes_24(stmt.payment.fee_amount(), &mut packed, openings, sel);
    add_occupancy_lanes_24(&mut packed, variant, &openings.z, sel);
    add_public_digest_lanes_24(&mut packed, stmt, &openings.z, sel);

    // Scalar lanes at positions 94, 95 (free slots 2, 3 of packed[23]):
    // asset_id sits at lane 7 of rows 2*16+12=44, 28*16+12=460 (transfer), 31*16+12=508.
    let asset_diff = openings.z[7].sub(lift_m31(stmt.payment.asset_id()));
    let input_asset = sel.row(2 * 16 + 12).mul(asset_diff);
    let mut output_scalar = sel.row(31 * 16 + 12).mul(asset_diff);
    match stmt.payment {
        PaymentPublic24::PrivateTransfer(_) => {
            output_scalar = output_scalar.add(sel.row(28 * 16 + 12).mul(asset_diff));
        }
        PaymentPublic24::Withdrawal(p) => {
            output_scalar = output_scalar.add(
                sel.row(16 * VALUE_AUX_BLOCK + 2)
                    .mul(openings.z[10].sub(lift_m31(M31(p.amount)))),
            );
        }
    }
    add_preweighted(&mut packed, 94, &[input_asset, output_scalar]);
    packed
}

#[inline(never)]
fn equality_value_24(left: &[QM31; 10], right: &[QM31; 10]) -> QM31 {
    let mut acc = QM31::ONE;
    let mut i = 0;
    while i < 10 {
        let p = left[i].mul(right[i]);
        let term = QM31::ONE.sub(left[i]).sub(right[i]).add(p.add(p));
        acc = acc.mul(term);
        i += 1;
    }
    acc
}

#[inline(never)]
pub fn terminal_f5w24(
    stmt: &PairForestTerminalStatement24,
    claims: &[[QM31; COLS_W24]; 3],
    alpha: &[QM31; 10],
    wide: &[QM31; 15],
) -> Result<QM31, ()> {
    stmt.payment.validate()?;
    validate_transition_24(
        stmt.payment.pool(),
        stmt.payment.deployment_domain(),
        &stmt.transition,
    )?;
    let openings = alloc::boxed::Box::new(Poseidon24QuadOpeningsF {
        z: claims[0][..24].try_into().unwrap(),
        succ_z: claims[1][..24].try_into().unwrap(),
        xor12_z: claims[2][..24].try_into().unwrap(),
        aux: claims[0][24..27].try_into().unwrap(),
    });
    let sel = Selectors24::boxed_at_point(alpha);
    let mut poseidon_block = QM31::ZERO;
    let mut b = 0;
    while b < 57 {
        poseidon_block = poseidon_block.add(sel.high[b]);
        b += 1;
    }
    let poseidon = evaluate_poseidon24_quad_f(
        &openings,
        &Poseidon24SelectorsF {
            block: poseidon_block,
            local: sel.low,
        },
    );
    let semantic = semantic_packed_24(stmt, &openings, &sel);
    let h_z = claims[0][H_COL_W24];
    let variant = match stmt.payment {
        PaymentPublic24::PrivateTransfer(_) => Variant24::PrivateTransfer,
        PaymentPublic24::Withdrawal(_) => Variant24::Withdrawal,
    };
    let copy = evaluate_with_selectors_24(
        &openings.z,
        h_z,
        &sel,
        wide[13],
        wide[14],
        stmt.transition.live_snapshot.next_pair_index,
        variant,
    );

    let theta = wide[12];
    let mut comp = copy.residual;
    let mut i = semantic.len();
    while i > 0 {
        i -= 1;
        comp = comp.mul_add(theta, semantic[i]);
    }
    let mut i = poseidon.len();
    while i > 0 {
        i -= 1;
        comp = comp.mul_add(theta, poseidon[i]);
    }
    let z_rand: [QM31; 10] = core::array::from_fn(|k| wide[k]);
    let eq = equality_value_24(&z_rand, alpha);
    let mu = wide[10];
    let coeff = mu.add(mu.square().mul(QM31::ONE.sub(copy.active)));
    Ok(eq.mul(comp).add(coeff.mul(h_z)))
}
'''


def edit_once(path: Path, old: str, new: str) -> None:
    s = path.read_text()
    if new in s:
        return
    cnt = s.count(old)
    assert cnt == 1, (str(path), cnt, old[:120])
    path.write_text(s.replace(old, new, 1))


def main() -> None:
    empty_roots = compute_empty_roots_24()
    sched = build_copy_schedule_24()

    stmt_src = Path("crates/aspis-statement/src")
    pool_v1 = stmt_src / "pool_v1"

    (stmt_src / "poseidon24.rs").write_text(render_poseidon24_rs(empty_roots))
    (pool_v1 / "f5w24_types.rs").write_text(F5W24_TYPES_RS)
    (pool_v1 / "f5w24_trace.rs").write_text(F5W24_TRACE_RS)
    (pool_v1 / "f5w24_poseidon.rs").write_text(F5W24_POSEIDON_RS)
    (pool_v1 / "f5w24_copy.rs").write_text(render_f5w24_copy_rs(sched))
    (pool_v1 / "f5w24_terminal.rs").write_text(F5W24_TERMINAL_RS)

    edit_once(
        stmt_src / "lib.rs",
        "pub mod poseidon2;",
        "pub mod poseidon2;\npub mod poseidon24;",
    )
    edit_once(
        pool_v1 / "mod.rs",
        '#[cfg(feature="r0")] pub mod f5_terminal;',
        '#[cfg(feature="r0")] pub mod f5_terminal;\n'
        'pub mod f5w24_types;\n'
        '#[cfg(not(target_os = "solana"))] pub mod f5w24_trace;\n'
        '#[cfg(feature="r0")] pub mod f5w24_poseidon;\n'
        '#[cfg(feature="r0")] pub mod f5w24_copy;\n'
        '#[cfg(feature="r0")] pub mod f5w24_terminal;',
    )
    print(
        f"Applied f5w24_statement.py cleanly "
        f"(133 copy links, {sched['active_count']} active rows, "
        f"{len(sched['gl_groups'])} gl coords, {len(sched['gpl_groups'])} gpl coords)."
    )


if __name__ == "__main__":
    main()
