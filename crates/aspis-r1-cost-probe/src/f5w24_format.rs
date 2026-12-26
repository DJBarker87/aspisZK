//! Wire format and canonicality scan for Binary (F5H-A2T) + Hybrid G-aff + simultaneous OOD.

use crate::transport::Variant;
use crate::verifier::Error;

pub const COLS: usize = 30;
pub const BASE_COLS: usize = 27;
pub const EXT_COLS: usize = 3;
pub const OOD_POINTS: usize = 3;
pub const F_BYTES: usize = 20;
pub const G_BYTES: usize = 40;
pub const QUERIES: usize = 21;

pub const TREE_ARITY: usize = 2;
pub const TREE_LEVELS: usize = 21;
pub const MAGIC: &[u8; 8] = b"ASPIS5F5";
pub const DOMAIN_TAG: &[u8] = b"v2-f5h-a2t-gaff-b21-q21-fg5";
pub const SEM_ROUND_COEFFS: usize = 27;
pub const FOLD_ROUND_COEFFS: usize = 6;

// Semantic section (rows 0..=27): c1_root (32) + 28 headers (140) + c2_root (32) + mask_sum (20)
// + 10 trimmed rounds (10 * 540 = 5,400) + row 27 claims (4 * 30 * 20 = 2,400) = 8,024 B.
// Simultaneous 3-point OOD endpoints (endpoint0 || endpoint1 || y2 = 3 * 30 * 20 = 1,800 B)
// follow immediately as raw canonical F elements at OFF_OOD..OFF_INACTIVE.
pub const SEMANTIC_PREFIX_BYTES: usize =
    32 + 28 * 5 + 32 + 20 + 10 * (SEM_ROUND_COEFFS * F_BYTES) + (4 * COLS * F_BYTES);
pub const SEMANTIC_BYTES: usize = SEMANTIC_PREFIX_BYTES;

pub const HEADER_BYTES: usize = 16;
pub const OOD_ENDPOINTS_BYTES: usize = OOD_POINTS * COLS * F_BYTES; // 1,800 (ep0 || ep1 || y2)
pub const INACTIVE_BYTES: usize = G_BYTES; // 40
pub const ROUND_BYTES: usize = FOLD_ROUND_COEFFS * G_BYTES; // 240
pub const FOLDED_ROOT_BYTES: usize = 32;
pub const FINAL_BYTES: usize = 64 * G_BYTES; // 2,560

pub const C1_POINT_BYTES: usize = BASE_COLS * 4 + F_BYTES; // 128
pub const C1_LEAF_BYTES: usize = 4 * C1_POINT_BYTES; // 512
pub const C2_POINT_BYTES: usize = 2 * F_BYTES; // 40 (H1, H2)
pub const C2_LEAF_BYTES: usize = 4 * C2_POINT_BYTES; // 160
pub const FOLDED_LEAF_BYTES: usize = 4 * G_BYTES; // 160
pub const OPENING_BYTES: usize =
    C1_LEAF_BYTES + C2_LEAF_BYTES + 32 + 32 + FOLDED_LEAF_BYTES + 32; // 928
pub const OPENINGS_BYTES: usize = QUERIES * OPENING_BYTES; // 15,776

pub const SLOT_NODES: [usize; 3] = [347, 347, 307];
pub const NODES_BYTES: usize = (SLOT_NODES[0] + SLOT_NODES[1] + SLOT_NODES[2]) * 32; // 31,424
pub const CERTIFICATE_BYTES: usize = 6 * 2 * G_BYTES; // 480
pub const GEOMETRY_BYTES: usize = QUERIES * 20; // 340

pub const OFF_HEADER: usize = 0;
pub const OFF_SEMANTIC: usize = OFF_HEADER + HEADER_BYTES; // 16
pub const OFF_OOD: usize = OFF_SEMANTIC + SEMANTIC_BYTES; // 8,040
pub const OFF_INACTIVE: usize = OFF_OOD + OOD_ENDPOINTS_BYTES; // 9,840
pub const OFF_ROUND0: usize = OFF_INACTIVE + INACTIVE_BYTES; // 9,880
pub const OFF_FOLDED_ROOT: usize = OFF_ROUND0 + ROUND_BYTES; // 10,120
pub const OFF_ROUND1: usize = OFF_FOLDED_ROOT + FOLDED_ROOT_BYTES; // 10,152
pub const OFF_FINAL: usize = OFF_ROUND1 + ROUND_BYTES; // 10,392
pub const OFF_OPENINGS: usize = OFF_FINAL + FINAL_BYTES; // 12,952
pub const OFF_NODES: usize = OFF_OPENINGS + OPENINGS_BYTES; // 28,728
pub const OFF_CERTIFICATE: usize = OFF_NODES + NODES_BYTES; // 60,152
pub const OFF_GEOMETRY: usize = OFF_CERTIFICATE + CERTIFICATE_BYTES; // 60,632
pub const PROOF_BYTES: usize = OFF_GEOMETRY + GEOMETRY_BYTES; // 60,972

const _: () = assert!(SEMANTIC_PREFIX_BYTES == 8_024);
const _: () = assert!(SEMANTIC_BYTES == 8_024);
const _: () = assert!(OPENING_BYTES == 928);
const _: () = assert!(PROOF_BYTES == 65372);

pub const fn slot_offset(slot: usize) -> usize {
    let mut at = OFF_NODES;
    let mut i = 0;
    while i < slot {
        at += 32 * SLOT_NODES[i];
        i += 1;
    }
    at
}

pub const fn row_shape_f5(row: u8) -> Option<(u8, usize)> {
    match row {
        0..=3 | 5..=15 => Some((0, 0)),
        4 => Some((1, 32)),
        16 => Some((2, F_BYTES)),
        17..=26 => Some((2, SEM_ROUND_COEFFS * F_BYTES)),
        27 => Some((3, 4 * COLS * F_BYTES)),
        _ => None,
    }
}

#[inline(always)]
pub fn parse_record_f5(row: u8, record: &[u8]) -> Result<&[u8], Error> {
    let Some((tag, size)) = row_shape_f5(row) else {
        return Err(Error::Semantic);
    };
    if record.len() != 5 + size
        || record[0] != tag
        || record[1..5] != (size as u32).to_le_bytes()
    {
        return Err(Error::Semantic);
    }
    Ok(&record[5..])
}

#[cfg(feature = "prover")]
pub fn encode_record_f5(row: u8, payload: &[u8]) -> Result<alloc::vec::Vec<u8>, Error> {
    let Some((tag, size)) = row_shape_f5(row) else {
        return Err(Error::Semantic);
    };
    if payload.len() != size {
        return Err(Error::Semantic);
    }
    let mut out = alloc::vec::Vec::with_capacity(5 + size);
    out.push(tag);
    out.extend_from_slice(&(size as u32).to_le_bytes());
    out.extend_from_slice(payload);
    Ok(out)
}

#[inline(never)]
pub fn parse_shape_f5(proof: &[u8]) -> Result<(), Error> {
    if proof.len() != PROOF_BYTES
        || &proof[..8] != MAGIC
        || proof[8] != Variant::S2.tag()
        || proof[9..16] != [0u8; 7]
    {
        return Err(Error::Parse);
    }
    Ok(())
}

#[inline(always)]
fn scan_words_canonical(slice: &[u8]) -> bool {
    const ONES: u64 = 0x0000_0001_0000_0001;
    const HIGHS: u64 = 0x8000_0000_8000_0000;
    let mut bad = 0u64;
    for b in slice.chunks_exact(32) {
        let w0 = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        let w1 = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
        let w2 = u64::from_le_bytes([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]);
        let w3 = u64::from_le_bytes([b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31]]);
        bad |= w0 | w0.wrapping_add(ONES)
            | w1 | w1.wrapping_add(ONES)
            | w2 | w2.wrapping_add(ONES)
            | w3 | w3.wrapping_add(ONES);
    }
    let tail = &slice[slice.len() / 32 * 32..];
    for b in tail.chunks_exact(8) {
        let w = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        bad |= w | w.wrapping_add(ONES);
    }
    if bad & HIGHS != 0 {
        return false;
    }
    let rem = &tail[tail.len() / 8 * 8..];
    if rem.len() == 4 {
        let v = u32::from_le_bytes([rem[0], rem[1], rem[2], rem[3]]);
        if v >= aspis_core::field::P {
            return false;
        }
    } else if !rem.is_empty() {
        return false;
    }
    true
}

/// Canonical M31 word scan over OOD endpoints (ep0||ep1||y2), inactive, round0, round1,
/// final_message, and all 17 query leaves (C1, C2, and G-valued folded leaves).
/// (Semantic rows 16..=27, certificate, and geometry hints are canonically checked during decode.)
#[inline(never)]
pub fn canonical_scan_f5(proof: &[u8]) -> Result<(), Error> {
    if !scan_words_canonical(&proof[OFF_OOD..OFF_FOLDED_ROOT])
        || !scan_words_canonical(&proof[OFF_ROUND1..OFF_OPENINGS])
    {
        return Err(Error::Parse);
    }
    let openings = &proof[OFF_OPENINGS..OFF_NODES];
    for i in 0..QUERIES {
        let q = &openings[i * OPENING_BYTES..(i + 1) * OPENING_BYTES];
        if !scan_words_canonical(&q[..C1_LEAF_BYTES + C2_LEAF_BYTES])
            || !scan_words_canonical(
                &q[C1_LEAF_BYTES + C2_LEAF_BYTES + 64
                    ..C1_LEAF_BYTES + C2_LEAF_BYTES + 64 + FOLDED_LEAF_BYTES],
            )
        {
            return Err(Error::Parse);
        }
    }
    Ok(())
}
