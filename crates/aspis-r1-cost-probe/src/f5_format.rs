//! Wire format and canonicality scan for the native quintic F (28-column, width-16) one-tx proof.

use crate::transport::Variant;
use crate::verifier::Error;

pub const COLS: usize = 28;
pub const BASE_COLS: usize = 26;
pub const EXT_COLS: usize = 2;
pub const F_BYTES: usize = 20;
pub const QUERIES: usize = 17;

pub const MAGIC: &[u8; 8] = b"ASPIS5F5";
pub const DOMAIN_TAG: &[u8] = b"v2-quintic-f5";

// Semantic section: c1_root (32) + 27 headers (135) + c2_root (32) + mask_sum (20)
// + 10 rounds (10 * 560) + row 25 (112 * 20) + row 26 (28 * 20) = 8,619 bytes.
pub const SEMANTIC_PREFIX_BYTES: usize = 32 + 26 * 5 + 32 + 20 + 10 * (28 * F_BYTES) + (4 * COLS * F_BYTES);
pub const ROW26_RECORD_BYTES: usize = 5 + COLS * F_BYTES;
pub const SEMANTIC_BYTES: usize = SEMANTIC_PREFIX_BYTES + ROW26_RECORD_BYTES;

pub const HEADER_BYTES: usize = 16;
pub const Y1_BYTES: usize = COLS * F_BYTES; // 560
pub const INACTIVE_BYTES: usize = F_BYTES; // 20
pub const ROUND_BYTES: usize = 7 * F_BYTES; // 140
pub const FOLDED_ROOT_BYTES: usize = 32;
pub const FINAL_BYTES: usize = 64 * F_BYTES; // 1,280

pub const C1_POINT_BYTES: usize = BASE_COLS * 4 + F_BYTES; // 124
pub const C1_LEAF_BYTES: usize = 4 * C1_POINT_BYTES; // 496
pub const C2_LEAF_BYTES: usize = 4 * F_BYTES; // 80
pub const FOLDED_LEAF_BYTES: usize = 4 * F_BYTES; // 80
pub const OPENING_BYTES: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 32 + 32 + FOLDED_LEAF_BYTES + 32; // 752
pub const OPENINGS_BYTES: usize = QUERIES * OPENING_BYTES; // 12,784

pub const SLOT_NODES: [usize; 3] = [761, 761, 712];
pub const NODES_BYTES: usize = (SLOT_NODES[0] + SLOT_NODES[1] + SLOT_NODES[2]) * 32; // 71,488
pub const CERTIFICATE_BYTES: usize = 6 * 2 * F_BYTES; // 240
pub const GEOMETRY_BYTES: usize = QUERIES * 20; // 340

pub const OFF_HEADER: usize = 0;
pub const OFF_SEMANTIC: usize = OFF_HEADER + HEADER_BYTES; // 16
pub const OFF_Y1: usize = OFF_SEMANTIC + SEMANTIC_BYTES; // 8,635
pub const OFF_INACTIVE: usize = OFF_Y1 + Y1_BYTES; // 9,195
pub const OFF_ROUND0: usize = OFF_INACTIVE + INACTIVE_BYTES; // 9,215
pub const OFF_FOLDED_ROOT: usize = OFF_ROUND0 + ROUND_BYTES; // 9,355
pub const OFF_ROUND1: usize = OFF_FOLDED_ROOT + FOLDED_ROOT_BYTES; // 9,387
pub const OFF_FINAL: usize = OFF_ROUND1 + ROUND_BYTES; // 9,527
pub const OFF_OPENINGS: usize = OFF_FINAL + FINAL_BYTES; // 10,807
pub const OFF_NODES: usize = OFF_OPENINGS + OPENINGS_BYTES; // 23,591
pub const OFF_CERTIFICATE: usize = OFF_NODES + NODES_BYTES; // 95,079
pub const OFF_GEOMETRY: usize = OFF_CERTIFICATE + CERTIFICATE_BYTES; // 95,319
pub const PROOF_BYTES: usize = OFF_GEOMETRY + GEOMETRY_BYTES; // 95,659

const _: () = assert!(SEMANTIC_PREFIX_BYTES == 8_054);
const _: () = assert!(SEMANTIC_BYTES == 8_619);
const _: () = assert!(OPENING_BYTES == 752);
const _: () = assert!(PROOF_BYTES == 95_659);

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
        0 | 1 | 3..=13 => Some((0, 0)),
        2 => Some((1, 32)),
        14 => Some((2, F_BYTES)),
        15..=24 => Some((2, 28 * F_BYTES)),
        25 => Some((3, 4 * COLS * F_BYTES)),
        26 => Some((4, COLS * F_BYTES)),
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
    for b in slice.chunks_exact(8) {
        let w = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        bad |= w | w.wrapping_add(ONES);
    }
    if bad & HIGHS != 0 {
        return false;
    }
    let rem = &slice[slice.len() / 8 * 8..];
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

/// Canonical M31 word scan over y1, inactive, round0, round1, final_message and all 17 query leaves.
/// (Semantic rows 14..=26, certificate, and geometry hints are canonically checked during decode.)
#[inline(never)]
pub fn canonical_scan_f5(proof: &[u8]) -> Result<(), Error> {
    if !scan_words_canonical(&proof[OFF_Y1..OFF_FOLDED_ROOT])
        || !scan_words_canonical(&proof[OFF_ROUND1..OFF_OPENINGS])
    {
        return Err(Error::Parse);
    }
    let openings = &proof[OFF_OPENINGS..OFF_NODES];
    for i in 0..QUERIES {
        let q = &openings[i * OPENING_BYTES..(i + 1) * OPENING_BYTES];
        if !scan_words_canonical(&q[..C1_LEAF_BYTES + C2_LEAF_BYTES])
            || !scan_words_canonical(&q[C1_LEAF_BYTES + C2_LEAF_BYTES + 64..C1_LEAF_BYTES + C2_LEAF_BYTES + 64 + FOLDED_LEAF_BYTES])
        {
            return Err(Error::Parse);
        }
    }
    Ok(())
}
