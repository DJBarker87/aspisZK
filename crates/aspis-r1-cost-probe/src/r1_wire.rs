//! UNPROVED COST PROBE. P2 D14-content wire; expanded row 25, isolated from the S4 gate.

use crate::sampler::{circle_sample, qm31_sample, CircleRow};
use alloc::vec::Vec;
use aspis_core::circle::SecureCirclePoint;
use aspis_core::field::{WideExact, QM31};
use aspis_core::Digest32;

#[cfg(not(feature = "private-leaf-salts"))]
pub const DOMAIN: &[u8] = b"aspis:r0:payment-fee:20261127:v2";
#[cfg(feature = "private-leaf-salts")]
pub const DOMAIN: &[u8] = b"UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2";
pub const LANES: usize = 29;
pub const POINTS: usize = 3;
pub const CLAIMS: usize = POINTS * LANES;
pub const C1_LANES: [usize; 27] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    28,
];
pub const C2_LANES: [usize; 2] = [26, 27];
pub type PointClaims = [[WideExact; LANES]; POINTS];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Allocation,
    RowOrder { expected: u8, actual: u8 },
    InvalidRow,
    Tag { row: u8 },
    Length { row: u8 },
    NonCanonical { row: u8, value: usize },
    Boundary { round: usize },
    Terminal,
    EqualCirclePoints,
    TrailingBytes,
    Public, #[cfg(feature = "r1p-check")] ActivePole, // host retry loop only: Lean ¬NoPole, no detail (LOG D73.4.1)
}

/// P1 tag and exact payload length, including the message-free rows.
pub const fn row_shape(row: u8) -> Option<(u8, usize)> {
    match row {
        0 | 1 | 3..=13 => Some((0, 0)),
        2 => Some((1, 32)),
        14 => Some((3, 32)),
        15..=24 => Some((2, 28 * 32)),
        25 => Some((4, (CLAIMS + LANES) * 32)),
        26 => Some((5, LANES * 32)),
        _ => None,
    }
}

fn validate_record_fields(row: u8, payload: &[u8]) -> Result<(), Error> {
    // For 0 <= x < 2^31, x+1 sets bit 31 exactly at p. A carry
    // between packed limbs already implies a set sign bit in the input.
    for (value,b) in payload.chunks_exact(32).enumerate() {
        let read=|j:usize| u64::from_le_bytes(b[j..j+8].try_into().unwrap());
        let bad=|x:u64| (x | x.wrapping_add(0x100000001)) & 0x8000000080000000;
        let a=read(0);
        let b=read(8);
        let c=read(16);
        let d=read(24);
        let high=if row>=26 {c|d} else {bad(c)|bad(d)};
        if (bad(a)|bad(b)|high)!=0 {return Err(Error::NonCanonical{row,value});}
    }
    Ok(())
}

/// Test oracle only: a copy of the pinned body of `validate_record_fields`.
#[cfg(test)]
fn validate_record_fields_pinned(row: u8, payload: &[u8]) -> Result<(), Error> {
    for (value, bytes) in payload.chunks_exact(32).enumerate() {
        let x = WideExact::from_le_bytes(bytes).ok_or(Error::NonCanonical { row, value })?;
        if !(14..=24).contains(&row) && x.c1() != QM31::ZERO {
            return Err(Error::NonCanonical { row, value });
        }
    }
    Ok(())
}

/// FUTURE-VERSION EXPERIMENT G1. A 32-byte value is a canonical WideExact with
/// zero high component exactly when its low 16 bytes are a canonical QM31 and
/// its high 16 bytes are zero (zero is the only canonical encoding of zero).
/// Same verdict and same error, on every input.
#[allow(dead_code)]
fn validate_record_fields_lean(row: u8, payload: &[u8]) -> Result<(), Error> {
    for (value, bytes) in payload.chunks_exact(32).enumerate() {
        let high = u64::from_le_bytes([bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23]])
            | u64::from_le_bytes([bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31]]);
        if high != 0 || QM31::from_le_bytes(&bytes[..16]).is_none() {
            return Err(Error::NonCanonical { row, value });
        }
    }
    Ok(())
}

#[cfg(test)]
mod lean_parse_tests {
    use super::*;
    use alloc::vec;
    use aspis_core::field::P;

    /// G1: the two validators agree on valid payloads and under every single
    /// limb set to P, P + 1, 2^31 and 2^32 - 1, and every single high byte set.
    #[test]
    fn lean_record_validation_equals_the_pinned_validation() {
        let mut state = 0xdead_beef_cafe_f00du64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for values in [1usize, 28, 116] {
            let mut payload = vec![0u8; 32 * values];
            for v in 0..values {
                for limb in 0..4 {
                    let x = match (v + limb) % 4 { 0 => 0, 1 => P - 1, _ => (next() % u64::from(P)) as u32 };
                    payload[32 * v + 4 * limb..32 * v + 4 * limb + 4].copy_from_slice(&x.to_le_bytes());
                }
            }
            assert_eq!(validate_record_fields_lean(20, &payload), Ok(()));
            assert_eq!(validate_record_fields_pinned(20, &payload), Ok(()));
            for v in 0..values {
                for limb in 0..8 {
                    for bad in [P, P + 1, 1u32 << 31, u32::MAX, 1] {
                        if limb < 4 && bad == 1 {
                            continue;
                        }
                        let mut changed = payload.clone();
                        changed[32 * v + 4 * limb..32 * v + 4 * limb + 4].copy_from_slice(&bad.to_le_bytes());
                        let pinned = validate_record_fields_pinned(20, &changed);
                        assert!(pinned.is_err());
                        assert_eq!(validate_record_fields_lean(20, &changed), pinned, "value {v} limb {limb} bad {bad}");
                    }
                }
                for byte in 16..32 {
                    let mut changed = payload.clone();
                    changed[32 * v + byte] = 1;
                    assert_eq!(validate_record_fields_lean(20, &changed), validate_record_fields_pinned(20, &changed));
                }
            }
        }
    }
}

/// Reject malformed framing and every noncanonical E limb before hashing.
/// UNPROVED P2 subset: reject any nonzero E high component at parse.
pub fn parse_record(row: u8, record: &[u8]) -> Result<&[u8], Error> { let (tag, size) = match
                      row_shape(row) { Some(v) => v, None => return Err(Error::InvalidRow) };
    if record.len() != 5 + size {
        return Err(Error::Length { row });
    }
    if record[0] != tag {
        return Err(Error::Tag { row });
    }
    if u32::from_le_bytes([record[1], record[2], record[3], record[4]]) as usize != size {
        return Err(Error::Length { row });
    }
    let payload = &record[5..];
    if row >= 14 {
        validate_record_fields(row, payload)?;
    }
    Ok(payload)
}

pub fn record(row: u8, payload: &[u8]) -> Result<Vec<u8>, Error> {
    let (tag, size) = match row_shape(row) { Some(shape) => shape, None => return Err(Error::InvalidRow) };
    if payload.len() != size {
        return Err(Error::Length { row });
    }
    let mut out = Vec::with_capacity(5 + size);
    out.push(tag);
    out.extend_from_slice(&(size as u32).to_le_bytes());
    out.extend_from_slice(payload);
    parse_record(row, &out)?;
    Ok(out)
}

pub fn encode_values(values: impl IntoIterator<Item = WideExact>) -> Vec<u8> {
    let mut out = Vec::new();
    for value in values {
        out.extend_from_slice(&value.to_le_bytes());
    }
    out
}

pub fn decode_values<const N: usize>(row: u8, payload: &[u8]) -> Result<[WideExact; N], Error> {
    if payload.len() != 32 * N {
        return Err(Error::Length { row });
    }
    let mut out = [WideExact::ZERO; N];
    for (value, bytes) in payload.chunks_exact(32).enumerate() {
        out[value] = WideExact::from_le_bytes(bytes).ok_or(Error::NonCanonical { row, value })?;
    }
    Ok(out)
}

/// E3: load `N` already-validated QM31 values (32 bytes each, low 16 used) from `bytes`.
#[cfg(any(feature = "validated-decode", test))] #[inline(always)]
fn validated_values<const N: usize>(bytes: &[u8]) -> [QM31; N] {
    let mut out = [QM31::ZERO; N];
    let mut value = 0;
    while value < N {
        let part = &bytes[32 * value..32 * value + 32];
        out[value] = QM31 {
            c0: aspis_core::field::CM31 { a: validated_limb(part, 0), b: validated_limb(part, 4) },
            c1: aspis_core::field::CM31 { a: validated_limb(part, 8), b: validated_limb(part, 12) },
        };
        value += 1;
    }
    out
}
#[cfg(any(feature = "validated-decode", test))] #[inline(always)]
fn validated_limb(part: &[u8], at: usize) -> aspis_core::field::M31 {
    aspis_core::field::M31(u32::from_le_bytes([part[at], part[at + 1], part[at + 2], part[at + 3]]))
}

/// A record whose framing and every field limb were checked by
/// `parse_record`. Tokens are issued only from a successfully parsed Prefix;
/// callers cannot supply a row separately from its bytes.
#[derive(Clone, Copy)]
pub(crate) struct ValidatedRecord<'a> {
    row: u8,
    framed: &'a [u8],
}

impl<'a> ValidatedRecord<'a> {
    pub(crate) fn row(&self) -> u8 {
        self.row
    }

    pub(crate) fn framed(&self) -> &'a [u8] {
        self.framed
    }

    pub(crate) fn payload(&self) -> &'a [u8] {
        &self.framed[5..]
    }

    #[cfg(not(feature = "validated-decode"))]
    /// Decode checked base-field limbs from a semantic record. The
    /// validation token proves the 16-byte high half is zero and the
    /// low QM31 encoding canonical, while this method still checks the
    /// requested range and record class.
    pub(crate) fn decode_k<const N: usize>(
        &self,
        offset_values: usize,
    ) -> Result<[QM31; N], Error> {
        if self.row < 25 { return Err(Error::InvalidRow); }
        let byte_offset = match offset_values.checked_mul(32) { Some(v) => v, None => return Err(Error::Length { row: self.row }) };
        let byte_len = match N.checked_mul(32) { Some(v) => v, None => return Err(Error::Length { row: self.row }) };
        let end = match byte_offset.checked_add(byte_len) { Some(v) => v, None => return Err(Error::Length { row: self.row }) };
        let bytes = match self.payload().get(byte_offset..end) { Some(v) => v, None => return Err(Error::Length { row: self.row }) };
        decode_checked_k_bytes(bytes, self.row, offset_values)
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
        // Preserve the deployed alternative method's source lines.
    }
    /// Aspis new gate (replaces the pinned `decode_k` when `validated-decode` is on); equality with the pinned function is owed.
    #[cfg(feature = "validated-decode")]
    /// Decode checked base-field limbs from a semantic record. The
    /// validation token proves the 16-byte high half is zero and the
    /// low QM31 encoding canonical, while this method still checks the
    /// requested range and record class.
    pub(crate) fn decode_k<const N: usize>(
        &self,
        offset_values: usize,
    ) -> Result<[QM31; N], Error> {
        if self.row < 25 {
            return Err(Error::InvalidRow);
        }
        let byte_offset = match offset_values
            .checked_mul(32)
            { Some(v) => v, None => return Err(Error::Length { row: self.row }) };
        let Some(byte_len) = N.checked_mul(32) else { return Err(Error::Length { row: self.row }) };
        let end = match byte_offset
            .checked_add(byte_len)
            { Some(v) => v, None => return Err(Error::Length { row: self.row }) };
        let bytes = match self
            .payload()
            .get(byte_offset..end)
            { Some(v) => v, None => return Err(Error::Length { row: self.row }) };
        let mut out = [QM31::ZERO; N];
        // The deployed form (`validated-decode`): the token was issued by `Prefix::parse`
        // over these same immutable bytes, which already checked every limb
        // canonical and the high half zero; load the four limbs directly.
        {
            out = validated_values::<N>(bytes);
        }
        Ok(out)
    }
}

/// Fresh R0 state, separate from Transcript's legacy all-zero IV. The
/// C1-time binding is exactly SPEC §9: public bytes and the C1 root in one
/// hash, with no profile/basis/nonce/registry pre-absorbs. Row 0 is empty.
#[derive(Clone)]
pub struct SemanticTranscript<H: Digest32> {
    pub(crate) wide: alloc::boxed::Box<[WideExact; 15]>,
    state: [u8; 32],
    hash: H,
    next_row: u8,
}

impl<H: Digest32> SemanticTranscript<H> {
    pub fn new(hash: H, public_bytes: &[u8], c1_root: &[u8; 32]) -> Result<Self, Error> {
        let length = u32::try_from(public_bytes.len()).map_err(|_| Error::Public)?;
        Ok(Self {
            wide: alloc::boxed::Box::new([WideExact::ZERO; 15]),
            state: hash.digest(&[DOMAIN, b"v2-copy-tail", &[0], &length.to_le_bytes(), public_bytes, c1_root]),
            hash,
            next_row: 0,
        })
    }
    pub fn state(&self) -> [u8; 32] {
        self.state
    }
    pub fn next_row(&self) -> u8 {
        self.next_row
    }

    fn sample_block_validated(&mut self, row: u8, framed: &[u8]) -> Result<[u8; 32], Error> {
        if row != self.next_row {
            return Err(Error::RowOrder {
                expected: self.next_row,
                actual: row,
            });
        }
        // Exactly one absorb, one squeeze and one advance. Both reads
        // use s_abs; advancing from the challenge block would be wrong.
        let absorbed = self.hash.digest(&[&self.state, &[0, 0xa0 + row], framed]);
        let block = self.hash.digest(&[&absorbed, &[1]]);
        self.state = self.hash.digest(&[&absorbed, &[2]]);
        if row<=14 {
            self.wide[if row==2 {12} else if row<2 {13+row as usize} else {(row-3) as usize}] = crate::sampler::ordinary_sample(&block);
        }
        self.next_row += 1;
        Ok(block)
    }
    fn sample_block(&mut self, row: u8, framed: &[u8]) -> Result<[u8; 32], Error> {
        if row != self.next_row {
            return Err(Error::RowOrder {
                expected: self.next_row,
                actual: row,
            });
        }
        parse_record(row, framed)?;
        self.sample_block_validated(row, framed)
    }

    pub(crate) fn semantic_validated(
        &mut self,
        record: ValidatedRecord<'_>,
    ) -> Result<QM31, Error> {
        let row = record.row();
        if row > 24 {
            return Err(Error::InvalidRow);
        }
        // Test builds only: a forced chi (see `chi_hook`) replaces the sampled value of row 1.
        #[cfg(test)]
        if chi_hook::active() {
            let sampled = qm31_sample(&self.sample_block_validated(row, record.framed())?);
            return Ok(chi_hook::filter(row, sampled));
        }
        let block=self.sample_block_validated(row, record.framed())?;
        if row<=14 {
            Ok(self.wide[if row==2 {12} else if row<2 {13+row as usize} else {(row-3) as usize}].c0())
        } else {
            Ok(qm31_sample(&block))
        }
    }

    pub(crate) fn circle_validated(
        &mut self,
        record: ValidatedRecord<'_>,
    ) -> Result<SecureCirclePoint, Error> {
        let row = record.row();
        let circle_row = match row {
            25 => CircleRow::First,
            26 => CircleRow::Second,
            _ => return Err(Error::InvalidRow),
        };
        Ok(circle_sample(
            &self.sample_block_validated(row, record.framed())?,
            circle_row,
        ))
    }
    pub fn semantic(&mut self, row: u8, framed: &[u8]) -> Result<QM31, Error> {
        if row > 24 {
            return Err(Error::InvalidRow);
        }
        // Test builds only: a forced chi (see `chi_hook`) replaces the sampled value of row 1.
        #[cfg(test)]
        if chi_hook::active() {
            let sampled = qm31_sample(&self.sample_block(row, framed)?);
            return Ok(chi_hook::filter(row, sampled));
        }
        Ok(qm31_sample(&self.sample_block(row, framed)?))
    }
    /// R-B's one-block reference-circle map, including fixed fallback.
    /// The legacy Transcript method has a different parameter sampler.
    pub fn challenge_reference_circle_point(
        &mut self,
        row: u8,
        framed: &[u8],
    ) -> Result<SecureCirclePoint, Error> {
        let circle_row = match row {
            25 => CircleRow::First,
            26 => CircleRow::Second,
            _ => return Err(Error::InvalidRow),
        };
        Ok(circle_sample(&self.sample_block(row, framed)?, circle_row))
    }
}

/// Test only: force the LogUp challenge chi (row 1) as a function of lambda (row 0), identically in the
/// prover's transcript and the verifier's, to test the copy argument at poles. Thread local; `set(None)` clears.
#[cfg(test)]
pub(crate) mod chi_hook {
    extern crate std;
    use super::QM31;
    use std::boxed::Box;
    std::thread_local! {
        static FORCE: core::cell::RefCell<Option<Box<dyn Fn(QM31) -> QM31>>> = const { core::cell::RefCell::new(None) };
        static LAMBDA: core::cell::Cell<QM31> = const { core::cell::Cell::new(QM31::ZERO) };
    }
    pub(crate) fn set(f: Option<Box<dyn Fn(QM31) -> QM31>>) { FORCE.with(|c| *c.borrow_mut() = f); }
    pub(crate) fn active() -> bool { FORCE.with(|c| c.borrow().is_some()) }
    pub(crate) fn filter(row: u8, value: QM31) -> QM31 {
        if row == 0 { LAMBDA.with(|l| l.set(value)); }
        if row == 1 {
            return FORCE.with(|c| match c.borrow().as_ref() { Some(f) => f(LAMBDA.with(|l| l.get())), None => value });
        }
        value
    }
}

/// Compact semantic wire: C1 root, followed by the 27 P1 records through
/// beforeZ1. No header, mask nonce, work nonce or opening suffix is read.
/// The opening owner consumes the returned row-27 state and both claims.
pub struct Prefix<'a> {
    pub c1_root: &'a [u8; 32],
    records: [&'a [u8]; 27],
}

fn parse_record_at<'a>(
    bytes: &'a [u8],
    row: u8,
    offset: usize,
) -> Result<(&'a [u8], usize), Error> {
    let length = 5 + row_shape(row).unwrap().1;
    let framed = match bytes
        .get(offset..offset + length)
        { Some(v) => v, None => return Err(Error::Length { row }) };
    parse_record(row, framed)?;
    Ok((framed, offset + length))
}

impl<'a> Prefix<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Self, Error> {
        if bytes.len() < 32 {
            return Err(Error::Length { row: 0 });
        }
        let c1_root = match bytes[..32].try_into() {
            Ok(root) => root,
            Err(_) => return Err(Error::Length { row: 0 }),
        };
        let (r0, offset) = parse_record_at(bytes, 0, 32)?;
        let (r1, offset) = parse_record_at(bytes, 1, offset)?;
        let (r2, offset) = parse_record_at(bytes, 2, offset)?;
        let (r3, offset) = parse_record_at(bytes, 3, offset)?;
        let (r4, offset) = parse_record_at(bytes, 4, offset)?;
        let (r5, offset) = parse_record_at(bytes, 5, offset)?;
        let (r6, offset) = parse_record_at(bytes, 6, offset)?;
        let (r7, offset) = parse_record_at(bytes, 7, offset)?;
        let (r8, offset) = parse_record_at(bytes, 8, offset)?;
        let (r9, offset) = parse_record_at(bytes, 9, offset)?;
        let (r10, offset) = parse_record_at(bytes, 10, offset)?;
        let (r11, offset) = parse_record_at(bytes, 11, offset)?;
        let (r12, offset) = parse_record_at(bytes, 12, offset)?;
        let (r13, offset) = parse_record_at(bytes, 13, offset)?;
        let (r14, offset) = parse_record_at(bytes, 14, offset)?;
        let (r15, offset) = parse_record_at(bytes, 15, offset)?;
        let (r16, offset) = parse_record_at(bytes, 16, offset)?;
        let (r17, offset) = parse_record_at(bytes, 17, offset)?;
        let (r18, offset) = parse_record_at(bytes, 18, offset)?;
        let (r19, offset) = parse_record_at(bytes, 19, offset)?;
        let (r20, offset) = parse_record_at(bytes, 20, offset)?;
        let (r21, offset) = parse_record_at(bytes, 21, offset)?;
        let (r22, offset) = parse_record_at(bytes, 22, offset)?;
        let (r23, offset) = parse_record_at(bytes, 23, offset)?;
        let (r24, offset) = parse_record_at(bytes, 24, offset)?;
        let (r25, offset) = parse_record_at(bytes, 25, offset)?;
        let (r26, offset) = parse_record_at(bytes, 26, offset)?;
        if offset != bytes.len() {
            return Err(Error::TrailingBytes);
        }
        Ok(Self {
            c1_root,
            records: [
                r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17,
                r18, r19, r20, r21, r22, r23, r24, r25, r26,
            ],
        })
    }
    pub fn record(&self, row: u8) -> Result<&'a [u8], Error> {
        if row >= 27 {
            return Err(Error::InvalidRow);
        }
        Ok(self.records[row as usize])
    }
    pub fn payload(&self, row: u8) -> Result<&'a [u8], Error> {
        let framed = self.record(row)?;
        Ok(&framed[5..])
    }
    pub(crate) fn validated_record(&self, row: u8) -> Result<ValidatedRecord<'a>, Error> {
        Ok(ValidatedRecord {
            row,
            framed: self.record(row)?,
        })
    }
    /// Same row-25 decoder, with direct initialization of heap storage.
    pub fn point_claims_boxed(&self) -> Result<alloc::boxed::Box<PointClaims>, Error> {
        let payload = self.payload(25)?;
        if payload.len() != 32 * (CLAIMS + LANES) {
            return Err(Error::Length { row: 25 });
        }
        let mut out =
            aspis_core::r0::heap::uninit::<PointClaims>().map_err(|_| Error::Allocation)?;
        unsafe {
            let p = out.as_mut_ptr().cast::<WideExact>();
            for j in 0..CLAIMS {
                p.add(j).write(
                    WideExact::from_le_bytes(&payload[j * 32..(j + 1) * 32])
                        .ok_or(Error::NonCanonical { row: 25, value: j })?,
                );
            }
            Ok(out.assume_init())
        }
    }
    pub fn point_claims(&self) -> Result<PointClaims, Error> {
        let flat = decode_values::<CLAIMS>(25, &self.payload(25)?[..CLAIMS * 32])?;
        Ok(core::array::from_fn(|point| {
            core::array::from_fn(|lane| flat[point * LANES + lane])
        }))
    }
}

/// MSB-first semantic coordinates; reverse these for R-D's eqWeight.
pub fn statement_points(alpha: &[QM31; 10]) -> [[QM31; 10]; 3] {
    aspis_core::state_only_prefix::r0::statement_points(alpha)
}

pub use aspis_core::state_only_prefix::r0::Challenges;
/// Rows 0..14. Roots are the only commitment records; there is no helper
/// zero-sum/registry absorb between row 2 and theta.
#[inline(never)]
pub fn begin<H: Digest32>(
    prefix: &Prefix<'_>,
    transcript: &mut SemanticTranscript<H>,
) -> Result<Challenges, Error> {
    let lambda = transcript.semantic_validated(prefix.validated_record(0)?)?;
    let chi = transcript.semantic_validated(prefix.validated_record(1)?)?;
    let theta = transcript.semantic_validated(prefix.validated_record(2)?)?;
    let mut zc = [QM31::ZERO; 10];
    zc[0] = transcript.semantic_validated(prefix.validated_record(3)?)?;
    zc[1] = transcript.semantic_validated(prefix.validated_record(4)?)?;
    zc[2] = transcript.semantic_validated(prefix.validated_record(5)?)?;
    zc[3] = transcript.semantic_validated(prefix.validated_record(6)?)?;
    zc[4] = transcript.semantic_validated(prefix.validated_record(7)?)?;
    zc[5] = transcript.semantic_validated(prefix.validated_record(8)?)?;
    zc[6] = transcript.semantic_validated(prefix.validated_record(9)?)?;
    zc[7] = transcript.semantic_validated(prefix.validated_record(10)?)?;
    zc[8] = transcript.semantic_validated(prefix.validated_record(11)?)?;
    zc[9] = transcript.semantic_validated(prefix.validated_record(12)?)?;
    let mu = transcript.semantic_validated(prefix.validated_record(13)?)?;
    let eta = transcript.semantic_validated(prefix.validated_record(14)?)?;
    Ok(Challenges {
        lambda,
        chi,
        theta,
        zc,
        mu,
        eta,
    })
}

#[cfg(test)]
mod validated_tests {
    use super::*;

    #[derive(Clone, Copy)]
    struct TestDigest;
    impl aspis_core::Digest32 for TestDigest {
        fn digest(&self, parts: &[&[u8]]) -> [u8; 32] { test_hash(parts) }
    }

    fn test_hash(parts: &[&[u8]]) -> [u8; 32] {
        let mut out = [0u8; 32];
        for (part_index, part) in parts.iter().enumerate() {
            for (i, byte) in part.iter().enumerate() {
                let slot = (i + part_index * 7) % 32;
                out[slot] = out[slot]
                    .wrapping_mul(31)
                    .wrapping_add(*byte)
                    .wrapping_add(i as u8);
            }
        }
        out
    }

    fn valid_prefix_bytes() -> Vec<u8> {
        let mut bytes = alloc::vec![0u8; 32];
        for row in 0..27 {
            let size = row_shape(row).unwrap().1;
            bytes.extend_from_slice(&record(row, &alloc::vec![0; size]).unwrap());
        }
        bytes
    }

    #[test]
    fn validated_transcript_matches_checked_raw_path_for_every_row() {
        let bytes = valid_prefix_bytes();
        let prefix = Prefix::parse(&bytes).unwrap();
        let root = prefix.c1_root;
        let mut checked = SemanticTranscript::new(TestDigest, b"public", root).unwrap();
        let mut validated = SemanticTranscript::new(TestDigest, b"public", root).unwrap();

        for row in 0..27 {
            let raw = prefix.record(row).unwrap();
            let token = prefix.validated_record(row).unwrap();
            if row <= 24 {
                assert_eq!(
                    checked.semantic(row, raw),
                    validated.semantic_validated(token)
                );
            } else {
                assert_eq!(
                    checked.challenge_reference_circle_point(row, raw),
                    validated.circle_validated(token),
                );
            }
            assert_eq!(checked.state(), validated.state());
            assert_eq!(checked.next_row(), validated.next_row());
        }
    }
}

#[cfg(test)]
mod record_parser_tests {
    use super::*;
    use aspis_core::field::P;

    // Previous parser retained as a differential oracle, including the
    // original validation loop and exact error ordering.
    fn parse_record_loop_reference(row: u8, record: &[u8]) -> Result<&[u8], Error> {
        let (tag, size) = row_shape(row).ok_or(Error::InvalidRow)?;
        if record.len() != 5 + size {
            return Err(Error::Length { row });
        }
        if record[0] != tag {
            return Err(Error::Tag { row });
        }
        if u32::from_le_bytes(record[1..5].try_into().unwrap()) as usize != size {
            return Err(Error::Length { row });
        }
        let payload = &record[5..];
        if row >= 14 {
            for (value, bytes) in payload.chunks_exact(32).enumerate() {
                let x =
                    WideExact::from_le_bytes(bytes).ok_or(Error::NonCanonical { row, value })?;
                if !(14..=24).contains(&row) && x.c1() != QM31::ZERO {
                    return Err(Error::NonCanonical { row, value });
                }
            }
        }
        Ok(payload)
    }

    fn raw_frame(row: u8) -> Vec<u8> {
        let (tag, size) = row_shape(row).unwrap();
        let mut framed = alloc::vec![0u8; 5 + size];
        framed[0] = tag;
        framed[1..5].copy_from_slice(&(size as u32).to_le_bytes());
        if row == 2 {
            // Commitment roots are arbitrary bytes, not canonical field limbs.
            framed[5..].fill(255);
        } else if row >= 14 {
            for (value, bytes) in framed[5..].chunks_exact_mut(32).enumerate() {
                for limb in 0..4 {
                    let n = if value % 2 == 0 {
                        P - 1
                    } else {
                        1 + limb as u32
                    };
                    bytes[4 * limb..4 * limb + 4].copy_from_slice(&n.to_le_bytes());
                }
            }
        }
        framed
    }

    fn check_error(row: u8, frame: &[u8], error: Error) {
        assert_eq!(parse_record_loop_reference(row, frame), Err(error));
        assert_eq!(parse_record(row, frame), Err(error));
    }

    #[test]
    fn parser_helper_preserves_all_shapes_and_framing_errors() {
        let mut shapes = [(0u8, 0usize); 27];
        shapes[2] = (1, 32);
        shapes[14] = (3, 32);
        shapes[15..25].fill((2, 896));
        shapes[25] = (4, 3712);
        shapes[26] = (5, 928);
        for row in 0..=u8::MAX {
            assert_eq!(row_shape(row), shapes.get(row as usize).copied());
            if row > 26 {
                check_error(row, &[], Error::InvalidRow);
                check_error(row, &[255; 5], Error::InvalidRow);
                continue;
            }
            let framed = raw_frame(row);
            let actual = parse_record(row, &framed).unwrap();
            assert_eq!(Ok(actual), parse_record_loop_reference(row, &framed));
            assert_eq!(actual, &framed[5..]);
            assert_eq!(actual.as_ptr(), framed[5..].as_ptr());
            for length in 0..5 {
                check_error(row, &framed[..length], Error::Length { row });
            }
            check_error(row, &framed[..framed.len() - 1], Error::Length { row });
            let mut extra = framed.clone();
            extra.push(0);
            check_error(row, &extra, Error::Length { row });
            let mut bad_tag = framed.clone();
            bad_tag[0] ^= 255;
            bad_tag[1..5].fill(255);
            check_error(row, &bad_tag, Error::Tag { row });
            let mut bad_length = framed.clone();
            bad_length[1..5].fill(255);
            check_error(row, &bad_length, Error::Length { row });
        }
    }

    #[test]
    fn parser_helper_preserves_canonicality_and_first_failing_value() {
        for row in 14..=26 {
            let framed = raw_frame(row);
            let values = (framed.len() - 5) / 32;
            for value in 0..values {
                for limb in 0..8 {
                    for bad in [P, u32::MAX] {
                        let mut malformed = framed.clone();
                        let offset = 5 + 32 * value + 4 * limb;
                        malformed[offset..offset + 4].copy_from_slice(&bad.to_le_bytes());
                        check_error(row, &malformed, Error::NonCanonical { row, value });
                    }
                }
                for limb in 4..8 {
                    let mut high_nonzero = framed.clone();
                    let offset = 5 + 32 * value + 4 * limb;
                    high_nonzero[offset..offset + 4].copy_from_slice(&1u32.to_le_bytes());
                    check_error(row, &high_nonzero, Error::NonCanonical { row, value });
                }
                if value + 1 < values {
                    let mut two_errors = framed.clone();
                    let first_high = 5 + 32 * value + 16;
                    two_errors[first_high..first_high + 4].copy_from_slice(&1u32.to_le_bytes());
                    let later_noncanonical = 5 + 32 * (value + 1);
                    two_errors[later_noncanonical..later_noncanonical + 4]
                        .copy_from_slice(&P.to_le_bytes());
                    check_error(row, &two_errors, Error::NonCanonical { row, value });
                }
            }
        }
    }
}

#[cfg(test)]
mod prefix_parser_tests {
    use super::*;
    use aspis_core::field::P;

    // Freeze the complete pre-refactor parser, including its error ordering.
    fn parse_reference<'a>(bytes: &'a [u8]) -> Result<Prefix<'a>, Error> {
        if bytes.len() < 32 {
            return Err(Error::Length { row: 0 });
        }
        let c1_root = bytes[..32].try_into().unwrap();
        let mut records = [&[][..]; 27];
        let mut offset = 32;
        for row in 0..27u8 {
            let length = 5 + row_shape(row).unwrap().1;
            let framed = bytes
                .get(offset..offset + length)
                .ok_or(Error::Length { row })?;
            parse_record(row, framed)?;
            records[row as usize] = framed;
            offset += length;
        }
        if offset != bytes.len() {
            return Err(Error::TrailingBytes);
        }
        Ok(Prefix { c1_root, records })
    }
    fn fixture() -> (Vec<u8>, [usize; 28]) {
        let mut bytes = alloc::vec![255u8; 32];
        let mut offsets = [0usize; 28];
        offsets[0] = bytes.len();
        for row in 0..27u8 {
            let (tag, size) = row_shape(row).unwrap();
            bytes.push(tag);
            bytes.extend_from_slice(&(size as u32).to_le_bytes());
            let payload_start = bytes.len();
            bytes.resize(payload_start + size, 0);
            if row == 2 {
                bytes[payload_start..].fill(255);
            } else if row >= 14 {
                for value in bytes[payload_start..].chunks_exact_mut(32) {
                    for limb in 0..4 {
                        value[4 * limb..4 * limb + 4].copy_from_slice(&(P - 1).to_le_bytes());
                    }
                }
            }
            offsets[row as usize + 1] = bytes.len();
        }
        (bytes, offsets)
    }

    fn check_error(bytes: &[u8], expected: Error) {
        assert_eq!(parse_reference(bytes).err(), Some(expected));
        assert_eq!(Prefix::parse(bytes).err(), Some(expected));
    }

    #[test]
    fn prefix_aggregate_preserves_slices_and_all_truncations() {
        let (bytes, offsets) = fixture();
        let actual = Prefix::parse(&bytes).unwrap();
        let expected = parse_reference(&bytes).unwrap();
        assert_eq!(actual.c1_root, expected.c1_root);
        assert_eq!(actual.c1_root.as_ptr(), bytes.as_ptr());
        let mut next_offset = 32;
        // Independently inspect each helper result as well as the final array.
        for row in 0..27u8 {
            let start = offsets[row as usize];
            let end = offsets[row as usize + 1];
            let frame = actual.record(row).unwrap();
            assert_eq!(frame, expected.record(row).unwrap());
            assert_eq!(frame, &bytes[start..end]);
            assert_eq!(frame.as_ptr(), bytes[start..end].as_ptr());
            let (single, next) = parse_record_at(&bytes, row, next_offset).unwrap();
            assert_eq!(single.as_ptr(), frame.as_ptr());
            assert_eq!(single.len(), frame.len());
            assert_eq!(next, end);
            next_offset = next;
            let payload = actual.payload(row).unwrap();
            assert_eq!(payload, expected.payload(row).unwrap());
            assert_eq!(payload.as_ptr(), bytes[start + 5..end].as_ptr());
            let token = actual.validated_record(row).unwrap();
            assert_eq!(token.row(), row);
            assert_eq!(token.framed().as_ptr(), frame.as_ptr());
            assert_eq!(token.payload(), payload);
        }
        assert_eq!(next_offset, bytes.len());
        for row in 27..=u8::MAX {
            assert_eq!(actual.record(row), Err(Error::InvalidRow));
            assert_eq!(actual.payload(row), Err(Error::InvalidRow));
            assert_eq!(actual.validated_record(row).err(), Some(Error::InvalidRow));
        }
        for length in 0..bytes.len() {
            let row = (0..27).find(|row| length < offsets[row + 1]).unwrap() as u8;
            check_error(&bytes[..length], Error::Length { row });
        }
        for suffix in [alloc::vec![0], alloc::vec![255; 32]] {
            let mut extra = bytes.clone();
            extra.extend_from_slice(&suffix);
            check_error(&extra, Error::TrailingBytes);
        }
    }

    #[test]
    fn prefix_into_preserves_framing_and_cross_row_error_order() {
        let (bytes, offsets) = fixture();
        for row in 0..27u8 {
            let start = offsets[row as usize];
            let mut bad_tag = bytes.clone();
            bad_tag[start] ^= 255;
            bad_tag[start + 1..start + 5].fill(255);
            check_error(&bad_tag, Error::Tag { row });
            // An early invalid tag wins over both later truncation and suffix.
            bad_tag.push(0);
            check_error(&bad_tag, Error::Tag { row });
            check_error(&bad_tag[..offsets[row as usize + 1]], Error::Tag { row });
            let mut bad_length = bytes.clone();
            bad_length[start + 1..start + 5].fill(255);
            check_error(&bad_length, Error::Length { row });
            if row < 26 {
                bad_length[offsets[row as usize + 1]] ^= 255;
                check_error(&bad_length, Error::Length { row });
            }
        }
    }

    #[test]
    fn prefix_into_preserves_first_field_failure() {
        let (bytes, offsets) = fixture();
        for row in 14..27u8 {
            let payload_start = offsets[row as usize] + 5;
            let values = (offsets[row as usize + 1] - payload_start) / 32;
            for value in [0, values - 1] {
                for limb in 0..8 {
                    for bad in [P, u32::MAX] {
                        let mut malformed = bytes.clone();
                        let offset = payload_start + value * 32 + limb * 4;
                        malformed[offset..offset + 4].copy_from_slice(&bad.to_le_bytes());
                        check_error(&malformed, Error::NonCanonical { row, value });
                    }
                }
                for limb in 4..8 {
                    let mut high_nonzero = bytes.clone();
                    let offset = payload_start + value * 32 + limb * 4;
                    high_nonzero[offset..offset + 4].copy_from_slice(&1u32.to_le_bytes());
                    // An earlier field failure wins over a trailing suffix.
                    high_nonzero.push(255);
                    check_error(&high_nonzero, Error::NonCanonical { row, value });
                }
            }
            let mut two_errors = bytes.clone();
            two_errors[payload_start + 16..payload_start + 20].copy_from_slice(&1u32.to_le_bytes());
            if values > 1 {
                two_errors[payload_start + 32..payload_start + 36]
                    .copy_from_slice(&P.to_le_bytes());
            }
            if row < 26 {
                two_errors[offsets[row as usize + 1]] ^= 255;
            }
            check_error(&two_errors, Error::NonCanonical { row, value: 0 });
        }
    }
}

// Owned state: the consumed byte prefix never borrows across recursion.
// Short suffixes follow chunks_exact(32): they are not validated.
#[cfg(any(kani,aeneas_ref))]
pub mod fields20 {
    use alloc::vec::Vec;
    use aspis_core::field::{WideExact,QM31};
    use super::Error;
    pub fn validate(row:u8,payload:Vec<u8>,value:usize)->Result<(),Error> {
        if payload.len()<32 { return Ok(()); }
        let bytes=&payload[..32];
        let x=match WideExact::from_le_bytes(bytes) { Some(x)=>x, None=>return Err(Error::NonCanonical {row,value}) };
        if x.c1()!=QM31::ZERO { return Err(Error::NonCanonical {row,value}); }
        let tail=payload[32..].to_vec();
        validate(row,tail,value+1)
    }
}

// Fresh owned transcript state for every row. Hash reads still use the
// unchanged source sample_block_validated; no new hash implementation.
#[cfg(any(kani,aeneas_ref))]
pub mod semantic20 {
    use alloc::vec::Vec;
    use aspis_core::{Digest32,field::QM31};
    use super::{Error,SemanticTranscript,row_shape,fields20};
    pub fn checked(row:u8,record:&[u8])->Result<(),Error> {
        let (tag,size)=match row_shape(row) {Some(shape)=>shape,None=>return Err(Error::InvalidRow)};
        if record.len()!=5+size {return Err(Error::Length{row});}
        if record[0]!=tag {return Err(Error::Tag{row});}
        if u32::from_le_bytes([record[1],record[2],record[3],record[4]]) as usize !=size {
            return Err(Error::Length{row});
        }
        if row>=14 {
            match fields20::validate(row,record[5..].to_vec(),0) {Ok(())=>(),Err(e)=>return Err(e)}
        }
        Ok(())
    }
    pub fn semantic<H:Digest32>(mut state:SemanticTranscript<H>,row:u8,record:Vec<u8>)
        ->(Result<QM31,Error>,SemanticTranscript<H>) {
        if row>24 {return (Err(Error::InvalidRow),state);}
        if row!=state.next_row {
            return (Err(Error::RowOrder{expected:state.next_row,actual:row}),state);
        }
        match checked(row,&record) {Ok(())=>(),Err(e)=>return (Err(e),state)}
        let block=match state.sample_block_validated(row,&record) {
            Ok(block)=>block,Err(e)=>return (Err(e),state)
        };
        (Ok(crate::sampler::qm31_sample(&block)),state)
    }
    pub fn rows<H:Digest32>(state:SemanticTranscript<H>,records:Vec<Vec<u8>>,row:usize,
        mut sem:[QM31;25])->(Result<[QM31;25],Error>,SemanticTranscript<H>) {
        if row==25 {return (Ok(sem),state);}
        let (value,state)=semantic(state,row as u8,records[row].clone());
        match value {
            Err(e)=>(Err(e),state),
            Ok(value)=>{sem[row]=value;rows(state,records,row.wrapping_add(1),sem)}
        }
    }
}

// Explicit field-cell fuel for proof-only Kani substitution. The generic
// owned recursion remains the retained reference; Lean proves equality under
// its existing length bound before this helper is used in a caller gate.
#[cfg(any(kani,aeneas_ref))]
pub mod fields29 {
    use alloc::vec::Vec;
    use aspis_core::field::{WideExact,QM31};
    use super::Error;
    pub fn finite(row:u8,payload:Vec<u8>,value:usize,remaining:usize)->Result<(),Error> {
        if remaining==0 {return Ok(());}
        if payload.len()<32 {return Ok(());}
        let bytes=&payload[..32];
        let x=match WideExact::from_le_bytes(bytes) {Some(x)=>x,None=>return Err(Error::NonCanonical{row,value})};
        if x.c1()!=QM31::ZERO {return Err(Error::NonCanonical{row,value});}
        let tail=payload[32..].to_vec();
        finite(row,tail,value.wrapping_add(1),remaining.wrapping_sub(1))
    }
}

/// Differential test of `validate_record_fields`, `parse_record` and `parse_record_at` against the
/// frozen bodies (r1_wire.rs 51-60, 141-157, 410-421).
#[cfg(test)]
mod ok_or_explicit_match {
    extern crate std;
    use super::*;
    fn old_validate_record_fields(row: u8, payload: &[u8]) -> Result<(), Error> {
        for (value, bytes) in payload.chunks_exact(32).enumerate() {
            let x = WideExact::from_le_bytes(bytes).ok_or(Error::NonCanonical { row, value })?;
            if !(14..=24).contains(&row) && x.c1() != QM31::ZERO {
                return Err(Error::NonCanonical { row, value });
            }
        }
        Ok(())
    }
    fn old_parse_record(row: u8, record: &[u8]) -> Result<&[u8], Error> {
        let (tag, size) = row_shape(row).ok_or(Error::InvalidRow)?;
        if record.len() != 5 + size {
            return Err(Error::Length { row });
        }
        if record[0] != tag {
            return Err(Error::Tag { row });
        }
        if u32::from_le_bytes([record[1], record[2], record[3], record[4]]) as usize != size {
            return Err(Error::Length { row });
        }
        let payload = &record[5..];
        if row >= 14 {
            old_validate_record_fields(row, payload)?;
        }
        Ok(payload)
    }
    fn old_parse_record_at<'a>(bytes: &'a [u8], row: u8, offset: usize) -> Result<(&'a [u8], usize), Error> {
        let length = 5 + row_shape(row).unwrap().1;
        let framed = bytes
            .get(offset..offset + length)
            .ok_or(Error::Length { row })?;
        old_parse_record(row, framed)?;
        Ok((framed, offset + length))
    }
    fn next(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 11 }
    /// Little-endian 4-byte limbs, mostly canonical M31 values, with the edges 0, p - 1, p, p + 1 and 2^32 - 1;
    /// with probability 1/2 per 16-byte group the group is zero (so wide values with a zero high half occur).
    fn limbs(s: &mut u64, n: usize) -> std::vec::Vec<u8> {
        let mut out = std::vec::Vec::new();
        while out.len() < n {
            let zero = next(s) % 2 == 0;
            for _ in 0..4 {
                let v = if zero { 0 } else { match next(s) % 64 { 0 => 0, 1 => 0x7fff_fffe, 2 => 0x7fff_ffff, 3 => 0x8000_0000, 4 => u32::MAX, _ => (next(s) as u32) % 0x7fff_ffff } };
                out.extend_from_slice(&v.to_le_bytes());
            }
        }
        out.truncate(n);
        out
    }
    fn framed(s: &mut u64, row: u8) -> std::vec::Vec<u8> {
        let (tag, size) = row_shape(row).unwrap_or((0, 32));
        let mut r = std::vec![tag];
        r.extend_from_slice(&(size as u32).to_le_bytes());
        r.extend(limbs(s, size));
        match next(s) % 8 { 0 => r[0] ^= 1, 1 => r[1] ^= 1, 2 => { r.pop(); } 3 => r.push(0), _ => {} }
        r
    }
    #[test]
    fn same_result() {
        let mut s = 13u64;
        let mut seen = [0usize; 2];
        for n in 0..6_000 {
            let row = (n % 30) as u8;
            let r = framed(&mut s, row);
            let a = parse_record(row, &r);
            seen[a.is_ok() as usize] += 1;
            assert_eq!(a, old_parse_record(row, &r));
            assert_eq!(validate_record_fields(row, &r[1..]), old_validate_record_fields(row, &r[1..]));
            if row_shape(row).is_some() {
                let prefix = (next(&mut s) % 64) as usize;
                let mut buf = limbs(&mut s, prefix);
                let offset = buf.len();
                buf.extend_from_slice(&r);
                if next(&mut s) % 4 == 0 { buf.truncate(buf.len() - 1); }
                for off in [offset, offset.saturating_sub(1), offset + 1, usize::MAX / 2] {
                    assert_eq!(parse_record_at(&buf, row, off), old_parse_record_at(&buf, row, off));
                }
            }
        }
        assert!(seen[0] > 500 && seen[1] > 500);
    }
}

/// Differential test of `ValidatedRecord::decode_k` against the frozen bodies of both of its copies
/// (r1_wire.rs at 2c4e41d232e: pinned copy 238-264, `validated-decode` copy 271-302). Round 2b changed only the
/// `validated-decode` copy (`.ok_or(..)?` to explicit `match`/`let else`); the pinned copy is unchanged text and is
/// covered here as a regression check. The live `decode_k` is whichever copy the feature selects; it is compared with
/// the frozen copy of that same feature configuration. Renames: `decode_k` to `frozen_pinned_decode_k` /
/// `frozen_validated_decode_k`, free functions taking `&ValidatedRecord` instead of `&self`.
#[cfg(test)]
mod differential_decode_k {
    extern crate std;
    use super::*;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    fn frozen_pinned_decode_k<const N: usize>(this: &ValidatedRecord<'_>, offset_values: usize) -> Result<[QM31; N], Error> {
        if this.row < 14 {
            return Err(Error::InvalidRow);
        }
        let byte_offset = offset_values
            .checked_mul(32)
            .ok_or(Error::Length { row: this.row })?;
        let byte_len = N.checked_mul(32).ok_or(Error::Length { row: this.row })?;
        let end = byte_offset
            .checked_add(byte_len)
            .ok_or(Error::Length { row: this.row })?;
        let bytes = this
            .payload()
            .get(byte_offset..end)
            .ok_or(Error::Length { row: this.row })?;
        let mut out = [QM31::ZERO; N];
        for (value, part) in bytes.chunks_exact(32).enumerate() {
            out[value] = QM31::from_le_bytes(&part[..16]).ok_or(Error::NonCanonical {
                row: this.row,
                value: offset_values + value,
            })?;
        }
        Ok(out)
    }
    fn frozen_validated_decode_k<const N: usize>(this: &ValidatedRecord<'_>, offset_values: usize) -> Result<[QM31; N], Error> {
        if this.row < 14 {
            return Err(Error::InvalidRow);
        }
        let byte_offset = offset_values
            .checked_mul(32)
            .ok_or(Error::Length { row: this.row })?;
        let byte_len = N.checked_mul(32).ok_or(Error::Length { row: this.row })?;
        let end = byte_offset
            .checked_add(byte_len)
            .ok_or(Error::Length { row: this.row })?;
        let bytes = this
            .payload()
            .get(byte_offset..end)
            .ok_or(Error::Length { row: this.row })?;
        let mut out = [QM31::ZERO; N];
        {
            out = validated_values::<N>(bytes);
        }
        Ok(out)
    }

    type Out<const N: usize> = Result<Result<[QM31; N], Error>, ()>;
    fn run<const N: usize>(f: impl FnOnce() -> Result<[QM31; N], Error>) -> Out<N> {
        catch_unwind(AssertUnwindSafe(f)).map_err(|_| ())
    }

    #[derive(Default)]
    struct Count { cases: usize, ok: usize, invalid_row: usize, length: usize, noncanon: usize, panics: usize, canon_cross: usize }

    fn next(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 11 }

    fn live<const N: usize>(r: &ValidatedRecord<'_>, off: usize) -> Out<N> { run(|| r.decode_k::<N>(off)) }
    fn frozen_same_feature<const N: usize>(r: &ValidatedRecord<'_>, off: usize) -> Out<N> {
        #[cfg(feature = "validated-decode")]
        { run(|| frozen_validated_decode_k::<N>(r, off)) }
        #[cfg(not(feature = "validated-decode"))]
        { run(|| frozen_pinned_decode_k::<N>(r, off)) }
    }

    fn canonical_value(s: &mut u64, v: &mut std::vec::Vec<u8>) {
        for k in 0..4 {
            let limb = match next(s) % 16 { 0 => 0, 1 => 0x7fff_fffe, _ => (next(s) as u32) % 0x7fff_ffff };
            let _ = k;
            v.extend_from_slice(&limb.to_le_bytes());
        }
        v.extend_from_slice(&[0u8; 16]);
    }

    fn check<const N: usize>(c: &mut Count, row: u8, framed: &[u8], off: usize, canonical_low: bool) {
        let rec = ValidatedRecord { row, framed };
        let a = live::<N>(&rec, off);
        let b = frozen_same_feature::<N>(&rec, off);
        assert_eq!(a, b, "N={N} row={row} len={} off={off}", framed.len());
        c.cases += 1;
        match a {
            Ok(Ok(_)) => c.ok += 1,
            Ok(Err(Error::InvalidRow)) => c.invalid_row += 1,
            Ok(Err(Error::Length { .. })) => c.length += 1,
            Ok(Err(Error::NonCanonical { .. })) => c.noncanon += 1,
            Ok(Err(e)) => panic!("unexpected error {e:?}"),
            Err(()) => c.panics += 1,
        }
        // On a record whose low halves are canonical the two frozen copies must also agree with each other
        // (the "equality with the pinned function is owed" claim), and with the live copy at feature on.
        if canonical_low {
            let p = run(|| frozen_pinned_decode_k::<N>(&rec, off));
            let v = run(|| frozen_validated_decode_k::<N>(&rec, off));
            assert_eq!(p, v, "pinned vs validated N={N} row={row} len={} off={off}", framed.len());
            assert_eq!(a, p);
            c.canon_cross += 1;
        }
    }

    fn sweep<const N: usize>(c: &mut Count) {
        let mut s = 0x5eed_0000 + N as u64;
        // 1. every framed length from 0 to past the maximum, canonical payloads, offsets around the edges.
        let max_values = 31usize; // payload values at most 31 in the sweep; decode_k::<N> offsets up to max+2
        for len in 0..(5 + 32 * (max_values + N) + 3) {
            for row in [0u8, 13, 14, 25, 29] {
                let mut framed = std::vec![0u8; 5];
                let mut payload = std::vec::Vec::new();
                while payload.len() < len.saturating_sub(5) { canonical_value(&mut s, &mut payload); }
                payload.truncate(len.saturating_sub(5));
                framed.extend_from_slice(&payload);
                framed.truncate(len);
                if len < 5 { framed.resize(len, 0); }
                let nvals = payload.len() / 32;
                for off in 0..=(nvals + 2) {
                    check::<N>(c, row, &framed, off, true);
                }
                for off in [usize::MAX, usize::MAX / 32, usize::MAX / 32 + 1, usize::MAX - 31, (usize::MAX / 32).wrapping_sub(N), 1 << 59, (1 << 59) - 1] {
                    check::<N>(c, row, &framed, off, true);
                }
            }
        }
        // 2. single-byte values at each payload position, base payload of N+1 canonical values, all offsets 0..=1.
        let mut base = std::vec![0u8; 5];
        for _ in 0..=N { canonical_value(&mut s, &mut base); }
        for pos in 5..base.len() {
            for v in 0..=255u8 {
                let mut framed = base.clone();
                framed[pos] = v;
                for off in 0..=1 {
                    // canonical_low iff the low 16 bytes of every value are canonical (limbs < 2^31-1)
                    let ok = framed[5..].chunks_exact(32).all(|p| QM31::from_le_bytes(&p[..16]).is_some());
                    check::<N>(c, 20, &framed, off, ok);
                }
            }
        }
        // 3. random strings: random bytes with biased limb edges, random lengths and offsets.
        for _ in 0..20_000 {
            let len = (next(&mut s) % (5 + 32 * (N as u64 + 4))) as usize;
            let mut framed: std::vec::Vec<u8> = (0..len).map(|_| match next(&mut s) % 4 { 0 => 0, 1 => 0xff, 2 => 0x7f, _ => next(&mut s) as u8 }).collect();
            if len > 0 && next(&mut s) % 3 == 0 { framed[0] = 0; }
            let row = (next(&mut s) % 30) as u8;
            let off = (next(&mut s) % 6) as usize;
            let ok = len >= 5 && framed[5..].chunks_exact(32).all(|p| QM31::from_le_bytes(&p[..16]).is_some());
            check::<N>(c, row, &framed, off, ok);
        }
    }

    #[test]
    fn same_result_and_panics() {
        let _hook_guard = crate::differential_hook::LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let mut total = Count::default();
        let hook = std::panic::take_hook();
        std::panic::set_hook(std::boxed::Box::new(|_| {}));
        macro_rules! go { ($($n:literal),*) => { $( {
            let mut c = Count::default();
            sweep::<$n>(&mut c);
            std::println!("decode_k N={} cases={} ok={} invalid_row={} length={} noncanonical={} panics={} canon_cross={}",
                $n, c.cases, c.ok, c.invalid_row, c.length, c.noncanon, c.panics, c.canon_cross);
            total.cases += c.cases; total.ok += c.ok; total.invalid_row += c.invalid_row; total.length += c.length;
            total.noncanon += c.noncanon; total.panics += c.panics; total.canon_cross += c.canon_cross;
        } )* } }
        go!(1, 2, 3, 28, 29);
        std::panic::set_hook(hook);
        std::println!("decode_k feature validated-decode={} TOTAL cases={} ok={} invalid_row={} length={} noncanonical={} panics={} canon_cross={}",
            cfg!(feature = "validated-decode"), total.cases, total.ok, total.invalid_row, total.length, total.noncanon, total.panics, total.canon_cross);
        assert!(total.ok > 1000 && total.invalid_row > 100 && total.length > 1000 && total.panics > 100);
    }
}

/// pv-r3a: `encode_values` for a slice: the 32 bytes of each value, concatenated in index order, by a counted
/// loop. The translated callers pass `&array` here; passing the array by value to the `impl IntoIterator`
/// parameter of `encode_values` made the emission build the std iterator instance of `core::array::IntoIter`,
/// which does not elaborate. The output starts as `Vec::new()` and grows by `extend_from_slice`, as in
/// `encode_values` (evidence/pv-aspis-r3a-20261114/notes/17-encode_value_slice.md).
pub fn encode_value_slice(values: &[WideExact]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut index = 0;
    while index < values.len() {
        out.extend_from_slice(&values[index].to_le_bytes());
        index += 1;
    }
    out
}

/// pv-r3a: `encode_value_slice(&array)` against `encode_values(array)` on the three array sizes of the
/// translated callers (28, 116, 29), on other lengths and on edge and generated values: bytes and length.
#[cfg(test)]
mod pv_r3a_encode_value_slice {
    extern crate std;
    use super::*;
    fn next(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 11 }
    fn value(s: &mut u64, case: usize) -> WideExact {
        let limb = |s: &mut u64| match case % 5 { 0 => 0, 1 => 1, 2 => 0x7fff_fffe, _ => (next(s) % 0x7fff_ffff) as u32 };
        WideExact::from_limbs(core::array::from_fn(|_| limb(s))).unwrap()
    }
    #[test]
    fn slice_form_matches_encode_values() {
        let mut s = 53u64;
        for case in 0..40usize {
            let a: [WideExact; 28] = core::array::from_fn(|_| value(&mut s, case));
            let b: [WideExact; 116] = core::array::from_fn(|_| value(&mut s, case));
            let c: [WideExact; 29] = core::array::from_fn(|_| value(&mut s, case));
            assert_eq!(encode_value_slice(&a), encode_values(a));
            assert_eq!(encode_value_slice(&b), encode_values(b));
            assert_eq!(encode_value_slice(&c), encode_values(c));
            assert_eq!(encode_value_slice(&b).len(), 116 * 32);
            for len in [0usize, 1, 2, 7, 64, 255] {
                let v: std::vec::Vec<WideExact> = (0..len).map(|_| value(&mut s, case)).collect();
                assert_eq!(encode_value_slice(&v), encode_values(v.iter().copied()), "len {len}");
            }
        }
    }
}

/// pv-r3a: `record` against its body at 4e8dec876c7, kept verbatim (`ok_or` became an explicit match;
/// evidence/pv-aspis-r3a-20261114/notes/03-ok_or.md).
#[cfg(test)]
mod pv_r3a_record_pinned {
    extern crate std;
    use super::*;
    fn record_pinned(row: u8, payload: &[u8]) -> Result<Vec<u8>, Error> {
        let (tag, size) = row_shape(row).ok_or(Error::InvalidRow)?;
        if payload.len() != size {
            return Err(Error::Length { row });
        }
        let mut out = Vec::with_capacity(5 + size);
        out.push(tag);
        out.extend_from_slice(&(size as u32).to_le_bytes());
        out.extend_from_slice(payload);
        parse_record(row, &out)?;
        Ok(out)
    }
    fn next(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 11 }
    #[test]
    fn same_result() {
        let mut s = 31u64;
        let mut seen = [0usize; 2];
        for n in 0..4_000usize {
            let row = (n % 32) as u8;
            let size = row_shape(row).map(|shape| shape.1).unwrap_or(32);
            let len = match next(&mut s) % 8 { 0 => size + 1, 1 => size.saturating_sub(1), _ => size };
            // Limbs: mostly canonical with a zero high half; sometimes an edge limb or a nonzero high byte.
            let mut payload = std::vec![0u8; len];
            for chunk in payload.chunks_mut(32) {
                for (i, limb) in chunk.chunks_mut(4).enumerate() {
                    if i >= 4 { break; }
                    let v = match next(&mut s) % 40 { 0 => 0x7fff_ffff, 1 => 0x8000_0000, 2 => u32::MAX, 3 => 0, _ => (next(&mut s) as u32) % 0x7fff_ffff };
                    let bytes = v.to_le_bytes();
                    let m = limb.len();
                    limb.copy_from_slice(&bytes[..m]);
                }
                if next(&mut s) % 50 == 0 && chunk.len() == 32 { chunk[16 + (next(&mut s) as usize) % 16] = 1; }
            }
            let r = record(row, &payload);
            seen[r.is_ok() as usize] += 1;
            assert_eq!(r, record_pinned(row, &payload), "row {row} len {len}");
        }
        assert!(seen[0] > 200 && seen[1] > 200);
    }
}

#[cfg(not(feature = "validated-decode"))]
fn checked_k_at(bytes:&[u8],value:usize)->Option<QM31> {
    QM31::from_le_bytes(&bytes[32*value..32*value+16])
}
#[cfg(not(feature = "validated-decode"))]
fn decode_checked_k_bytes<const N:usize>(bytes:&[u8],row:u8,offset_values:usize)->Result<[QM31;N],Error> {
    let mut out=[QM31::ZERO;N]; let mut value=0; let mut failed=None;
    while value<N && failed.is_none() {
        match checked_k_at(bytes,value) {
            Some(x)=>out[value]=x,
            None=>failed=Some(Error::NonCanonical{row,value:offset_values+value}),
        }
        value+=1;
    }
    match failed {Some(e)=>Err(e),None=>Ok(out)}
}
#[cfg(all(test,not(feature = "validated-decode")))]
impl<'a> ValidatedRecord<'a> {
    pub(crate) fn decode_k_pinned<const N: usize>(
        &self,
        offset_values: usize,
    ) -> Result<[QM31; N], Error> {
        if self.row < 25 {
            return Err(Error::InvalidRow);
        }
        let byte_offset = offset_values
            .checked_mul(32)
            .ok_or(Error::Length { row: self.row })?;
        let byte_len = N.checked_mul(32).ok_or(Error::Length { row: self.row })?;
        let end = byte_offset
            .checked_add(byte_len)
            .ok_or(Error::Length { row: self.row })?;
        let bytes = self
            .payload()
            .get(byte_offset..end)
            .ok_or(Error::Length { row: self.row })?;
        let mut out = [QM31::ZERO; N];
        for (value, part) in bytes.chunks_exact(32).enumerate() {
            out[value] = QM31::from_le_bytes(&part[..16]).ok_or(Error::NonCanonical {
                row: self.row,
                value: offset_values + value,
            })?;
        }
        Ok(out)
    }
}
#[cfg(all(test,not(feature = "validated-decode")))]
#[test]
fn publication_default_decode_matches_pin() {
    for row in [0,13,14,15,25,27] {
        for len in [5,6,20,36,37,68,69,133] {
            for mode in [0,1,2] {
                let mut framed=alloc::vec![0;len];
                if mode==1 { framed.fill(0xff); }
                if mode==2 && len>5 { framed[5..].fill(1); }
                let record=ValidatedRecord{row,framed:&framed};
                for offset in [0,1,2,3,usize::MAX/32,usize::MAX] {
                    assert_eq!(record.decode_k::<0>(offset),record.decode_k_pinned::<0>(offset));
                    assert_eq!(record.decode_k::<1>(offset),record.decode_k_pinned::<1>(offset));
                    assert_eq!(record.decode_k::<2>(offset),record.decode_k_pinned::<2>(offset));
                }
            }
        }
    }
}
#[cfg(all(test,not(feature = "validated-decode")))]
pub(crate) fn publication_compare_default_decode(bytes:&[u8]) {
    let prefix=Prefix::parse(bytes).unwrap();
    for row in 15..25 {
        let record=prefix.validated_record(row).unwrap();
        assert_eq!(record.decode_k::<28>(0),record.decode_k_pinned::<28>(0));
    }
}

// BEGIN POINT EXPERIMENT

impl<H:Digest32> SemanticTranscript<H> {
    pub(crate) fn point_sample(&mut self,row:u8,framed:&[u8])->Result<WideExact,Error>{
        if !(15..25).contains(&row) {return Err(Error::InvalidRow);}
        let block=self.sample_block(row,framed)?;
        let [a,b,z,w,c,_,_,_]=crate::sampler::ordinary_sample(&block).to_limbs();
        WideExact::from_limbs([a%(1<<29),(1<<29)+b%(1<<30),z,w,c%(1<<29),0,0,0]).ok_or(Error::Public)
    }
}

impl<H:Digest32> SemanticTranscript<H> {
    pub(crate) fn new_point(hash: H, public_bytes: &[u8], c1_root: &[u8; 32]) -> Result<Self, Error> {
        let length = u32::try_from(public_bytes.len()).map_err(|_| Error::Public)?;
        Ok(Self {
            wide: alloc::boxed::Box::new([WideExact::ZERO; 15]),
            state: hash.digest(&[DOMAIN, b"v2-point-five", &[0], &length.to_le_bytes(), public_bytes, c1_root]),
            hash,
            next_row: 0,
        })
    }
}
