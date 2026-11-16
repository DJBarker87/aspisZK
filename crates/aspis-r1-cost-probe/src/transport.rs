//! UNPROVED COST PROBE. S uses the D18 digit permutation; D uses retained D13.
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub enum Variant { S1, S2, D }
pub const TAU: [usize; 5] = [3, 4, 2, 0, 1];
impl Variant {
    pub fn tag(self) -> u8 { match self { Self::S1=>1,Self::S2=>2,Self::D=>3 } }
    pub fn from_tag(tag:u8) -> Option<Self> { match tag {1=>Some(Self::S1),2=>Some(Self::S2),3=>Some(Self::D),_=>None} }
    pub fn folds(self) -> usize { if self == Self::S1 { 1 } else { 2 } }
    pub fn final_len(self) -> usize { 1024 >> ((2*self.folds()) as u32) }
    pub fn row(self, j:usize) -> usize {
        if self == Self::D { return aspis_core::r0::transport::COEFFICIENT_TO_ROW[j] as usize; }
        let mut out=0;
        for d in 0..5 { out |= ((j>>((2*d) as u32))&3) << ((2*TAU[d]) as u32); }
        out
    }
    pub fn coefficients<T:Copy>(self, rows: &[T;1024]) -> [T;1024] {
        core::array::from_fn(|j|rows[self.row(j)])
    }
    pub fn rows<T:Copy>(self, coefficients: &[T;1024]) -> [T;1024] {
        let mut out=*coefficients;
        for j in 0..1024 { out[self.row(j)]=coefficients[j]; }
        out
    }
}

/// Differential test of `Variant::final_len` (round 2a: shift amount `(2*self.folds()) as u32`) against its frozen body.
/// Frozen source: commit bbda463e20c, crates/aspis-r1-cost-probe/src/transport.rs, lines 9-9, kept verbatim; adapted only by `#[inline(never)]` (so the two bodies cannot be merged), by its name, by dropping `pub`, and by `self` -> `this: Variant` (a free function).
#[cfg(test)]
mod differential_final_len {
    extern crate std;
    use super::*;

        #[inline(never)]
    fn frozen_final_len(this: Variant) -> usize { 1024 >> (2*this.folds()) }

    #[test]
    fn same_length_as_frozen_body_for_every_variant() {
        let mut cases = 0usize;
        for v in [Variant::S1, Variant::S2, Variant::D] {
            assert_eq!(v.final_len(), frozen_final_len(v), "{v:?}");
            cases += 1;
        }
        // the shift amounts the function can receive are 2 * folds, folds in {1, 2}
        assert_eq!((Variant::S1.final_len(), Variant::S2.final_len(), Variant::D.final_len()), (256, 64, 64));
        // every tag value that decodes, and every one that does not, reaches the same variants
        for tag in 0..=255u8 {
            if let Some(v) = Variant::from_tag(tag) {
                assert_eq!(v.final_len(), frozen_final_len(v));
                cases += 1;
            }
        }
        assert_eq!(cases, 6);
        std::println!("differential_final_len: {cases} cases (all equal)");
    }
}

/// pv-r3a: `Variant::row` against its body at 4e8dec876c7, kept verbatim (the two shift amounts were `usize` and are cast to `u32` in `row`;
/// evidence/pv-aspis-r3a-20261114/notes/07-shift-amounts.md). Every `j` below 1024, the three variants.
#[cfg(test)]
mod pv_r3a_row_pinned {
    use super::*;
    /// The two shift amounts of `row` are `2*d` with `d < 5` and `2*TAU[d]`: at most 8, so the casts to `u32`
    /// in `row` (round 2's line, kept for ELF identity of the verifier) lose nothing.
    #[test]
    fn row_shift_amounts_are_at_most_eight() {
        for d in 0..5 { assert!(2 * d <= 8 && 2 * TAU[d] <= 8); }
    }
    fn row_pinned(v:Variant, j:usize) -> usize {
        if v == Variant::D { return aspis_core::r0::transport::COEFFICIENT_TO_ROW[j] as usize; }
        let mut out=0;
        for d in 0..5 { out |= ((j>>(2*d))&3) << (2*TAU[d]); }
        out
    }
    #[test]
    fn row_matches_pinned() {
        for v in [Variant::S1,Variant::S2,Variant::D] {
            for j in 0..1024 { assert_eq!(v.row(j),row_pinned(v,j)); }
        }
        // Outside the table the D variant panics in both; S1/S2 are defined for every `j`.
        for j in [1024usize,1025,4095,1<<20,usize::MAX] {
            assert_eq!(Variant::S1.row(j),row_pinned(Variant::S1,j));
            assert_eq!(Variant::S2.row(j),row_pinned(Variant::S2,j));
        }
    }
}
