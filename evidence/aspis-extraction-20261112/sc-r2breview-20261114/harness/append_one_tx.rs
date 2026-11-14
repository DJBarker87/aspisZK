
#[cfg(test)]
mod r2b_review_extra {
    use super::*;
    use sha2::{Digest, Sha256};
    extern crate std;
    fn run<T>(f: impl FnOnce() -> T) -> Result<T, std::string::String> {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).map_err(|e| {
            if let Some(s) = e.downcast_ref::<std::string::String>() { s.clone() } else if let Some(s) = e.downcast_ref::<&str>() { std::string::String::from(*s) } else { std::string::String::from("?") }
        })
    }
    fn next(s: &mut u64) -> u64 { *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407); *s >> 11 }
    fn limb(s: &mut u64) -> u32 { match next(s) % 24 { 0 => 0, 1 => 0x7fff_fffe, 2 => 0x7fff_ffff, 3 => 0x8000_0000, 4 => u32::MAX, _ => (next(s) as u32) % 0x7fff_ffff } }
    fn bytes(s: &mut u64, n: usize) -> std::vec::Vec<u8> {
        let mut o = std::vec::Vec::new();
        while o.len() < n { let z = next(s) % 3 == 0; for _ in 0..4 { let v = if z { 0 } else { limb(s) }; o.extend_from_slice(&v.to_le_bytes()); } }
        o.truncate(n); o
    }

    #[derive(Clone, Copy)]
    struct Sha;
    impl Digest32 for Sha { fn digest(&self, parts: &[&[u8]]) -> [u8; 32] { let mut d = Sha256::new(); for p in parts { d.update(p); } d.finalize().into() } }
    fn old_relation_view(proof: &[u8]) -> Result<View<'_>, Error> {
    let inactive = E::from_le_bytes(&proof[compact::OFF_INACTIVE..compact::OFF_ROUND0]).ok_or(Error::Parse)?;
    Ok(View {
        variant: Variant::S2,
        semantic: NO_BYTES,
        y1: NO_BYTES,
        inactive,
        round0: &proof[compact::OFF_ROUND0..compact::OFF_FOLDED_ROOT],
        folded_root: None,
        round1: &proof[compact::OFF_ROUND1..compact::OFF_FINAL],
        final_message: &proof[compact::OFF_FINAL..compact::OFF_OPENINGS],
        query_bytes: NO_BYTES,
    })
}
    fn old_final_rounds<H: Digest32>(t: &mut Transcript<H>, certificate: &[u8], start: E) -> Result<(E, [K; 6]), Error> {
    let mut current = start;
    let mut r = [K::ZERO; 6];
    for b in 0..6 {
        let bytes = &certificate[64 * b..64 * b + 64];
        let c0 = E::from_le_bytes(&bytes[..32]).ok_or(Error::Parse)?;
        let c2 = E::from_le_bytes(&bytes[32..]).ok_or(Error::Parse)?;
        r[b] = t.scalar_k(ROW_ROUND + b as u8, bytes);
        // s(0) + s(1) = 2 c0 + c1 + c2 is the running claim.
        let c1 = current.sub(c0).sub(c0).sub(c2);
        current = c0.add(c1.add(c2.mul_qm31(r[b])).mul_qm31(r[b]));
    }
    Ok((current, r))
}
    fn old_parse_packed_shape(proof: &[u8]) -> Result<(), Error> {
    if proof.len() != format::PROOF_BYTES
        || &proof[..8] != format::MAGIC
        || proof[8] != Variant::S2.tag()
        || proof[9..16].iter().any(|&x| x != 0)
    {
        return Err(Error::Parse);
    }
    Ok(())
}
    #[test]
    fn relation_view_same() {
        let mut s = 43u64;
        let mut seen = [0usize; 2];
        for k in 0..6000 {
            let n = match k % 6 { 0 => compact::OFF_OPENINGS, 1 => compact::OFF_INACTIVE, 2 => compact::OFF_ROUND0, 3 => compact::OFF_ROUND1, 4 => compact::OFF_OPENINGS - 1, _ => compact::OFF_OPENINGS + 9 };
            let mut p = bytes(&mut s, n);
            if k % 2 == 0 && n >= compact::OFF_ROUND0 { for x in p[compact::OFF_INACTIVE + 3..compact::OFF_ROUND0].iter_mut().step_by(4) { *x &= 0x3f; } }
            let f = |r: Result<View<'_>, Error>| r.map(|v| (v.inactive, v.round0.to_vec(), v.folded_root.is_none(), v.round1.to_vec(), v.final_message.to_vec(), v.semantic.len(), v.y1.len()));
            let a = run(|| f(relation_view(&p)));
            let b = run(|| f(old_relation_view(&p)));
            if let Ok(r) = &a { seen[r.is_ok() as usize] += 1; }
            assert_eq!(a, b, "k {k} n {n}");
        }
        assert!(seen[0] > 50 && seen[1] > 50, "{seen:?}");
    }
    #[test]
    fn final_rounds_same() {
        let mut s = 47u64;
        let mut seen = [0usize; 2];
        for k in 0..6000 {
            let n = match k % 5 { 0 => 384, 1 => 383, 2 => 64, 3 => 0, _ => 385 };
            let mut cert = bytes(&mut s, n);
            if k % 2 == 0 { for x in cert.iter_mut().skip(3).step_by(4) { *x &= 0x3f; } }
            if k % 7 == 0 && n == 384 { let which = (next(&mut s) % 12) as usize; for x in &mut cert[32 * which + 16..32 * which + 32] { *x = 0; } }
            let start = E::from_le_bytes(&{ let mut b = bytes(&mut s, 32); for x in b.iter_mut().skip(3).step_by(4) { *x &= 0x3f; } b }).unwrap_or(E::ZERO);
            let mut t1 = Transcript::new(Sha, [7u8; 32], Variant::S2);
            let mut t2 = Transcript::new(Sha, [7u8; 32], Variant::S2);
            let a = run(|| final_rounds(&mut t1, &cert, start));
            let b = run(|| old_final_rounds(&mut t2, &cert, start));
            if let Ok(r) = &a { seen[r.is_ok() as usize] += 1; }
            assert_eq!(a, b, "k {k} n {n}");
            // the transcript must be in the same state afterwards (a rejected round must not have absorbed more)
            if a.is_ok() { assert_eq!(t1.scalar_k(1, b"probe"), t2.scalar_k(1, b"probe")); }
        }
        assert!(seen[0] > 50 && seen[1] > 50, "{seen:?}");
    }
    #[test]
    fn parse_packed_shape_same() {
        let mut s = 53u64;
        let mut base = std::vec![0u8; format::PROOF_BYTES];
        base[..8].copy_from_slice(format::MAGIC);
        base[8] = Variant::S2.tag();
        for pos in 0..20 { for v in [0u8, 1, 0xff] { let mut p = base.clone(); p[pos] = v; assert_eq!(parse_packed_shape(&p), old_parse_packed_shape(&p)); } }
        for len in [0usize, 1, 8, 9, 15, 16, format::PROOF_BYTES - 1, format::PROOF_BYTES + 1] {
            let q = std::vec![0u8; len];
            assert_eq!(run(|| parse_packed_shape(&q)), run(|| old_parse_packed_shape(&q)), "len {len}");
        }
        for _ in 0..2000 { let mut p = base.clone(); let i = 9 + (next(&mut s) % 7) as usize; p[i] = (next(&mut s) % 3) as u8; assert_eq!(parse_packed_shape(&p), old_parse_packed_shape(&p)); }
    }
}
