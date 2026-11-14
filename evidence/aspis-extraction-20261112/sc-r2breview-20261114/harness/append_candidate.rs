
#[cfg(test)]
mod r2b_review_extra {
    use super::*;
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

    fn old_parse_shape(proof: &[u8]) -> Result<Variant, Error> {
    if proof.len() != compact::PROOF_BYTES
        || &proof[..8] != compact::MAGIC
        || proof[8] != Variant::S2.tag()
        || proof[9..16].iter().any(|&x| x != 0)
    {
        return Err(Error::Parse);
    }
    Ok(Variant::S2)
}
    fn old_wide_view<'a>(proof: &'a [u8], semantic: &'a [u8], y1: &'a [u8]) -> Result<View<'a>, Error> {
    Ok(View {
        variant: Variant::S2,
        semantic,
        y1,
        inactive: E::from_le_bytes(&proof[compact::OFF_INACTIVE..compact::OFF_ROUND0]).ok_or(Error::Parse)?,
        round0: &proof[compact::OFF_ROUND0..compact::OFF_FOLDED_ROOT],
        folded_root: Some(proof[compact::OFF_FOLDED_ROOT..compact::OFF_ROUND1].try_into().unwrap()),
        round1: &proof[compact::OFF_ROUND1..compact::OFF_FINAL],
        final_message: &proof[compact::OFF_FINAL..compact::OFF_OPENINGS],
        query_bytes: NO_QUERY_BYTES,
    })
}
    #[test]
    fn parse_shape_and_wide_view_same() {
        let mut s = 41u64;
        let mut base = std::vec![0u8; compact::PROOF_BYTES];
        base[..8].copy_from_slice(compact::MAGIC);
        base[8] = Variant::S2.tag();
        let mut ok = 0;
        // every single-byte change in the first 20 bytes, every length class, both polarities
        for pos in 0..20 { for v in [0u8, 1, 2, 0x80, 0xff] {
            let mut p = base.clone(); p[pos] = v;
            let r = parse_shape(&p); if r.is_ok() { ok += 1; }
            assert_eq!(r, old_parse_shape(&p), "{pos} {v}");
        } }
        assert!(ok > 0);
        for len in [0usize, 1, 7, 8, 9, 15, 16, 17, compact::PROOF_BYTES - 1, compact::PROOF_BYTES + 1] {
            let p = base.get(..len.min(base.len())).map(|x| x.to_vec()).unwrap_or_default();
            let mut q = p.clone(); while q.len() < len { q.push(0); }
            assert_eq!(run(|| parse_shape(&q)), run(|| old_parse_shape(&q)), "len {len}");
        }
        for k in 0..4000 {
            let mut p = bytes(&mut s, compact::PROOF_BYTES);
            p[..8].copy_from_slice(compact::MAGIC); p[8] = Variant::S2.tag();
            if k % 2 == 0 { for x in &mut p[9..16] { *x = 0; } }
            if k % 5 == 0 { p[9 + (k % 7)] = 0; }
            assert_eq!(parse_shape(&p), old_parse_shape(&p));
        }
        // wide_view: full-length proofs with canonical / noncanonical inactive field, and every short length class
        let mut seen = [0usize; 2];
        for k in 0..6000 {
            let n = match k % 6 { 0 => compact::PROOF_BYTES, 1 => compact::OFF_INACTIVE, 2 => compact::OFF_ROUND0, 3 => compact::OFF_FOLDED_ROOT, 4 => compact::OFF_OPENINGS - 1, _ => compact::OFF_OPENINGS + 5 };
            let mut p = bytes(&mut s, n);
            if k % 2 == 0 && n >= compact::OFF_ROUND0 { for x in p[compact::OFF_INACTIVE + 3..compact::OFF_ROUND0].iter_mut().step_by(4) { *x &= 0x3f; } }
            let a = run(|| wide_view(&p, &[], &[]).map(|v| (v.inactive, v.round0.to_vec(), v.folded_root.copied(), v.round1.to_vec(), v.final_message.to_vec(), v.query_bytes.len())));
            let b = run(|| old_wide_view(&p, &[], &[]).map(|v| (v.inactive, v.round0.to_vec(), v.folded_root.copied(), v.round1.to_vec(), v.final_message.to_vec(), v.query_bytes.len())));
            if let Ok(r) = &a { seen[r.is_ok() as usize] += 1; }
            assert_eq!(a, b, "k {k} n {n}");
        }
        assert!(seen[0] > 50 && seen[1] > 50, "{seen:?}");
    }
}
