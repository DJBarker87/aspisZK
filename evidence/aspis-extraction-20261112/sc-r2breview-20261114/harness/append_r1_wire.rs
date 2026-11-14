
#[cfg(all(test, feature = "validated-decode"))]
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

    impl<'a> ValidatedRecord<'a> {
        fn old_decode_k<const N: usize>(
        &self,
        offset_values: usize,
    ) -> Result<[QM31; N], Error> {
        if self.row < 14 {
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
        // FUTURE-VERSION EXPERIMENT E3: the token was issued by `Prefix::parse`
        // over these same immutable bytes, which already checked every limb
        // canonical and the high half zero; load the four limbs directly.
        {
            out = validated_values::<N>(bytes);
        }
        Ok(out)
    }
    }
    #[test]
    fn decode_k_same() {
        let mut s = 67u64;
        for k in 0..6000 {
            let row = [13u8, 14, 15, 20, 29, 0][k % 6];
            let len = 32 * (next(&mut s) % 6) as usize;
            let framed = { let mut f = std::vec![0u8; 5]; f.extend(bytes(&mut s, len)); f };
            let rec = ValidatedRecord { row, framed: &framed };
            let offs = [0usize, 1, 2, 3, 5, usize::MAX, usize::MAX / 32, usize::MAX / 32 + 1, usize::MAX / 32 - 1, (usize::MAX >> 5) + 2, 1 << 59, 1 << 58];
            for off in offs {
                assert_eq!(run(|| rec.decode_k::<1>(off)), run(|| rec.old_decode_k::<1>(off)), "n1 {row} {len} {off}");
                assert_eq!(run(|| rec.decode_k::<2>(off)), run(|| rec.old_decode_k::<2>(off)), "n2 {row} {len} {off}");
                assert_eq!(run(|| rec.decode_k::<4>(off)), run(|| rec.old_decode_k::<4>(off)), "n4 {row} {len} {off}");
            }
        }
    }
}
