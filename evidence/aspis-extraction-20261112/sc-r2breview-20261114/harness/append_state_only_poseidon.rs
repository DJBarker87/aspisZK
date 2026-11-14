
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

    #[test]
    fn full_low_internal_low_same() {
        let mut s = 61u64;
        for _ in 0..5000 {
            let mut local = [QM31::ZERO; STATE_ONLY_POSEIDON_BLOCK_ROWS];
            for x in local.iter_mut() { let mut b = [0u8; 16]; for k in 0..4 { b[4*k..4*k+4].copy_from_slice(&limb(&mut s).min(0x7fff_fffe).to_le_bytes()); } *x = QM31::from_le_bytes(&b).unwrap(); }
            let full_old = [1usize, 9, 10].into_iter().fold(QM31::ZERO, |sum, row| sum.add(local[row]));
            let internal_old = (2usize..=8).fold(QM31::ZERO, |sum, row| sum.add(local[row]));
            let full_new = QM31::ZERO.add(local[1]).add(local[9]).add(local[10]);
            let internal_new = QM31::ZERO.add(local[2]).add(local[3]).add(local[4]).add(local[5]).add(local[6]).add(local[7]).add(local[8]);
            assert_eq!(full_old, full_new);
            assert_eq!(internal_old, internal_new);
        }
    }
}
