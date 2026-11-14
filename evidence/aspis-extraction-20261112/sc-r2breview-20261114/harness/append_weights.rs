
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

    fn old_scalar_factor(f:&[K;4],p:&[E;4])->E {
        (0..4).fold(E::ZERO,|v,s|v.add(p[PERM[s]].mul_qm31(f[s]))).mul_m31(QUARTER)
    }
    fn old_factored_s2_libra_weights(ap0:&[E;4],ap1:&[E;4],extra:[K;2])->[E;4] {
    let mut weights=[E::ZERO;4];
    for side in 0..2 {
        let q0=K::ONE;
        let q1=q0.mul(extra[side]);
        let q2=q1.mul(extra[side]);
        let q3=q2.mul(extra[side]);
        let _q4=q3.mul(extra[side]);
        let q=[q0,q1,q2,q3];
        let q4=q[2].square();let q8=q4.square();let q12=q8.mul(q4);let q16=q8.square();
        let low=Weights::scalar_factor(&q,ap0);
        let high_powers=[K::ONE,q4,q8,q12];
        let term0=ap1[PERM[0]].mul_qm31(high_powers[0]).mul_m31(QUARTER);
        let term1=ap1[PERM[1]].mul_qm31(high_powers[1]).mul_m31(QUARTER);
        let term2=ap1[PERM[2]].mul_qm31(high_powers[2]).mul_m31(QUARTER);
        let term3=ap1[PERM[3]].mul_qm31(high_powers[3]).mul_m31(QUARTER);
        let terms=[term0,term1,term2,term3];
        let first2=terms[0].add(terms[1]);let first3=first2.add(terms[2]);let all=first3.add(terms[3]);
        if side==0 {
            weights[0]=low.mul(all);
            weights[1]=low.mul(first3).mul_qm31(q16);
        } else {
            weights[1]=weights[1].add(low.mul(ap1[PERM[3]].mul_m31(QUARTER)));
            weights[2]=low.mul(all).mul_qm31(q4);
            weights[3]=low.mul(first2).mul_qm31(q16.mul(q4));
        }
    }
    weights
}
    fn kq(s: &mut u64) -> K { let mut b = [0u8; 16]; for k in 0..4 { b[4*k..4*k+4].copy_from_slice(&limb(s).min(0x7fff_fffe).to_le_bytes()); } K::from_le_bytes(&b).unwrap() }
    fn eq(s: &mut u64) -> E { let mut b = [0u8; 32]; for k in 0..4 { b[4*k..4*k+4].copy_from_slice(&limb(s).min(0x7fff_fffe).to_le_bytes()); } E::from_le_bytes(&b).unwrap() }
    #[test]
    fn scalar_factor_and_libra_same() {
        let mut s = 59u64;
        for _ in 0..4000 {
            let f = [kq(&mut s), kq(&mut s), kq(&mut s), kq(&mut s)];
            let p = [eq(&mut s), eq(&mut s), eq(&mut s), eq(&mut s)];
            assert_eq!(Weights::scalar_factor(&f, &p), old_scalar_factor(&f, &p));
            let p1 = [eq(&mut s), eq(&mut s), eq(&mut s), eq(&mut s)];
            let extra = [kq(&mut s), kq(&mut s)];
            assert_eq!(factored_s2_libra_weights(&p, &p1, extra), old_factored_s2_libra_weights(&p, &p1, extra));
        }
    }
}
