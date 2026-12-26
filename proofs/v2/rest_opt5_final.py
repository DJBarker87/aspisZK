"""Protocol-preserving overlay 5: direct E::mul in final_message_at and 5-limb dot in query_weight_mle_pairs.

1. In crates/aspis-r1-cost-probe/src/one_tx.rs (final_message_at):
   - Replace 64-term EbyEDot (4 Q::Dot = 40,539 CU) with an out-of-line direct
     E::mul + E::add loop (which also beats inline DenseDot by 3,916 CU on SBF v3).
2. In crates/aspis-r1-cost-probe/src/one_tx.rs (query_weight_mle_pairs):
   - When powers = Some(v), exploit the 5-limb structure of wide_batch weights
     w[i] = (c0 in K, c1.c0.a in M31) via EbyKDot::push_lean + 8-limb scalar
     accumulator (exact join_parts), falling back to DenseDot if any higher
     limb is nonzero.
"""
from pathlib import Path

p = Path('crates/aspis-r1-cost-probe/src/one_tx.rs')
s = p.read_text()

old_fma = '''#[inline(always)]
fn final_message_at(final_message: &[u8], eq: &[E; 64]) -> Result<E, Error> {
    let mut f_dot = crate::fast_pairing::EbyEDot::new();
    for j in 0..64 {
        match f_dot.push(field(final_message, j), eq[j]) { Ok(()) => {}, Err(_) => return Err(Error::Parse) }
    }
    Ok(f_dot.finish())
}'''

new_fma = '''#[inline(never)]
fn final_message_at(final_message: &[u8], eq: &[E; 64]) -> Result<E, Error> {
    let mut acc = E::ZERO;
    for j in 0..64 {
        acc = acc.add(field(final_message, j).mul(eq[j]));
    }
    Ok(acc)
}'''

assert s.count(old_fma) == 1
s = s.replace(old_fma, new_fma, 1)

old_qwm = '''    let mut dot = crate::fast_pairing::EbyEDot::new();
    let mut power = K::ONE;
    for i in 0..QUERIES {
        let z = geometry.line_z[i - geometry.start];
        let mut node = z.mul(z).double().sub(M31::ONE);
        let mut product = E::ONE;
        for q in 0..3 {
            let a0 = node.sub(M31::ONE);
            node = node.mul(node).double().sub(M31::ONE);
            let a1 = node.sub(M31::ONE);
            if q < 2 {
                node = node.mul(node).double().sub(M31::ONE);
            }
            let (x0, x1, x01) = (u64::from(a0.0), u64::from(a1.0), u64::from(a0.mul(a1).0));
            let [l0, l1, l01, h0, h1, h01] = &pairs[q];
            let lo = k_of([
                1 + l0[0] * x0 + l1[0] * x1 + l01[0] * x01,
                l0[1] * x0 + l1[1] * x1 + l01[1] * x01,
                l0[2] * x0 + l1[2] * x1 + l01[2] * x01,
                l0[3] * x0 + l1[3] * x1 + l01[3] * x01,
            ]);
            let hi = k_of(core::array::from_fn(|k| h0[k]*x0 + h1[k]*x1 + h01[k]*x01));
            let factor = E::new(lo,hi);
            product = if q == 0 { factor } else { product.mul(factor) };
        }
        dot.push(product, if let Some(v)=powers { v[i] } else { E::from_qm31(power) }).map_err(|_| Error::Parse)?;
        if powers.is_none() { power = power.mul(p.rho); }
    }
    Ok(dot.finish())'''

new_qwm = '''    let mut lo_dot = crate::fast_pairing::EbyKDot::new();
    let mut hi_acc = [0u64; 8];
    let mut dense = [0u64; 8];
    let mut has_dense = false;
    let mut power = K::ONE;
    for i in 0..QUERIES {
        let z = geometry.line_z[i - geometry.start];
        let mut node = z.mul(z).double().sub(M31::ONE);
        let mut product = E::ONE;
        for q in 0..3 {
            let a0 = node.sub(M31::ONE);
            node = node.mul(node).double().sub(M31::ONE);
            let a1 = node.sub(M31::ONE);
            if q < 2 {
                node = node.mul(node).double().sub(M31::ONE);
            }
            let (x0, x1, x01) = (u64::from(a0.0), u64::from(a1.0), u64::from(a0.mul(a1).0));
            let [l0, l1, l01, h0, h1, h01] = &pairs[q];
            let lo = k_of([
                1 + l0[0] * x0 + l1[0] * x1 + l01[0] * x01,
                l0[1] * x0 + l1[1] * x1 + l01[1] * x01,
                l0[2] * x0 + l1[2] * x1 + l01[2] * x01,
                l0[3] * x0 + l1[3] * x1 + l01[3] * x01,
            ]);
            let hi = k_of(core::array::from_fn(|k| h0[k]*x0 + h1[k]*x1 + h01[k]*x01));
            let factor = E::new(lo,hi);
            product = if q == 0 { factor } else { product.mul(factor) };
        }
        if let Some(v) = powers {
            let w = v[i];
            let h = w.c1();
            if h.c0.b == M31::ZERO && h.c1 == aspis_core::field::CM31::ZERO {
                lo_dot.push_lean(product, w.c0());
                let s = u64::from(h.c0.a.0);
                let pl = product.to_limbs();
                for k in 0..8 { hi_acc[k] += u64::from(pl[k]) * s; }
                if i % 3 == 2 {
                    for x in &mut hi_acc { *x = (*x & P64) + (*x >> 31); }
                }
            } else {
                has_dense = true;
                let z = product.opening2_product_folds(w);
                for k in 0..8 { dense[k] += z[k]; }
            }
        } else {
            lo_dot.push_lean(product, power);
            power = power.mul(p.rho);
        }
    }
    let hi_e = E::from_limbs(hi_acc.map(|x| M31::reduce_u64(x).0)).ok_or(Error::Parse)?;
    let mut out = join_parts(lo_dot.finish(), hi_e);
    if has_dense {
        let extra = E::from_limbs(dense.map(|x| M31::reduce_u64(x).0)).ok_or(Error::Parse)?;
        out = out.add(extra);
    }
    Ok(out)'''

assert s.count(old_qwm) == 1
s = s.replace(old_qwm, new_qwm, 1)
p.write_text(s)
print('Applied rest_opt5_final.py cleanly.')
