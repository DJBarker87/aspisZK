"""Replace the seven terminal K draws by E draws on the mixed V2 scratch tree."""
from pathlib import Path
import hashlib

root = Path('crates/aspis-r1-cost-probe/src')
def original(name, digest):
    path = Path('clean') / name
    assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
    return path.read_text()

s = original('weights.rs','eb6880bceada77efb890976997394109c43e7b818c9bda4f64ee6c5b47caaf28')
i = s.index('    fn row_product(')
j = s.index('/// FUTURE-VERSION EXPERIMENT',i)
part = s[i:j].replace('K;', 'E;').replace('K::','E::').replace('Result<K,','Result<E,')
part = part.replace('factors:&[E;4]', 'factors:&[K;4]').replace('mul_qm31(product)','mul(product)')
part = part.replace('::EbyKDot','::EbyEDot').replace('::KbyKDot','::EbyKDot')
(root/'weights.rs').write_text(s[:i]+part+s[j:])

s = original('one_tx.rs','59be8075b51972d1a4188088632bcc92fdfec10dbf185974dadd38d14d3e0040')
# Disjoint labels. The original 33..39 fit the same hash frame.
s = s.replace('ROW_CLAIMS: u8 = 33;', 'ROW_CLAIMS: u8 = 49;').replace('ROW_ROUND: u8 = 34;', 'ROW_ROUND: u8 = 50;')
s = s.replace('t.scalar_k(ROW_CLAIMS, &claims_bytes(claim, rhs2))','t.scalar(ROW_CLAIMS, &claims_bytes(claim, rhs2), false)')
s = s.replace('t.scalar_k(ROW_ROUND + b as u8, bytes)','t.scalar(ROW_ROUND + b as u8, bytes, false)')
s = s.replace('t.scalar_k(ROW_ROUND + b as u8, &out[64 * b..64 * b + 64])','t.scalar(ROW_ROUND + b as u8, &out[64 * b..64 * b + 64], false)')
s = s.replace('E::from_qm31(query[j].mul(lambda))','lambda.mul_qm31(query[j])')
s = s.replace('rhs2.mul_qm31(lambda)','rhs2.mul(lambda)').replace('E::from_qm31(q_at.mul(lambda))','q_at.mul(lambda)')
i = s.index('fn final_rounds<')
j = s.index('fn query_weight_mle_pairs(',i)
part = s[i:j].replace('[K;', '[E;').replace('K::', 'E::').replace('Result<K,','Result<E,')
part = part.replace('EbyKDot::new()', 'crate::fast_pairing::EbyEDot::new()').replace('KbyKDot::new()', 'EbyKDot::new()')
part = part.replace('.mul_qm31(r[b])','.mul(r[b])').replace('power = E::ONE','power = K::ONE').replace('dot.push(power, product)','dot.push(product, power)')
s = s[:i]+part+s[j:]
i = s.index('fn query_weight_mle_pairs(')
j = s.index('\n}',i)
part = s[i:j].replace('r: &[K; 6]) -> Result<K,', 'r: &[E; 6]) -> Result<E,')
part = part.replace('let pairs: [[[u64; 4]; 3]; 3] = core::array::from_fn(|q| [limbs(r[2 * q]), limbs(r[2 * q + 1]), limbs(r[2 * q].mul(r[2 * q + 1]))]);','''let pairs: [[[u64; 4]; 6]; 3] = core::array::from_fn(|q| {
        let a = r[2*q]; let b = r[2*q+1]; let ab = a.mul(b);
        [limbs(a.c0()), limbs(b.c0()), limbs(ab.c0()), limbs(a.c1()), limbs(b.c1()), limbs(ab.c1())]
    });''')
part = part.replace('KbyKDot::new()', 'EbyKDot::new()').replace('product = K::ONE','product = E::ONE')
part = part.replace('[l0, l1, l01]', '[l0, l1, l01, h0, h1, h01]').replace('let factor = k_of([','let lo = k_of([')
part = part.replace('            product = if', '''            let hi = k_of(core::array::from_fn(|k| h0[k]*x0 + h1[k]*x1 + h01[k]*x01));
            let factor = E::new(lo,hi);
            product = if''').replace('dot.push(power, product)','dot.push(product, power)')
s = s[:i]+part+s[j:]
i = s.index('fn final_sumcheck_rounds<')
s = s[:i]+s[i:].replace('.mul_qm31(r)))','.mul(r)))')
assert 'scalar_k(ROW_' not in s
(root/'one_tx.rs').write_text(s)
# The 2 KiB equality table crossed the sBPF frame limit when returned by value.
s = s.replace('let (eq, digits) = equality_tables(&r);','''let (eq_buf, digits) = equality_tables(&r)?;
    let eq: &[E; 64] = eq_buf.as_slice().try_into().map_err(|_| Error::Allocation)?;''', 1)
s = s.replace('fn equality_tables(r: &[E; 6]) -> ([E; 64], [[E; 4]; 3]) {','fn equality_tables(r: &[E; 6]) -> Result<(Vec<E>, [[E; 4]; 3]), Error> {')
s = s.replace('let mut eq = [E::ZERO; 64];','let mut eq = aspis_core::r0::heap::filled(64, E::ZERO).map_err(|_| Error::Allocation)?;',1)
s = s.replace('    (eq, digits)\n}', '    Ok((eq, digits))\n}',1)
(root/'one_tx.rs').write_text(s)
