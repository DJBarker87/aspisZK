"""Extend terminal constraints to E-valued points and openings in a prepared copy tree."""
from pathlib import Path
root=Path('crates/aspis-statement/src')
pool=root/'pool_v1'
def generate(name,s):
    (pool/(name+'.rs')).write_text('#![allow(dead_code,unused_imports)]\n'+s)
p=pool/'mod.rs'
if 'mod point_field;' not in p.read_text():
    with p.open('a') as f:
        for name in ['point_field','point_poseidon','point_copy','point_terminal']:
            f.write('\n#[cfg(feature="r0")] pub mod '+name+';\n')
generate('point_field','''
pub use aspis_core::field::{M31,CM31,QM31 as K,WideExact as QM31};
pub type PreparedQm31Multiplier = Prepared;
#[derive(Clone,Copy)]
pub struct Prepared(QM31);
impl Prepared {
    pub fn new(x:QM31)->Self { Self(x) }
    pub fn mul(&self,x:QM31)->QM31 { self.0.mul(x) }
}
pub fn qm31_pack_base4(x:&[QM31])->QM31 {
    use aspis_core::field::qm31_pack_base4 as pack;
    let lo:[K;4]=core::array::from_fn(|i|x[i].c0());
    let hi:[K;4]=core::array::from_fn(|i|x[i].c1());
    QM31::new(pack(&lo),pack(&hi))
}
pub fn qm31_m31_dot(x:&[QM31],w:&[M31])->QM31 {
    x.iter().zip(w).fold(QM31::ZERO,|s,(x,w)|s.add(x.mul_m31(*w)))
}
pub fn qm31_sum_products3_prepared(x:&[Prepared;3],y:&[QM31;3])->QM31 {
    x[0].mul(y[0]).add(x[1].mul(y[1])).add(x[2].mul(y[2]))
}
'''+''.join('pub fn qm31_sum_products%d(x:[QM31;%d],y:[QM31;%d])->QM31 {x.iter().zip(y).fold(QM31::ZERO,|s,(x,y)|s.add(x.mul(y)))}\n'%(n,n,n) for n in [2,3,4]))
p=root/'state_only_poseidon.rs'
s=p.read_text()
for fn in ['external_linear_lazy','internal_linear_lazy','external_linear_packed','interpolate_three_constant_columns']:
    s=s.replace('\nfn '+fn+'(', '\npub(crate) fn '+fn+'(')
p.write_text(s)
s='use super::point_field::*;\n'+s[s.index('use crate::poseidon2::'):s.index('fn multilinear_evaluate(')]
i=s.index('fn extension_limbs(')
j=s.index('fn full_round(')
s=s[:i]+'''fn linear(state:&mut [QM31;16], apply:fn(&mut [K;16])) {
    let mut a=state.map(|x|x.c0());
    let mut b=state.map(|x|x.c1());
    apply(&mut a);
    apply(&mut b);
    *state=core::array::from_fn(|i|QM31::new(a[i],b[i]));
}
fn external_linear_lazy(state:&mut [QM31;16]) {linear(state,crate::state_only_poseidon::external_linear_lazy)}
fn internal_linear_lazy(state:&mut [QM31;16]) {linear(state,crate::state_only_poseidon::internal_linear_lazy)}
fn external_linear_packed(state:[QM31;16])->[QM31;4] {
    use crate::state_only_poseidon::external_linear_packed as f;
    let a=f(state.map(|x|x.c0()));
    let b=f(state.map(|x|x.c1()));
    core::array::from_fn(|i|QM31::new(a[i],b[i]))
}
'''+s[j:]
s=s.replace('state[lane].c0.a = state[lane].c0.a.add(M31(constants[lane]));','state[lane] = state[lane].add(lift(M31(constants[lane])));')
i=s.index('fn interpolate_three_constant_limb(')
j=s.index('fn interpolated_full_pair(')
s=s[:i]+'''fn interpolate_three_constant_columns(w:[QM31;3],a:[u32;16],b:[u32;16],c:[u32;16])->[QM31;16] {
    use crate::state_only_poseidon::interpolate_three_constant_columns as f;
    let lo=f(w.map(|x|x.c0()),a,b,c);
    let hi=f(w.map(|x|x.c1()),a,b,c);
    core::array::from_fn(|i|QM31::new(lo[i],hi[i]))
}
'''+s[j:]
def lift(s):
    return s.replace('QM31::from_cm31(CM31::from_m31(value))','QM31::from_qm31(K::from_cm31(CM31::from_m31(value)))')
generate('point_poseidon',lift(s))
s=(pool/'pair_forest_copy_terminal.rs').read_text()
s=s[:s.index('#[cfg(any(test, feature = "pool-v1-pair-forest-copy-finish-dot-basis-audit"')]+'use super::point_field::*;\n'+s[s.index('use crate::poseidon2::'):]
i=s.index('    let mut output = [M31::ZERO; 4];',s.index('fn copy_tag_coordinate_dot'))
j=s.index('\n}',i)
s=s[:i]+'''    let start=usize::from(COPY_TAG_COORDINATE_OFFSETS[coordinate]);
    let end=usize::from(COPY_TAG_COORDINATE_OFFSETS[coordinate+1]);
    (start..end).fold(QM31::ZERO,|s,i|s.add(selectors.high[COPY_TAG_TERMS.0[i] as usize].mul_m31(M31(COPY_TAG_TERMS.1[i] as u32))))'''+s[j:]
generate('point_copy',lift(s))
s=(pool/'pair_forest_semantic_terminal.rs').read_text()
s=s[:s.index('fn composition_parts(')]+s[s.index('fn composition_pair('):s.index('fn terminal_parts(')]+s[s.index('fn private_public'):s.index('macro_rules! define_variant_terminal')]
s=s.replace('    field::{qm31_pack_base4, PreparedQm31Multiplier, CM31, M31, QM31},','').replace('    state_only_poseidon::{','    pool_v1::point_poseidon::{').replace('pair_forest_copy_terminal::','point_copy::')
s=s.replace('aspis_core::field::WideExact::new(composition,high)','composition.add(QM31::V.mul(high))')
fee=(pool/'fee_conservation.rs').read_text()
s=s.replace('super::fee_conservation::partial_range(', 'partial_range(')
s+=fee[fee.index('pub(super) fn partial_range'):fee.index('#[cfg(test)]')]
generate('point_terminal',lift(s)+'''
use super::point_field::*;
use super::pair_forest_semantic_terminal::r0::Public;
impl Public<'_> {
    pub fn terminal_point(self, claims:&[[QM31;29];3], alpha:&[QM31;10], wide:&[QM31;15])
        -> Result<QM31,PoolV1PairForestSemanticTerminalErrorV1> {
        let public=match self {
            Self::Transfer(p,t)=>private_public(p,t),
            Self::Withdrawal(p,t)=>withdrawal_public(p,t),
        };
        let selected=core::array::from_fn(|i|claims[i/28][i%28]);
        let lo=|i:usize|QM31::from_qm31(wide[i].c0());
        let hi=|i:usize|QM31::from_qm31(wide[i].c1());
        let (composition,_,_,g,h,active)=composition_pair(public,&selected,alpha,lo(13),lo(14),lo(12),hi(12),hi(13),hi(14))?;
        let eq=equality_value(&core::array::from_fn(|i|wide[i]),alpha);
        let mu=wide[10];
        let coefficient=mu.add(mu.square().mul(QM31::ONE.sub(active)));
        Ok(eq.mul(composition).add(coefficient.mul(h.add(QM31::V.mul(g)))))
    }
}
''')
