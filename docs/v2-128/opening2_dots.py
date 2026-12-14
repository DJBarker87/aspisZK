"""Delayed scalar and dense products in the terminal dot kernels."""
from pathlib import Path

p=Path('crates/aspis-core/src/field/wide_exact.rs');s=p.read_text()
i=s.index('    pub fn opening2_reference_mul(');j=s.index('    /// Frozen schoolbook',i)
raw=s[i:j]
raw=raw.replace('pub fn opening2_reference_mul(self, rhs: Self) -> Self', 'pub fn opening2_product_folds(self, rhs: Self) -> [u64;8]')
raw=raw.replace('let red = |x: u64| {let y = fold(fold(x)); M31((if y >= P {y-P} else {y}) as u32)};', 'let red = fold;')
start=raw.index('        Self {')
raw=raw[:start]+'''        [z0,z1,z4,z5,z2,z3,z6,z7]
    }
'''
s=s[:j]+'    #[inline(always)]\n'+raw+s[j:];p.write_text(s)

p=Path('crates/aspis-statement/src/pool_v1/point_field.rs');s=p.read_text()
i=s.index('pub fn qm31_m31_dot(')
s=s[:i]+'''// At most 4096 terms. Each product fold is below 2P, so sums < 2^45.
pub struct DenseDot { sums:[u64;8], count:usize }
impl DenseDot {
    pub fn new()->Self {Self{sums:[0;8],count:0}}
    #[inline(always)]
    pub fn push(&mut self,x:QM31,y:QM31) {
        assert!(self.count<4096);
        let z=x.opening2_product_folds(y);
        for k in 0..8 {self.sums[k]+=z[k];}
        self.count+=1;
    }
    pub fn finish(self)->QM31 {
        QM31::from_limbs(self.sums.map(|x|M31::reduce_u64(x).0)).unwrap()
    }
}
// Four canonical products plus a prior partial fold stay below 2^64.
pub struct ScalarDot { sums:[u64;8], count:usize }
impl ScalarDot {
    pub fn new()->Self {Self{sums:[0;8],count:0}}
    #[inline(always)]
    pub fn push(&mut self,x:QM31,y:M31) {
        let z=x.to_limbs();
        for k in 0..8 {self.sums[k]+=z[k] as u64*y.0 as u64;}
        self.count+=1;
        if self.count%4==0 {for k in 0..8 {self.sums[k]=(self.sums[k]&2147483647)+(self.sums[k]>>31);}}
    }
    pub fn finish(self)->QM31 {
        QM31::from_limbs(self.sums.map(|x|M31::reduce_u64(x).0)).unwrap()
    }
}
pub fn qm31_m31_dot(x:&[QM31],w:&[M31])->QM31 {
    let mut dot=ScalarDot::new();
    for (x,w) in x.iter().zip(w) {dot.push(*x,*w);}
    dot.finish()
}
pub fn qm31_sum_products3_prepared(x:&[Prepared;3],y:&[QM31;3])->QM31 {
    let mut dot=DenseDot::new();
    for i in 0..3 {dot.push(x[i].value,y[i]);}
    dot.finish()
}
pub fn qm31_sum_products2(x:[QM31;2],y:[QM31;2])->QM31 {dense_dot(&x,&y)}
pub fn qm31_sum_products3(x:[QM31;3],y:[QM31;3])->QM31 {dense_dot(&x,&y)}
pub fn qm31_sum_products4(x:[QM31;4],y:[QM31;4])->QM31 {dense_dot(&x,&y)}
pub fn dense_dot(x:&[QM31],y:&[QM31])->QM31 {
    let mut dot=DenseDot::new();for (x,y) in x.iter().zip(y) {dot.push(*x,*y);}dot.finish()
}
'''
p.write_text(s)

p=Path('crates/aspis-statement/src/pool_v1/point_copy.rs');s=p.read_text()
old='    (start..end).fold(QM31::ZERO,|s,i|s.add(selectors.high[COPY_TAG_TERMS.0[i] as usize].mul_m31(M31(COPY_TAG_TERMS.1[i] as u32))))'
assert old in s
s=s.replace(old,'''    let mut dot=ScalarDot::new();
    for i in start..end {dot.push(selectors.high[COPY_TAG_TERMS.0[i] as usize],M31(COPY_TAG_TERMS.1[i]));}
    dot.finish()''')
p.write_text(s)
