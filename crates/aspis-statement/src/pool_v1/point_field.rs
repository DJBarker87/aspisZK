#![allow(dead_code,unused_imports)]

pub use aspis_core::field::{M31,CM31,QM31 as K,WideExact as QM31};
pub type PreparedQm31Multiplier = Prepared;
#[derive(Clone,Copy)]
pub struct Prepared { value:QM31, mode:u8 }
impl Prepared {
    #[inline(always)]
    pub fn new(value:QM31)->Self {
        let h=value.c1();
        let mode=if h==K::ZERO {0}else if h.c0.b==M31::ZERO && h.c1==CM31::ZERO {1}else{2};
        Self{value,mode}
    }
    #[inline(always)]
    pub fn mul(&self,x:QM31)->QM31 {
        if self.mode==0 {return x.mul_qm31(self.value.c0());}
        if self.mode==1 {
            let c=self.value.c1().c0.a;
            let bc=x.c1().mul_m31(c);
            let u_bc=K { c0: CM31 {a:bc.c1.a.add(bc.c1.a).sub(bc.c1.b),b:bc.c1.a.add(bc.c1.b).add(bc.c1.b)}, c1:bc.c0 };
            return QM31::new(x.c0().mul(self.value.c0()).add(u_bc),x.c1().mul(self.value.c0()).add(x.c0().mul_m31(c)));
        }
        self.value.mul(x)
    }
}
pub fn qm31_pack_base4(x:&[QM31])->QM31 {
    use aspis_core::field::qm31_pack_base4 as pack;
    let lo:[K;4]=core::array::from_fn(|i|x[i].c0());
    let hi:[K;4]=core::array::from_fn(|i|x[i].c1());
    QM31::new(pack(&lo),pack(&hi))
}
// At most 4096 terms. Each product fold is below 2P, so sums < 2^45.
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
