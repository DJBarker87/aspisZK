"""Cache wrapped challenge coefficients for repeated eight-limb products."""
from pathlib import Path
p=Path('crates/aspis-statement/src/pool_v1/point_field.rs')
s=p.read_text()
i=s.index('#[derive(Clone,Copy)]');j=s.index('pub fn qm31_pack_base4',i)
s=s[:i]+'''#[derive(Clone,Copy)]
pub struct Prepared { terms:[u64;16] }
impl Prepared {
    #[inline(always)]
    pub fn new(x:QM31)->Self {
        let x=x.to_limbs();
        let mut terms=[0u64;16];
        for (j,k) in [0,4,2,6].into_iter().enumerate() {
            let a=x[k] as u64; let b=x[k+1] as u64;
            terms[2*j]=a; terms[2*j+1]=b;
            terms[8+2*j]=M31::reduce_u64(2*a+2147483647-b).0 as u64;
            terms[9+2*j]=M31::reduce_u64(a+2*b).0 as u64;
        }
        Self{terms}
    }
    #[inline(always)]
    pub fn mul(&self,x:QM31)->QM31 {
        const P:u64=2147483647;
        let fold=|v:u64|(v&P)+(v>>31);
        let red=|v:u64| {let v=fold(fold(v));(if v>=P {v-P}else{v}) as u32};
        let x=x.to_limbs();
        let x=[x[0],x[1],x[4],x[5],x[2],x[3],x[6],x[7]].map(u64::from);
        let mut out=[0u32;8];
        for d in 0..4 {
            let mut re=[0u64;2]; let mut im=[0u64;2];
            for e in 0..4 {
                let k=2*((d+4-e)%4)+if e>d {8}else{0};
                let a=self.terms[k]; let b=self.terms[k+1];
                re[e/2]+=x[2*e]*a+x[2*e+1]*(P-b);
                im[e/2]+=x[2*e]*b+x[2*e+1]*a;
            }
            out[2*d]=red(fold(re[0])+fold(re[1]));
            out[2*d+1]=red(fold(im[0])+fold(im[1]));
        }
        QM31::from_limbs([out[0],out[1],out[4],out[5],out[2],out[3],out[6],out[7]]).unwrap()
    }
}
'''+s[j:]
p.write_text(s)
