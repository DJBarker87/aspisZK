"""Specialise repeated multiplication for K and five-coordinate challenges."""
from pathlib import Path
p=Path('crates/aspis-statement/src/pool_v1/point_field.rs')
s=p.read_text()
i=s.index('#[derive(Clone,Copy)]');j=s.index('pub fn qm31_pack_base4',i)
s=s[:i]+'''#[derive(Clone,Copy)]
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
'''+s[j:]
p.write_text(s)
