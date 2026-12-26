"""Dense E kernels after opening_frames/opt/sparse; no transcript changes."""
from pathlib import Path
import sys

p=Path('crates/aspis-core/src/field/wide_exact.rs')
s=p.read_text()
i=s.index('    pub fn mul(self, rhs: Self) -> Self {')
j=s.index('    /// Frozen schoolbook',i)
old=s[i:j]
# Retain the prior kernel for independent differential comparison.
reference=old.replace('pub fn mul(', 'pub fn opening2_reference_mul(')
mode=sys.argv[1] if len(sys.argv)>1 else 'direct'
if mode=='direct':
    new=old.replace('fold(fold(x))','fold(x)')
elif mode=='karatsuba':
    new='''    pub fn mul(self, rhs: Self) -> Self {
        let ac=self.c0.mul(rhs.c0);
        let bd=self.c1.mul(rhs.c1);
        let cross=self.c0.add(self.c1).mul(rhs.c0.add(rhs.c1)).sub(ac).sub(bd);
        Self{c0:ac.add(mul_u(bd)),c1:cross}
    }
'''
else:
    raise ValueError(mode)
s=s[:i]+new+'    #[inline(always)]\n'+reference+s[j:]
# Every pre-reduction output of the direct kernel is below 128P. After
# one fold it is below P+128 < 2P, so one conditional subtraction suffices.
i=s.index('    pub fn square(self) -> Self {')
j=s.index('    /// `(a+b*v)^-1',i)
s=s[:i]+'''    pub fn square(self) -> Self { self.mul(self) }

'''+s[j:]
p.write_text(s)
