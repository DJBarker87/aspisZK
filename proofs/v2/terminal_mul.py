"""Full E product. Group four unsigned limb products before each M31 fold."""
from pathlib import Path
import hashlib
p = Path("crates/aspis-core/src/field/wide_exact.rs")
ref = Path("clean/wide_exact.rs").read_text()
assert hashlib.sha256(ref.encode()).hexdigest() == "b7c2f4148cb07b8a0f9913afeaf75c9b7f809a4e52e4f57f7a2e9fa671e9923f"

# Pairs in increasing powers of v. The Rust representation orders 1,u,v,uv.
fields = ["c0.c0", "c1.c0", "c0.c1", "c1.c1"]
body = ['''    #[inline(never)]
    pub fn mul(self, rhs: Self) -> Self {
        const P: u64 = 2147483647;
        let fold = |x: u64| (x & P) + (x >> 31);
        let red = |x: u64| {let y = fold(fold(x)); if y >= P {y-P} else {y}};''']
for i,f in enumerate(fields):
    for k, digit in enumerate("ab"):
        body.append(f"        let x{2*i+k} = self.{f}.{digit}.0 as u64;")
        body.append(f"        let y{2*i+k} = rhs.{f}.{digit}.0 as u64;")
    if i:
        body.append(f"        let w{2*i} = red(2*y{2*i}+P-y{2*i+1});")
        body.append(f"        let w{2*i+1} = red(y{2*i}+2*y{2*i+1});")
for k in range(8):
    terms = []
    for i in range(4):
        j = k//2-i
        m = 2*(j%4)
        name = "w" if j<0 else "y"
        a,b = f"{name}{m}",f"{name}{m+1}"
        if k%2:
            a,b = b,a
        else:
            b = f"(P-{b})"
        terms.extend([f"x{2*i}*{a}",f"x{2*i+1}*{b}"])
    lo,hi = "+".join(terms[:4]),"+".join(terms[4:])
    body.append(f"        let z{k} = M31(red(fold({lo}) + fold({hi})) as u32);")
body += ['''        Self {
            c0: QM31 {c0: CM31 {a:z0,b:z1}, c1: CM31 {a:z4,b:z5}},
            c1: QM31 {c0: CM31 {a:z2,b:z3}, c1: CM31 {a:z6,b:z7}},
        }
    }
''']
i = ref.index('    #[inline(always)]\n    pub fn mul(self, rhs: Self)')
j = ref.index('    /// Frozen schoolbook', i)
product = '\n'.join(body)
p.write_text(ref[:i]+product+ref[j:])
# Differential driver uses the original implementation for the expected product.
original = ref[i:j].replace('pub fn mul(', 'pub fn baseline(')
if __import__('sys').argv[1:] == ['compare']:
    p.write_text(ref[:i]+product+original+ref[j:])
