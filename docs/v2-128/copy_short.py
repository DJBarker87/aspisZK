"""Evaluate both K components of each E polynomial at the same K point."""
from pathlib import Path
p=Path('crates/aspis-r1-cost-probe/src/r1_semantic.rs')
s=p.read_text()
assert s.count('horner8(')==2 and 'horner8(order(E::from_qm31(alpha)), &p)' in s
s=s.replace('horner8(order(E::from_qm31(alpha)), &p)', 'horner_k(alpha, &p)')
i=s.index('fn horner8(')
s=s[:i]+"""fn horner_k(alpha: QM31, p: &[[u64;8];28]) -> [u64;8] {
    const P: u64 = 2147483647;
    let fold = |v:u64| (v & P) + (v >> 31);
    let red = |v:u64| { let v=fold(fold(v)); if v>=P {v-P} else {v} };
    let [x,y,z,w,_,_,_,_] = E::from_qm31(alpha).to_limbs().map(u64::from);
    let r = red(2*z + P - w);
    let t = red(z + 2*w);
    let mut a = p[27];
    // The two K components occupy slots (0,1,4,5) and (2,3,6,7).
    // Each sum is at most 4*P*(P-1)+(P-1), which fits in u64.
    for j in (0..27).rev() {
        a = [
            red(a[0]*x+a[1]*(P-y)+a[4]*r+a[5]*(P-t)+p[j][0]),
            red(a[0]*y+a[1]*x+a[4]*t+a[5]*r+p[j][1]),
            red(a[2]*x+a[3]*(P-y)+a[6]*r+a[7]*(P-t)+p[j][2]),
            red(a[2]*y+a[3]*x+a[6]*t+a[7]*r+p[j][3]),
            red(a[0]*z+a[1]*(P-w)+a[4]*x+a[5]*(P-y)+p[j][4]),
            red(a[0]*w+a[1]*z+a[4]*y+a[5]*x+p[j][5]),
            red(a[2]*z+a[3]*(P-w)+a[6]*x+a[7]*(P-y)+p[j][6]),
            red(a[2]*w+a[3]*z+a[6]*y+a[7]*x+p[j][7]),
        ];
    }
    a
}
"""
p.write_text(s)
