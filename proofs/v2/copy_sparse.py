"""Standalone arithmetic experiment. Does not alter the transcript or verifier."""
from pathlib import Path
p = Path('crates/aspis-r1-cost-probe/examples/copy_arithmetic.rs')
s = p.read_text()
s = s.replace('let x = draw().c0();', '''let [a,b,z,w,c,_,_,_] = draw().to_limbs();
        let x = E::from_limbs([a % (1<<29), (1<<29) + b % (1<<30), z,w,c % (1<<29),0,0,0]).unwrap();''')
s = s.replace('E::from_qm31(x)', 'x').replace('E::from_qm31(alpha)', 'alpha')
s = s.replace('alpha: QM31','alpha: E').replace('x,y,z,w,_,_,_,_', 'x,y,z,w,c,_,_,_')
s = s.replace('    // Each sum is at most 4*P*(P-1)+(P-1), which fits in u64.', '''    // x + max(y,P-y) <= P. The remaining factors sum to at most
    // 2P + 3c < 3P, including the wraparound from v^4 = 2 + i.''')
for i,term in enumerate(['2*c*a[6]+c*(P-a[7])', 'c*a[6]+2*c*a[7]', 'c*a[0]', 'c*a[1]',
                          'c*a[2]', 'c*a[3]', 'c*a[4]', 'c*a[5]']):
    token = f'+p[j][{i}]'
    assert s.count(token) == 1
    s = s.replace(token, '+' + term + token)
p.with_name('copy_sparse.rs').write_text(s)
P = 2**31-1
# A uniform 256-bit block reduced modulo P^8 then projected onto the subset.
preimages = ((2**256+P**8-1)//P**8)*P**3*4*2*4
assert 10*27*preimages < 2**(256-141)
