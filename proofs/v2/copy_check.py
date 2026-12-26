"""Compare both actual copy helpers with two separate K evaluations."""
from pathlib import Path
p=Path('copy_rank.rs')
s=p.read_text().replace('v2-theta-pair','v2-copy-tail').replace('E::ZERO; 13]', 'E::ZERO; 15]')
s=s.replace('        if row==2 {','''        if row<2 {
            assert_eq!(x.c0(),if row==0 {sem.challenges.lambda} else {sem.challenges.chi});
            assert_ne!(x.c0(),x.c1());
            wide[13+row as usize]=x;
        }
        if row==2 {''')
i=s.index('        // A second K evaluation')
j=s.index('        let mut term =',i)
s=s[:i]+"""        c.theta = wide[12].c1();
        c.lambda = wide[13].c1();
        c.chi = wide[14].c1();
        let mut high_claims = *sem.claims;
        for row in &mut high_claims { row.swap(26,27); }
        let high = public.terminal_qm31(&high_claims, &sem.alpha, &c).unwrap();
"""+s[j:]
s=s.replace('check_rank(&p,true);','')
s=s[:s.index('fn check_rank(')]+s[s.index('fn copy_rank('):]
i=s.index('    let mut weights = w.materialize(')
j=s.index('    let next = fold',i)
s=s[:i]+"""    for j in 0..1024 {assert_eq!(w.raw(4,j),m[4][j]);}
    let weights = w.materialize(p.kappa).unwrap();
"""+s[j:]
p.write_text(s.replace('assert_eq!(ranks[1]-ranks[0],2);','assert_eq!(ranks,[366,368,368]);'))
s=p.read_text().replace('(64..384).contains(&j) && j%16<14','((64..320).contains(&j) || j>=960) && j%16<14')
s=s.replace('p.semantic_alpha[(j-64)/32]', 'p.semantic_alpha[if j<320 {(j-64)/32} else {8+(j-960)/32}]')
p.write_text(s)
