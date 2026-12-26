"""Reconstruct the wide terminal from evaluations using only K arithmetic."""
from pathlib import Path
s=Path("mask_check.rs").read_text().replace("v2-shift2","v2-theta-pair")
s=s.replace("let mut wide = [E::ZERO; 12];","let mut wide = [E::ZERO; 13];")
s=s.replace("        if (3..=14).contains(&row) {","""        if row==2 {
            assert_eq!(x.c0(),sem.challenges.theta);
            assert_ne!(x.c0(),x.c1());
            wide[12]=x;
        }
        if (3..=14).contains(&row) {""")
s=s.replace("0..=10 {","0..=11 {")
s=s.replace("        let mut term = E::from_qm31(value);","""        // A second K evaluation contributes t times the high composition.
        // The two copy-helper terms already occur in the first evaluation.
        c.theta = wide[12].c1();
        c.mu = K::ZERO;
        let high = public.terminal_qm31(&sem.claims, &sem.alpha, &c).unwrap();
        let mut term = E::from_qm31(value.add(base(i).mul(high)));""")
assert 'c.theta = wide[12].c1()' in s and s.count("0..=11 {")==2
Path("theta_check.rs").write_text(s)
