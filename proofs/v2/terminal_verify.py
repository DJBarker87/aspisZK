"""Instrument only the host comparison build with the previous formulas."""
from pathlib import Path
import runpy
runpy.run_path('terminal.py')
root=Path('crates/aspis-r1-cost-probe/src')
p=root/'weights.rs'
old=p.read_text()
import terminal_share
s=p.read_text()
ref=old[old.index('    fn row_product('):old.index('fn inactive_groups(')]
for name in ('row_product','product_rows','inactive_tensor','mle_at','kappa_sum'):
    ref=ref.replace(name,'old_'+name)
ref+='\n'+old[old.index('fn kappa_sum('):old.index('fn digit_dot(')].replace('kappa_sum','old_kappa_sum')
s=s.replace('        Ok(kappa_sum(kappa,&parts))','''        let value=kappa_sum(kappa,&parts);
        assert_eq!(value,self.old_mle_at(alpha,kappa,eq,digits)?);
        Ok(value)''')
i=old.index('        for k in 0..3 { for d in 0..5 {')
j=old.index('        for k in 0..2 {',i)
s=s.replace('        factors[2][4].reverse();','        factors[2][4].reverse();\n        let actual=factors;\n'+old[i:j]+'        assert_eq!(actual,factors);')
p.write_text(s+'\nimpl Weights {\n'+ref)
p=root/'one_tx.rs'
s=p.read_text().replace('    let combined = w_at.add(q_at.', '''    assert_eq!(q_at,query_weight_mle(p,geometry,&r)?);
    let combined = w_at.add(q_at.''')
p.write_text(s)
s=Path('terminal_check.rs').read_text()
s=s[:s.index('    let mut seed')]+s[s.index('    let old ='):]
s=s.replace('"six/stage2-fixtures"','std::env::args().nth(2).unwrap()')
Path('stage/proofs/emission/r1-cost-probe/src/bin/terminal_check.rs').write_text(s)
