"""Move the last four blocks to the padding region."""
from pathlib import Path
src=Path('crates/aspis-r1-cost-probe/src')
for name in ['weights','prover','host_semantic','r1_wire']:
    p=src/(name+'.rs')
    s=p.read_text().replace('v2-copy-pair','v2-copy-tail')
    s=s.replace('j>=64 && j<384 && j%16<14', '((64..320).contains(&j) || j>=960) && j%16<14')
    s=s.replace('(64..384).contains(&j) && j%16<14','((64..320).contains(&j) || j>=960) && j%16<14')
    s=s.replace('(64..384).any','(0..1024).any')
    s=s.replace('self.points[0][(j-64)/32]', 'self.points[0][if j<320 {(j-64)/32} else {8+(j-960)/32}]')
    s=s.replace('let pair=eq[4+2*i].add(eq[5+2*i+0]', 'let pair=eq[4+2*i].add(eq[5+2*i]')
    s=s.replace('let pair=eq[4+2*i].add(eq[5+2*i]', 'let slot=if i<8 {4+2*i} else {44+2*i};\n        let pair=eq[slot].add(eq[slot+1]')
    s=s.replace('c[64+32*i', 'c[(if i<8 {64} else {704})+32*i')
    p.write_text(s)
