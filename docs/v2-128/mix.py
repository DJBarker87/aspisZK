"""Generate a fixed mixed-radix path layout after q.py and opt.py."""
from pathlib import Path
import sys
plan=sys.argv[1]
assert plan in ('2233333','22222333','222222223','2222222221','3333331')
assert sum(map(int,plan))==19
def cap(depth):
    total=1-25
    h=0
    for b in map(int,plan):
        h+=b
        total+=((1<<b)-1)*min(25,1<<max(0,depth-h))
    return total
a,c=cap(19),cap(17)
print(plan,a,c,31239+32*(2*a+c),file=sys.stderr)
src=Path('oct.py').read_text().replace('25:(803,712)',f'25:({a},{c})')
sys.argv[1]='25'
exec(compile(src,'oct.py','exec'))
arities=str([2**int(b) for b in plan])
bits=str(list(map(int,plan)))
p=root/'multiproof.rs'
s=p.read_text().replace('for depth in 0..7 {\n            let arity=if depth==6 {2} else {8};',f'for depth in 0..{len(plan)} {{\n            let arity={arities}[depth];')
assert s.count(arities+'[depth]')==2
p.write_text(s.replace('self.node(depth,child)','self.node(depth as u32,child)').replace('self.levels[6+1][0]',f'self.levels[{len(plan)}][0]'))
p=root/'one_tx.rs'
s=p.read_text().replace('for level in 0..7 {\n        let bits=if level==6 {1} else {3};',f'for level in 0..{len(plan)} {{\n        let bits={bits}[level];')
assert bits+'[level]' in s
p.write_text(s)
