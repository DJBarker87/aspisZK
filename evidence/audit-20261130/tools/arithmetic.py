#!/usr/bin/env python3
"""Independent exact rational arithmetic, no imported Lean/Rust calculations."""
from fractions import Fraction as F
import json
from pathlib import Path
E=Path(__file__).resolve().parents[1]
u=F(1,2**100)
def terms(q1,q2):
    return [F(q1,2**186),F(q2+1256,2**159),F(1,2**108),F(1,2**200),F(56,2**190)]
rows=[]
for q1,q2 in [(0,0),(2**100,0),(0,2**100),(2**100,2**100),(0,2**159)]:
    ts=terms(q1,q2); upper=F(q1+q2+1,2**100)
    assert sum(ts)<=upper
    rows.append(dict(Q1=str(q1),Q2=str(q2),multiples_of_2neg100=[str(t/u) for t in ts],total_multiple=str(sum(ts)/u),bound_multiple=str(upper/u)))
fibre=5444517880876220229045745149051146347265
per_attempt=F(4096*fibre,2**256); all_eight=8*per_attempt
assert F(1,2**109)<=all_eight<=F(1,2**109)+F(1,2**137)<F(1,2**108)
# Affine comparison suffices for every nonnegative Q1,Q2, not just sampled budgets.
constant=sum(terms(0,0))/u
assert constant<1 and F(1,2**86)<=1 and F(1,2**59)<=1
out=dict(order=['pre_queries','post_queries_and_1256','degenerate_challenges','hash_collisions','wallet_key_collisions'],
    coefficient_Q1=str(F(1,2**86)),coefficient_Q2=str(F(1,2**59)),constant_multiple=str(constant),
    constant_decimal=float(constant),per_attempt_pole=str(per_attempt),all_eight_pole_multiple=str(all_eight/u),
    charged_pole_multiple='1/256',all_nonnegative_budgets=True,rows=rows)
(E/'ARITHMETIC.json').write_text(json.dumps(out,indent=2)+'\n')
print('Exact arithmetic: all nonnegative budgets pass; all eight pole charges fit 2^-108.')
