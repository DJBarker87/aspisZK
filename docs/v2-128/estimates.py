"""Sensitivity calculations only. None is an instantiated V2 security theorem."""
from fractions import Fraction as F
from math import comb,log2
P=2147483647
def bits(x):
    return round(log2(x.denominator)-log2(x.numerator),5)
cap=F(comb(13516,25),comb(524288,25))
print('query, two copies',bits(cap),bits(2*cap))
for degree in (4,6,8):
    atom=F(1,P**degree)+F(1,2**256)
    mod=F((2**256)//(P**degree)+1,2**256)
    rows=1577601*atom
    residual=24*mod
    maxrow=max(217600*atom,residual,cap)
    bank=F(4900070,2**156)+F(16*31614024,2**496)
    partial=rows+cap+maxrow+37*mod+bank
    print('degree, semantic sum, max semantic row, rho, partial incl bank',degree,bits(rows),bits(217600*atom),bits(residual),bits(partial))
    for q in [0,2**64,2**100,2**128]:
        # Illustrative budget of 2048 verifier reads; no V2 count proof.
        for width in (256,288):
            total=q*maxrow+partial+F(6*(q+2048)**2,2**width)
            print('  log2 Q, hash bits, negative log of capped sensitivity',int(log2(q)) if q else 'none',width,bits(min(total,F(1))))
for q in [0,2**64,2**100,2**128]:
    # V1 one-spend pole-free formula with all queries in the larger term.
    privacy=F(q+1256,2**159)+F(1,2**200)+F(56,2**190)
    print('V1 pole-free one-spend model, log2 Q, negative log of bound',int(log2(q)) if q else 'none',bits(privacy))
