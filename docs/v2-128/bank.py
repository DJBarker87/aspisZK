"""Reprice a hypothetical enlarged decoder. Exact arithmetic, no Lean instantiation."""
from fractions import Fraction as F
from math import comb, log2

unit = F(1,2**128)
query = F(comb(13516,25),comb(524288,25))
for a,b in [(112,112),(158,159)]:
    # Coefficients follow GSFixedInputDecoderFamily.abort_le.
    coef = 29*1025*a + 5*256*b
    for t in (149,150,151,152,154,156,160):
        pairs=(1025*a+256*b)*t
        rejection=F(16*pairs,2**496)
        bank=F(coef,2**t)+rejection
        print(a,b,t,pairs,coef,round(-log2(bank),6),
              round(float((bank+2*query)/unit),6))
        assert rejection < F(1,2**467)

# The smaller 24-query layout would also require new interpolation bounds.
a,b=(6*50203-1)//1024,(6*12551-1)//255
query=F(comb(12550,24),comb(524288,24))
for t in (154,156,160):
    pairs=(1025*a+256*b)*t
    coef=29*1025*a+5*256*b
    bank=F(coef,2**t)+F(16*pairs,2**496)
    print(a,b,t,pairs,coef,round(-log2(bank),6),round(float((bank+2*query)/unit),6))
