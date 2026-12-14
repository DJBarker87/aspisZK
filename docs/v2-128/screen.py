"""Conditional combinatorial screening. No probability transport or security theorem."""
from fractions import Fraction
from math import comb, isqrt, log2

N = 2**19
for m in (3, 4, 5, 6, 8):
    def stage(n, d, nominal):
        t = 1 + isqrt(n * nominal * (2*m+1)**2 // (4*m*m))
        ell = (m*t-1)//d
        monomials = (ell+1)*m*t - d*ell*(ell+1)//2
        assert monomials > n*m*(m+1)//2
        assert t*t > n*d
        return t, n*(t-d)//(t*t-n*d)
    initial, li = stage(4*N, 1024, 1024)
    final, lf = stage(N, 255, 256)
    support = max((initial+3)//4, final)-1
    for q in (24,25,26):
        rate = Fraction(comb(support,q),comb(N,q))
        print(m, q, initial, final, li, lf, support, round(-log2(rate),5),
              round(float(rate*2**128),6), round(float(rate*2**129),6))
