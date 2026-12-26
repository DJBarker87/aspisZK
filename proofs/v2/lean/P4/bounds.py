"""Exact rational checks for the grouped oracle. Only logarithms are rounded."""
from fractions import Fraction as Rat
from math import comb, log2

p = 2**31 - 1
f, U = p**5, 2**256
a = Rat(-(-U // f), U)
c = a / (1 - p * a)
H = Rat(comb(25487, 21), comb(2**21, 21))
k0, k1, k2 = 529212457110552515, 399246391137247107, 101599241861691146
R = (152009*a + (469*3724**2 + 14*469 + 29*k0 + k1 + k2)*a**2
     + 109746*(1024*c)**3 + H)
read = Rat(659, 1000 * 2**133)
factor = max(1, (f*a)**58, ((f-p)*c)**3)
delta = factor - 1
assert 0 < delta < Rat(1, 2**95)
assert read * factor < R < Rat(1, 2**133)
assert R * delta < Rat(1, 2**228)
assert 8 * (9*2**21 - 3 + 2*21345 + 2*8250 + 2*3072 + 245 + 64) == 151520064

def bits(x):
    return log2(x.denominator) - log2(x.numerator)

for name, x in [('R', R), ('delta', delta), ('extra per read', R*delta),
                ('scaled readLimit', read*factor)]:
    print(f'{name:20} {bits(x):.9f}')
for q in (1, 2**64, 2**96, 2**120):
    j = Rat(comb(q, 2) + q*(q+1), U)
    print(f'{q.bit_length()-1:3} {bits(q*read*factor+j):.9f} {bits(q*R*factor+j):.9f}')
