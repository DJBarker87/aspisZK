"""Check packed left operands directly against the entry equations.

This numerical cross-check uses neither the generator nor its row builders.
It does not prove equality to the noncomputable Lean field embeddings.
"""
from functools import cache
from math import prod
from pathlib import Path
import ast
import re
import sys

P = 2147483647
active = ([6144,6144,6145,0]+[6145]*21+[6144,4097,2048,6145,0,2048,6145,0]
          +[6145]*20+[4097,6145,6145,4097]+[26214]*6+[1749])


def row(j):
    return j%4*64 + (j//4)%4*256 + (j//16)%4*16 + (j//64)%4 + (j//256)%4*4


def inactive(j):
    return not (active[row(j)//16] >> (row(j)%16)) & 1


def common(j):
    b, r = divmod(row(j),16)
    return j != 1023 and (r >= 13 if b < 57 else r%4 in (0,3) if b < 63 else r in (11,13,15))


indices = {(64 if i < 8 else 704)+32*i+h+2*(h//14):(i,h) for i in range(10) for h in range(28)}


# Compute products from a multiplication table of reduced monomials.
class Element(tuple):
    def __new__(cls, z):
        if isinstance(z, int):
            z = (z,)+(0,)*(cls.n-1)
        return super().__new__(cls, (x%P for x in z))

    def __add__(self, other):
        return type(self)(a+b for a,b in zip(self,type(self)(other)))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1)*type(self)(other)

    def __rsub__(self, other):
        return type(self)(other)-self

    def __mul__(self, other):
        t = type(self)
        if isinstance(other,int):
            return t(x*other for x in self)
        out = [0]*self.n
        for i,x in enumerate(self):
            if x:
                for k,y in enumerate(other):
                    for j,c in self.table[i+k]:
                        out[j] += c*x*y
        return t(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        z = type(self)(1)
        for b in bin(n)[2:]:
            z = z*z
            if b == '1':
                z = z*self
        return z


class Quintic(Element):
    n = 5
    table = [[(i,1)] for i in range(5)] + [[(i,6),(i+1,1)] for i in range(4)]


class Pair(Element):
    n = 2
    table = [[(0,1)],[(1,1)],[(0,-1)]]


@cache
def line(x,j,bits):
    z = type(x)(1)
    for k in range(bits):
        if j >> k & 1:
            z = z*x%P if isinstance(x,int) else z*x
        x = 2*x*x-1
        if isinstance(x,int):
            x %= P
    return z


def leaf(r,j):
    return line(101+(r//4)%21,j//4,8) if j%4 == r%4 else 0


@cache
def parameter(trace,i):
    if trace:
        return Quintic(17+(5*i+j)**2 for j in range(5))
    return Quintic(7+i if i<3 else 17+(i-3)**2)


@cache
def shifted(trace,r,i):
    x = parameter(trace,i+3)
    if r == 1:
        c = prod(parameter(trace,j+3) for j in range(i+1,10))
        return x+c-2*x*c
    return 1-x if r == 2 and i in (6,7) else x


@cache
def circle(trace,i):
    t = parameter(trace,i)
    den = 1+t*t
    inv = den**(P**5-2)
    assert den*inv == Quintic(1)
    return (1-t*t)*inv, 2*t*inv, den**512 if trace else Quintic(1)


@cache
def weight(trace,r,j):
    if r < 3:
        return prod(shifted(trace,r,i) if row(j) >> (9-i) & 1 else 1-shifted(trace,r,i)
                    for i in range(10))
    if r == 3:
        if j not in indices:
            return Quintic(0)
        i,h = indices[j]
        return parameter(trace,i+3)**h
    x,y,s = circle(trace,r-4)
    return s*line(x,j//2,9)*(y if j%2 else 1)


def cleared(i,j):
    return weight(True,i%7,j)[i//7] if i < 35 else leaf(i-35,j)


@cache
def w(i,j):
    if i == 0:
        return int(inactive(j))
    return weight(False,i-1,j)[0] if i < 8 else leaf(i-8,j)


@cache
def dual_weight(j):
    return Pair(sum(43**i*w(i,j) for i in range(8)))


def fold(r,j,dcase):
    a,b = (Pair((23,11)),Pair((31,13))) if dcase else (Pair(23),Pair(31))
    i,t = divmod(j,4)
    s = i%4
    if r < 64:
        return a**t*b**s if j//16 == r else Pair(0)
    if r < 148:
        return a**t*line(101+((r-64)//4)%21,4*(j//16),8) if s == (r-64)%4 else Pair(0)
    d = (r-148)//2
    quarter = pow(4,-1,P)
    if r%2 == 0:
        return dual_weight(4*i+(t+8-d)%4)*quarter if t <= d < t+4 else Pair(0)
    if not s <= d < s+4:
        return Pair(0)
    k = 4*(i//4)+(s+8-d)%4
    z = sum(dual_weight(4*k+h)*a**((4-h)%4) for h in range(4))*quarter
    return a**t*z*quarter


def entry(name,i,j):
    if name == 'Trace':
        return (cleared(i,j)-(cleared(i,1023) if inactive(j) else 0))%P
    if i < 92:
        return w(i,j)
    if name == 'D':
        return fold((i-92)//2,j,True)[i%2]
    z = fold(i-92,j,False)
    assert z[1] == 0
    return z[0]


def check(directory,name,n,height,keep):
    src = (directory/(name+'.lean')).read_text()
    rows,cols = [ast.literal_eval(re.search('def '+tag+' : List ℕ := (.*)',src)[1])
                 for tag in ('rows','columns')]
    lhs = [int(x,16) for x in re.findall('0x[0-9a-f]+',src.split('def rhs')[0])]
    js = [j for j in range(1024) if keep(j)]
    assert len(set(rows)) == len(set(cols)) == len(lhs) == len(rows) == len(cols) == n
    assert max(rows) < height and min(rows) >= 0 and min(cols) >= 0
    if name == 'Trace':
        assert rows == list(range(n))
    for i,z in zip(rows,lhs):
        for k in cols:
            j = js[k]
            z,v = divmod(z,2**72)
            assert v == entry(name,i,j), (name,i,j,v)
        assert not z
    print(name,n*n,'entries agree')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    root = Path(sys.argv[1])
    check(root,'D',319,416,lambda j:j not in indices)
    check(root,'Mask',91,92,lambda j:j not in indices)
    check(root,'Helper',209,254,inactive)
    check(root,'Trace',119,119,common)
