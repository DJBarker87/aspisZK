"""Exact fixed-support and decoder sensitivity calculations for larger domains."""
from fractions import Fraction as F
from math import comb, isqrt, log2

def stage(n,d,nominal,m):
    t=1+isqrt(n*nominal*(2*m+1)**2//(4*m*m))
    ell=(m*t-1)//d
    assert (ell+1)*m*t-d*ell*(ell+1)//2>n*m*(m+1)//2
    assert t*t>n*d
    return t,n*(t-d)//(t*t-n*d)

def screen(d,q,m):
    N=1<<d
    initial,li=stage(4*N,1024,1024,m)
    final,lf=stage(N,255,256,m)
    support=max((initial+3)//4,final)-1
    query=F(comb(support,q),comb(N,q))
    trials=160
    pairs=(1025*li+256*lf)*trials
    bank=F(29*1025*li+5*256*lf,2**trials)+F(16*pairs,2**496)
    p=2**31-1
    residual=(q-1)**2*(F(1,p**5)+F(1,2**256))
    print(d,q,m,initial,final,li,lf,support,*[round(-log2(x),5) for x in
          [query,residual,bank,2*query+residual+bank]])

if __name__=='__main__':
    print('depth q multiplicity t0 t1 list0 list1 support query residual bank partial')
    for d,q,m in [(19,25,3),(21,21,3),(22,19,3),(22,19,5),(22,20,3),(23,18,5),(24,17,5)]:
        screen(d,q,m)
