from math import comb,isqrt,log2
def neglog(n,x,q):return log2(comb(n,q))-log2(comb(x,q))
def stage(n,d,h):
 # floor(7/6 sqrt(1024/(4N)) * n) + 1, N = n if d=255 else n/4
 t=isqrt(49*(256 if d==255 else 1024)*n//36)+1
 ell=(3*t-1)//d
 mono=(ell+1)*(3*t)-d*ell*(ell+1)//2
 def caps(t):
  assert t*t>n*d
  cap=n*(t-d)//(t*t-n*d)
  assert (cap+1)*t*2>=n and (cap+1)*(t*t-n*d)>n*(t-d)
  return cap
 assert mono>6*n
 print('n d threshold ell monomials constraints listCap incidence',n,d,t,ell,mono,6*n,caps(t),(n+t-d-1)//(t-d))
 print('keep old list cap requires floor >=',next(x for x in range(t,t+10000) if caps(x)<=h))
 return t
for n in (2**18,2**19):
 u=stage(4*n,1024,100)
 v=stage(n,255,99)
 k=max((u+3)//4,v)
 print('N',n,'bad support',k-1,'lifted support',4*((k+3)//4))
 for q in [22,24,25,26,27,28]:
  print(q,round(neglog(n,k-1,q),5))
 print('26 q, old cap',neglog(n,9557,26))
 print('max bad for 128, 140,150 bits',*[max(x for x in range(26,25000) if comb(x,26)*2**b<=comb(n,26)) for b in (128,140,150)])
