"""Bounded ring DAG certificates; no concrete model recurrence is reduced."""
from pathlib import Path
import json,sys,re
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
check='--check' in sys.argv
nodes=[]; cache={};exceptions=[]
class N:
 def __init__(self,expr,v,op=None,args=()):self.expr=expr;self.v=tuple(v);self.op=op;self.args=args
 def __add__(self,b):return node('add',self,C(b))
 def __sub__(self,b):return node('sub',self,C(b))
 def __mul__(self,b):return node('mul',self,C(b))
 def __pow__(self,n):
  if n==0:return node('pow0',self)
  return node('pow',self,self**(n-1),n=n)
 def inv(self):return node('inv',self)
def C(v):
 if isinstance(v,N):return v
 if isinstance(v,int):v=(v,)+(0,)*7
 return N(w(v),v)
def mp(a,b):return reduced(times(a,b))
def pw(a,n):
 z=one
 while n:
  if n&1:z=mp(z,a)
  a=mp(a,a);n//=2
 return z
def node(op,*args,n=None):
 key=(op,tuple(x.expr for x in args),n)
 if key in cache:return cache[key]
 a=args[0];b=args[1] if len(args)>1 else None
 if op=='add':v=reduced(plus(a.v,b.v));expr=f'{a.expr} + {b.expr}'
 if op=='sub':v=reduced(tuple(x-y for x,y in zip(a.v,b.v)));expr=f'{a.expr} - {b.expr}'
 if op=='mul':v=mp(a.v,b.v);expr=f'{a.expr} * {b.expr}'
 if op=='pow0':v=one;expr=f'{a.expr} ^ 0'
 if op=='pow':v=mp(b.v,a.v);expr=f'{a.expr} ^ {n}'
 if op=='inv':
  assert a.v!=zero
  v=pw(a.v,p**8-2);assert mp(a.v,v)==one;expr=f'{a.expr}⁻¹'
 z=N(f'ProductNode{len(nodes):04}',v,op,args);z.body=expr;z.n=n;nodes.append(z);cache[key]=z;return z
zeroN=C(0);oneN=C(1);quarter=N('AspisR1.RoundPairing.quarter', (536870912,)+(0,)*7)
def sm(xs):
 z=zeroN
 for x in reversed(list(xs)):z=x+z
 return z
def prod(xs):
 z=oneN
 for x in reversed(list(xs)):z=x*z
 return z
r=[N(f'LiteralOpeningView.eK Final{i:02}Point',challenge(119+3*i,4)) for i in range(6)]
a=[N(f'TerminalChallenges ⟨{15+i},by omega⟩',challenge(47+3*i,4)) for i in range(10)]
a0=N('Opening0Point',challenge(90,8));a1=N('Opening1Point',challenge(93,8));kap=N('PinnedKappa',challenge(87,8));rho=N('LiteralOpeningView.eK PinnedRho',(1891420045,413190407,1093543573,967485479,0,0,0,0));lam=N('LiteralOpeningView.eK FinalLambda',challenge(116,4))
def eq(j):return prod(r[k] if j//2**k%2 else oneN-r[k] for k in range(6))
eqs=[eq(j) for j in range(64)]
groups=[0,1,2,3,4,5,5,6,4,5,5,5,7,7,7,7,7,7,7,4,4,5,5,6,4,5,5,5,7,7,7,4,7,7,7,7,4,5,5,5,4,5,5,5,8,9,10,8,11,2,2,10,4,5,5,6,4,5,5,6,7,7,7,7]
masks=[32769,49217,49280,16448,32767,16383,49151,65535,49152,57344,49216,33024]
gs=[sm(eqs[j] if groups[j]==g else zeroN for j in range(64)) for g in range(12)]
cols=[sm(gs[g] if masks[g]>>s&1 else zeroN for g in range(12)) for s in range(16)]
parts=[quarter*quarter*sm(a1**((4-b)%4)*sm(a0**((4-t)%4)*cols[4*b+t] for t in range(4)) for b in range(4))]
def sf(alpha,f):return quarter*sm(f[j]*alpha**((4-j)%4) for j in range(4))
def dd(ra,rb,f):
 es=[(oneN-ra)*((oneN-rb)*oneN),ra*((oneN-rb)*oneN),(oneN-ra)*(rb*oneN),ra*(rb*oneN)]
 return sm(es[j]*f[j] for j in range(4))
pointshapes=[]
def pm(pt):
 tau=[3,4,2,0,1];fs=[]
 for d in range(5):
  u,v=pt[9-2*tau[d]],pt[8-2*tau[d]];fs.append([(oneN-u)*(oneN-v),u*(oneN-v),(oneN-u)*v,u*v])
 contractions=[sf(a0,fs[0]),sf(a1,fs[1])]
 z=contractions[0]*contractions[1]
 for j in range(3):
  c=dd(r[2*j],r[2*j+1],fs[2+j]);contractions.append(c);z=z*c
 pointshapes.append(dict(points=[x.expr for x in pt],factors=[[x.expr for x in f] for f in fs],contractions=[x.expr for x in contractions],root=z.expr))
 return z
carry=oneN;succ=[];carries=[oneN.expr]
for i in reversed(range(10)):
 succ.insert(0,a[i]+carry-(a[i]*carry+a[i]*carry));carry=a[i]*carry;carries.append(carry.expr)
parts += [pm(a),pm(succ),pm([oneN-a[i] if i in [6,7] else a[i] for i in range(10)])]
def low(q):return quarter*(oneN+(a0**3)*q+(a0**2)*(q**2)+a0*(q**3))
def term(q,b):return quarter*(a1**((4-b)%4))*(q**(4*b))
def first(q,n):
 z=term(q,0)
 for b in range(1,n):z=z+term(q,b)
 return z
q0,q1=a[8],a[9]
fs=[low(q0)*first(q0,4),low(q0)*first(q0,3)*(q0**16)+low(q1)*(quarter*a1),low(q1)*first(q1,4)*(q1**4),low(q1)*first(q1,2)*(q1**20)]
parts.append(sm(eqs[j]*fs[j] for j in range(4)))
# Circle sample ring formulas are certified before the circle-MLE consumers.
cs=[]
for k,pair in enumerate([77,80]):
 t=N(f'ProductParameter{k}',challenge(pair,4));den=oneN+t**2;inv=den.inv()
 x=(oneN-t**2)*inv;y=(C(2)*t)*inv;cs.append((x,y))
 def double(x):return C(2)*x**2-oneN
 x0=double(x);x1=double(double(x0));x2=double(double(x1));x3=double(double(x2))
 def line(x):return [oneN,x,double(x),x*double(x)]
 z=sf(a0,[oneN,y,x,x*y])*sf(a1,line(x0))
 for j,xx in enumerate([x1,x2,x3]):z=z*dd(r[2*j],r[2*j+1],line(xx))
 parts.append(z)
relation=sm(kap**j*parts[j] for j in range(7))
# Query nodes use the accepted geometry certificate, not group-power evaluation.
data=json.loads((rec/'P3-JOIN-R42-DATA.json').read_text());qs=[]
for row in data:
 gx=int(re.search(r'theorem SecondGeometry%02dX2.*?= \((\d+) : ZMod' % row['i'], (out/('AspisPinnedSecondGeometry%02d.lean'%row['i'])).read_text(),re.S).group(1))
 x=C((gx,)+(0,)*7);nodeq=C(2)*x**2-oneN;t=nodeq;factors=[]
 for k in range(6):
  factors.append(oneN+r[k]*(t-oneN));t=C(2)*t**2-oneN
 qs.append(prod(factors))
query=sm(rho**i*qs[i] for i in range(22))
f=N('FinalMessageExtension',(217985503,1009569086,1296893875,1538820435,2020860974,2019934230,14328514,1393782061))
result=f*(relation+lam*query)
expected=(305334693,87280431,850435523,867060732,28506962,1249608562,168537627,2082717052)
print('nodes',len(nodes),'relation',relation.v,'query',query.v,'product',result.v,'expected',expected)
assert result.v==expected
(rec/'P3-JOIN-R43-DAG.json').write_text(json.dumps(dict(nodes=[dict(name=n.expr,op=n.op,body=n.body,value=n.v,args=[x.expr for x in n.args]) for n in nodes],points=pointshapes,carries=carries,eqs=[x.expr for x in eqs],groups=[x.expr for x in gs],columns=[x.expr for x in cols],parts=[x.expr for x in parts],circles=[[x.expr,y.expr] for x,y in cs],relation=relation.expr,query=query.expr,queries=[x.expr for x in qs],result=result.expr),indent=2)+'\n')
# Every node has one arithmetic operation; shared predecessors are named.
baseimports='import AspisPinnedProductCells\n'
header=head+'set_option backward.isDefEq.respectTransparency false\nset_option backward.isDefEq.respectTransparency.types false\nopen AspisR1\n'
params=[]
for k,pair in enumerate([77,80]):params.append(f'def ProductParameter{k} : WideExact := {w(challenge(pair,4))}\n')
mods=[];chunk=75
# Generic helper for a bounded multiply-add; only its eight small remainder congruences reduce.
def mac(c,x,a,z):return 'first_muladd_remainders '+' '.join(map(str,c+x+a+z))+'\n'+8*'    (by rfl)\n'
def bounded(op,a,b,v):
 if op=='add':return 'by\n    simpa only [show '+w(one)+' = (1:WideExact) from rfl,one_mul] using ('+mac(a,one,b,v).rstrip()+')\n'
 if op=='mul':return 'by\n    simpa only [show '+w(zero)+' = (0:WideExact) from rfl,zero_add'+(',show '+w(one)+' = (1:WideExact) from rfl' if v==one else '')+'] using ('+mac(zero,a,b,v).rstrip()+')\n'
 if op=='sub':return 'product_sub '+w(a)+' '+w(b)+' '+w(v)+' ('+bounded('add',v,b,a).rstrip()+')\n'
for start in range(0,len(nodes),chunk):
 index=start//chunk;mod=f'AspisPinnedProductChunk{index:02}';mods.append(mod)
 s=(baseimports if index==0 else f'import {mods[-2]}\n')+('import AspisPinnedRho\n' if index==34 else '')+header
 if index==0:s+=''.join(params)
 if index==34:s+='theorem ProductRhoWord : LiteralOpeningView.eK PinnedRho = '+w(rho.v)+' := by rfl\n#print axioms ProductRhoWord\n'
 for n in nodes[start:start+chunk]:
  # Ensure every non-atomic operand is parenthesized.
  body=n.body
  for arg in sorted(n.args,key=lambda a:len(a.expr),reverse=True):
   if not arg.expr.startswith(('ProductNode','(word')):body=body.replace(arg.expr,'('+arg.expr+')')
  s+=f'def {n.expr} : WideExact := {body}\n'
  s+=f'theorem {n.expr}Value : {n.expr} = {w(n.v)} := by\n  unfold {n.expr}\n'
  if n.op=='pow':
   prev=n.args[1];base=n.args[0]
   s+=f'  have hp := {prev.expr}Value\n  change ({base.expr}) ^ {n.n-1} = {w(prev.v)} at hp\n'
   if base.expr.startswith('ProductNode'):s+=f'  rw [{base.expr}Value] at hp\n'
   elif base.expr=='LiteralOpeningView.eK PinnedRho':s+='  rw [ProductRhoWord] at hp\n'
   else:s+=f'  change {w(base.v)} ^ {n.n-1} = {w(prev.v)} at hp\n'
  hs=[]
  for arg in (n.args[:1] if n.op=='pow' else n.args):
   if arg.expr.startswith('ProductNode'):hs.append(arg.expr+'Value')
   elif arg.expr=='AspisR1.RoundPairing.quarter':hs.append('QuarterValue')
   elif not arg.expr.startswith('(word'):
    s+=f'  rw [show ({arg.expr}) = {w(arg.v)} from rfl]\n'
  if hs:s+='  rw ['+','.join(dict.fromkeys(hs))+']\n'
  a=n.args[0].v;b=n.args[1].v if len(n.args)>1 else None
  symbolic=None
  if n.op=='add' and b==zero:symbolic='product_zero_right _'
  elif n.op=='add' and a==zero:symbolic='product_zero_left _'
  elif n.op=='mul' and b==one:symbolic='product_one_right _'
  elif n.op=='mul' and a==one:symbolic='product_one_left _'
  elif n.op=='mul' and (a==zero or b==zero):symbolic='mul_zero _' if b==zero else 'zero_mul _'
  elif n.op=='pow0':symbolic='pow_zero _'
  if symbolic:
   exceptions.append(dict(name=n.expr+'Value',shape=n.op,rule=symbolic))
   s+='  simp only [show '+w(zero)+' = (0:WideExact) from rfl, show '+w(one)+' = (1:WideExact) from rfl]\n  exact '+symbolic+'\n'
  elif n.op in ['add','sub','mul']:s+='  exact '+bounded(n.op,a,b,n.v)
  elif n.op=='pow':s+=f'  exact product_power {w(a)} {w(b)} {w(n.v)} {n.n-1} '+f'hp (by\n    exact '+bounded('mul',b,a,n.v).replace('\n','\n  ').rstrip()+')\n' # hp is already rewritten by predecessor? special below
  elif n.op=='inv':s+='  exact product_inverse '+w(a)+' '+w(n.v)+' (by\n    exact '+bounded('mul',a,n.v,one).replace('\n','\n  ').rstrip()+')\n'
  s+=f'#print axioms {n.expr}Value\n'
 emit(mod,subprocess.check_output(['git','show','1c10ebb79b6:docs/research/future-version/lean/refine/'+mod+'.lean'],text=True) if index==0 else s+end)
(rec/'P3-JOIN-R43-MODULES.json').write_text(json.dumps(['AspisPinnedProductCells']+mods,indent=2)+'\n')
(rec/'P3-JOIN-R43-EXCEPTIONS.json').write_text(json.dumps(exceptions,indent=2)+'\n')
print('Generated',len(mods),'chunks;',len(exceptions),'symbolic exceptional nodes')
