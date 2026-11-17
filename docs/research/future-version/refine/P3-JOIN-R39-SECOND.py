"""Second-fold geometry and bounded arithmetic certificates. --check regenerates.
Each power step uses a symbolic binary-power lemma and two scalar cells.
No concrete stored-domain power or decoding recurrence is normalized.
"""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
import re
qs=list(map(int,re.search(r'def queryNumbers[^\n]*:= \[([^]]+)',(out/'AspisPinnedQueryContinuation.lean').read_text())[1].split(',')))
def rev(n,k):return int(f'{n:0{k}b}'[::-1],2)
def cmul(a,b):return ((a[0]*b[0]-a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
cache={0:(1,0),1:(2,1268011823)}
def cpow(n):
 if n not in cache:cache[n]=cmul(cpow(n//2),cpow(n//2)) if n%2==0 else cmul(cpow(n-1),cache[1])
 return cache[n]
def scalar(raw,z):return f"(by norm_num; exact (ZMod.intCast_eq_intCast_iff' ({raw}) {z} {p}).mpr (by norm_num))"
mods=[];known={0,1};prev='AspisPinnedSecondFoldCertificates'
for i,q in enumerate(qs):
 ns=[2048+8192*rev(q//4*4,18),2048+8192*rev(q//4*4+2,18),4096+16384*rev(q//4*2,17)]
 s=f'import {prev}\nimport AspisPinnedQueryDecode\n'+head+'set_option backward.isDefEq.respectTransparency false\nset_option backward.isDefEq.respectTransparency.types false\nopen AspisCircleGroupOrder\n'
 if i==0:
  s+='theorem CirclePower0 : (g^(0:Nat)).val = (1,0) := by rfl\ntheorem CirclePower1 : (g^(1:Nat)).val = (2,1268011823) := by rw [pow_one]; rfl\n'
 def certify(n):
  global s
  if n in known:return
  pred=n//2 if n%2==0 else n-1;certify(pred);a,b=cpow(pred);c,d=cpow(n)
  s+=f'theorem CirclePower{n} : (g^({n}:Nat)).val = ({c},{d}) := by\n'
  if n%2==0:s+=f'  exact circle_power_even {pred} {a} {b} {c} {d} CirclePower{pred} {scalar(a*a-b*b,c)} {scalar(2*a*b,d)}\n'
  else:s+=f'  exact circle_power_odd {pred} {a} {b} {c} {d} CirclePower{pred} {scalar(a*2-b*1268011823,c)} {scalar(a*1268011823+b*2,d)}\n'
  known.add(n)
 for n in ns:certify(n)
 for j,n in enumerate(ns):
  ix=4*(q//4)+(2 if j==1 else 0) if j<2 else 2*(q//4)
  fn='AspisV7ExactOneFoldDomains.storedFirstLineX18' if j<2 else 'AspisV5FriReleasedLineGeometry.storedLine17X'
  s+=f'theorem SecondGeometry{i:02}X{j} : {fn} ⟨{ix},by omega⟩ = ({cpow(n)[0]} : ZMod AspisCircleGroupOrder.P) := by\n'
  if j<2:s+='  unfold AspisV7ExactOneFoldDomains.storedFirstLineX18 AspisV7ExactOneFoldDomains.line18X AspisV7ExactOneFoldDomains.line18Point AspisCircleGroupOrder.X\n'
  else:s+='  unfold AspisV5FriReleasedLineGeometry.storedLine17X AspisV5FriReleasedLineGeometry.storedLine17Point AspisV5FriExactLineDomains.line17Point AspisCircleGroupOrder.X\n'
  s+=f'  change (g^({n}:Nat)).val.1 = _\n  exact congrArg Prod.fst CirclePower{n}\n#print axioms SecondGeometry{i:02}X{j}\n'
 m=f'AspisPinnedSecondGeometry{i:02}';emit(m,s+end);mods.append(m);prev=m
f=rec/'P3-JOIN-R39-GEOMETRY-MODULES.json';t=json.dumps(mods,indent=2)+'\n'
if check:assert f.read_text()==t
else:f.write_text(t)
print('Validated' if check else 'Generated',len(mods),'geometry modules')
