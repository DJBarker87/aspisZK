"""Generate individual tower-operation and Horner certificates.
No recurrence is normalized. Each norm_num site is ONE eight-limb operation;
each residual limb is checked by the named ZMod integer-cast criterion.
No oracle requests are hashed. --check is an exact regeneration check.
"""
from pathlib import Path
import json,base64,subprocess,sys
out=Path('docs/research/future-version/lean/refine'); rec=Path('docs/research/future-version/refine');check='--check' in sys.argv
record=json.loads(subprocess.check_output(['git','show','ea976ef67b607cd4895de3663cc24d4e05965f87:evidence/aspis-freeze-20261112/devnet/receipts/ASPIS_spend/transfer-settle-recording.json']))
b=base64.b64decode(next(a for a in record['pre']['accounts'] if a['key']=='BXPm4FMDzSz9iyRui6DsMANWeSWhiQnSkRqwYCNgkVYf')['data_base64'])[688:]
rows=[bytes.fromhex(l.split('\t')[1]) for l in (rec/'P3-JOIN-R35-F1B.digests').read_text().splitlines()]
p=2147483647;zero=(0,)*8;one=(1,)+(0,)*7

def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def times(a,b):
 n=len(a)
 if n==1:return (a[0]*b[0],)
 h=n//2;c=times(a[:h],b[:h]);d=times(a[h:],b[h:]);r={2:(-1,),4:(2,1),8:(0,0,1,0)}[n]
 return plus(c,times(d,r))+plus(times(a[:h],b[h:]),times(a[h:],b[:h]))
def reduced(a):return tuple(x%p for x in a)
def challenge(i,k):
 n=int.from_bytes(rows[i],'little');return tuple(n//p**j%p for j in range(k))+(0,)*(8-k)
def wide(a):return tuple(int.from_bytes(b[z:z+4],'little') for z in range(a,a+32,4))
def low(a):return tuple(int.from_bytes(b[z:z+4],'little') for z in range(a,a+16,4))+(0,)*4
def w(a):return '(word '+' '.join(map(str,a))+')'
def seq(xs):return '['+','.join(w(x) for x in xs)+']'
head='''set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
'''
end='end AspisRefine.PinnedArithmetic\n'
def emit(name,s):
 f=out/(name+'.lean')
 if check:assert f.read_text()==s,str(f)
 else:f.write_text(s)
def cell(name,c,x,a):
 raw=plus(c,times(x,a));r=reduced(raw)
 s=f'theorem {name} : {w(c)} + {w(x)} * {w(a)} = {w(r)} := by\n'
 s+='  ext <;> norm_num [word,wideU,qm31R]\n'
 for z,t in zip(raw,r):
  if z!=t:s+=f"  · exact (ZMod.intCast_eq_intCast_iff' ({z}) {t} {p}).mpr (by norm_num)\n"
 return s,r
specs=[]
for i in range(10):specs.append((f'Semantic{i:02}',[low(176+453*i+16*k) for k in range(28)],challenge(3*(15+i)+2,4),dict(offset=176+453*i,coefficient_stride=16,point_pair=3*(15+i)+2)))
for i,(a,pair) in enumerate([(7527,90),(7783,93)]):specs.append((f'Opening{i}',[wide(a+32*k) for k in range(7)],challenge(pair,8),dict(offset=a,coefficient_stride=32,point_pair=pair)))
modules=[];data=[]
for stem,cs,x,meta in specs:
 s='import AspisPinnedArithmeticCertificates\n'+head
 s+=f'def {stem}Coefficients : Fin {len(cs)} → WideExact := !['+','.join(w(c) for c in cs)+']\n'
 s+=f'def {stem}Point : WideExact := {w(x)}\n'
 acc=zero;results={len(cs):zero}
 for i in reversed(range(len(cs))):
  text,acc=cell(stem+f'Cell{i:02}',cs[i],x,acc);s+=text;results[i]=acc
 s+='attribute [local irreducible] horner word\n'
 s+=f'def {stem}Tail{len(cs)} : List WideExact := []\n'
 s+=f'theorem {stem}Horner{len(cs)} : horner {stem}Point {stem}Tail{len(cs)} = {w(zero)} := by rw [{stem}Tail{len(cs)},horner,word]; rfl\n'
 for i in reversed(range(len(cs))):
  s+=f'def {stem}Tail{i} : List WideExact := {w(cs[i])} :: {stem}Tail{i+1}\n'
  s+=f'theorem {stem}Horner{i} : horner {stem}Point {stem}Tail{i} = {w(results[i])} := by\n'
  s+=f'  rw [{stem}Tail{i}]\n  exact horner_step {stem}Point {w(cs[i])} {w(results[i+1])} {w(results[i])} {stem}Tail{i+1} {stem}Horner{i+1} {stem}Cell{i:02}\n'
 s+=f'theorem {stem}Spine : List.ofFn {stem}Coefficients = {stem}Tail0 := by rfl\n'
 s+=f'theorem {stem}Horner : horner {stem}Point (List.ofFn {stem}Coefficients) = {w(acc)} := by\n  rw [{stem}Spine,{stem}Horner0]\n'
 s+=f'theorem {stem}Polynomial : (AspisR1.OpeningPolynomialView.polynomial {stem}Coefficients).eval {stem}Point = {w(acc)} := by\n  rw [polynomial_eval,{stem}Horner]\n'
 s+=f'#print axioms {stem}Horner\n#print axioms {stem}Polynomial\n'
 module='AspisPinnedArithmetic'+stem;modules.append(module);emit(module,s+end)
 data.append(dict(name=stem,coefficients=cs,point=x,value=acc,**meta))
# Check the ten semantic boundaries and the first opening boundary as generation
# diagnostics; these checks are not theorem evidence.
claim=low(155)
for i,d in enumerate(data[:10]):
 bound=reduced(plus(d['coefficients'][0],tuple(sum(c[j] for c in d['coefficients']) for j in range(8))))
 assert bound==(claim if i==0 else tuple(data[i-1]['value']))
assert reduced(plus(data[11]['coefficients'][0],data[11]['coefficients'][4]))==reduced(times((pow(4,-1,p),)+(0,)*7,data[10]['value']))
for name,value in [('P3-JOIN-R36-ARITHMETIC-MODULES.json',modules),('P3-JOIN-R36-ARITHMETIC-DATA.json',data)]:
 path=rec/name;text=json.dumps(value,indent=2)+'\n'
 if check:assert path.read_text()==text
 else:path.write_text(text)
print('Validated' if check else 'Generated',len(modules),'arithmetic modules')
