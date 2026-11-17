"""Reproduce bounded terminal cells and symbolic checkpoints (--check).
The DAG is untrusted generation data. Lean checks every scalar cell and every
structural checkpoint. Powers and zero products use named symbolic lemmas.
"""
from pathlib import Path
import json,hashlib,sys
base=Path(__file__).resolve().parent;out=base.parent/'lean/refine';check='--check' in sys.argv
p=2147483647;zero=(0,)*8;one=(1,)+(0,)*7

def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def times(a,b):
 n=len(a)
 if n==1:return (a[0]*b[0],)
 h=n//2;c=times(a[:h],b[:h]);d=times(a[h:],b[h:]);r={2:(-1,),4:(2,1),8:(0,0,1,0)}[n]
 return plus(c,times(d,r))+plus(times(a[:h],b[h:]),times(a[h:],b[:h]))
def red(a):return tuple(x%p for x in a)
def power(a,n):
 if n==0:return one
 if n%2==0:return red(times(power(a,n//2),power(a,n//2)))
 return red(times(power(a,n-1),a))
def w(a):return '(word '+' '.join(map(str,a))+')'
def digits(a):return ','.join(map(str,a))
def key(op,a,b=None):return op+';'+digits(a)+((';'+str(b)) if op=='pow' else (';'+digits(b) if b is not None else ''))
def name(k):return 'TerminalCell_'+hashlib.sha256(k.encode()).hexdigest()[:16]
def scalar(raw,z):
 if raw==z:return '(by norm_num)'
 return f"(by norm_num; exact (ZMod.intCast_eq_intCast_iff' ({raw}) {z} {p}).mpr (by norm_num))"
head='''set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
'''
end='end AspisRefine.PinnedArithmetic\n'
opacity='''attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
'''
def emit(n,s):
 f=out/(n+'.lean')
 if check:assert f.read_text()==s,n
 else:f.write_text(s)

roots=json.loads((base/'P3-JOIN-R41-DATA.json').read_text())
preflight=json.loads((base/'P3-JOIN-R41-PREFLIGHT-KEYS.json').read_text())
cells=dict(preflight);decls=[];values={};knownCuts={}

def certify(op,a,b,v):
 k=key(op,a,b);nm=name(k)
 if k in cells:return nm
 assert a[4:]==zero[4:]
 if op not in ('pow','neg'):assert b[4:]==zero[4:]
 if op=='pow':
  if b==0:proof='  exact terminal_pow_zero _\n'
  elif b==1:proof='  rw [pow_one]\n'
  else:
   n=b//2 if b%2==0 else b-1;av=power(a,n)
   pn=certify('pow',a,n,av)
   bv=av if b%2==0 else a
   cn=certify('*',av,bv,v)
   proof=f'  exact terminal_power_{"even" if b%2==0 else "odd"} {w(a)} {w(av)} {w(v)} {n} {pn} {cn}\n'
  lhs=f'{w(a)} ^ ({b}:Nat)'
 elif op=='neg':
  sub=certify('-',zero,a,v)
  proof=f'  simpa only [terminal_word_zero,zero_sub] using {sub}\n';lhs=f'-{w(a)}'
 else:
  lhs=f'{w(a)} {op} {w(b)}'
  if op=='*' and a==zero:proof='  exact terminal_zero_mul _\n'
  elif op=='*' and b==zero:proof='  exact terminal_mul_zero _\n'
  else:
   raw=times(a,b) if op=='*' else plus(a,b) if op=='+' else tuple(x-y for x,y in zip(a,b))
   helper={'*':'terminal_mul_cells','+':'terminal_add_cells','-':'terminal_sub_cells'}[op]
   proof='  exact '+helper+' '+' '.join(map(str,a[:4]+b[:4]+v[:4]))+'\n'
   proof+=''.join('    '+scalar(r,z)+'\n' for r,z in zip(raw[:4],v[:4]))
 cells[k]=nm
 decls.append(f'theorem {nm} : {lhs} = {w(v)} := by\n'+proof+f'terminal_cell {nm} cell_key "{k}"\n#print axioms {nm}\n')
 return nm

for root in roots:
 vs=[]
 for node in root['dag']:
  op=node['op'];args=node['args']
  if op=='word':v=tuple(args)
  elif op in ('high','low','pattern','lane'):v=knownCuts[f'{op};{args[0]}']
  else:
   a=vs[args[0]];b=args[1] if op=='pow' else (vs[args[1]] if len(args)>1 else None)
   if op=='*':v=red(times(a,b))
   elif op=='+':v=red(plus(a,b))
   elif op=='-':v=red(tuple(x-y for x,y in zip(a,b)))
   elif op=='neg':v=red(tuple(-x for x in a))
   elif op=='pow':v=power(a,b)
   else:raise ValueError(op)
   certify(op,a,b,v)
  vs.append(v)
 values[root['tag']]=vs
 if root['tag']=='outer':baseDeclCount=len(decls)
 if root['tag'].startswith(('high','low','pattern','main')):
  tag=root['tag'];kind='lane' if tag.startswith('main') else ''.join(c for c in tag if c.isalpha())
  knownCuts[kind+';'+str(int(''.join(c for c in tag if c.isdigit())))]=vs[-1]
assert values['outer'][-1]==(97765112,1541802242,1682355918,66352639,0,0,0,0),values['outer'][-1]

mods=[];previous='AspisPinnedTerminalPreflightCells'
for i in range(0,baseDeclCount,80):
 n=f'AspisPinnedTerminalNumeric{i//80:03}'
 emit(n,f'import {previous}\n'+head+''.join(decls[i:min(i+80,baseDeclCount)])+end)
 previous=n;mods.append(n)
previousCells=previous
extraCells=None
for i in range(baseDeclCount,len(decls),80):
 n=f'AspisPinnedTerminalNumericExtra{(i-baseDeclCount)//80:03}'
 emit(n,f'import {previous}\n'+head+''.join(decls[i:i+80])+end)
 previous=n;extraCells=n;mods.append(n)
previous='AspisPinnedTerminalHigh00'
summary=[]
copyRoots=[r for r in roots if r['tag'].startswith('copy')]
proofRoots=[r for r in roots if not r['tag'].startswith('copy')]
index=next(i for i,r in enumerate(proofRoots) if r['tag']=='main28')
proofRoots[index:index]=copyRoots
for root in proofRoots:
 tag=root['tag']
 if tag=='high00':continue
 label=tag[0].upper()+tag[1:];n='AspisPinnedTerminal'+label
 imports=f'import {previous}\n'
 if previous=='AspisPinnedTerminalHigh00':imports+=f'import {previousCells}\n'
 if tag=='copyPV0':
  imports+='import AspisPinnedTerminalCopyArguments\n'
  if extraCells:imports+=f'import {extraCells}\n'
 s=imports+head+opacity+root['attributes']
 if tag=='main28':
  s+='attribute [local irreducible] R0P.copyResidual TerminalCopyRow\n'
  s+=f'theorem TerminalCopyResidual : R0P.copyResidual TerminalCopyRow (PinnedY 0 26) (TerminalChallenges 1) = {w(values[tag][-2])} := by\n'
  s+='  rw [terminal_copy_residual_shape,TerminalCopyPV0,TerminalCopyPV1,TerminalCopyPW0,TerminalCopyPW1,TerminalCopyCV0,TerminalCopyCV1,TerminalCopyCW0,TerminalCopyCW1]\n  terminal_certificate\n'
  s+='#print axioms TerminalCopyResidual\n'
  s+=f'theorem TerminalMain28 : terminalLane 28 = {w(values[tag][-1])} := by\n'
  s+='  rw [terminal_copy_lane_shape,TerminalCopyActive,TerminalCopyResidual]\n  terminal_certificate\n'
  s+='terminal_fact TerminalMain28\nterminal_cell TerminalMain28 cell_key "lane;28"\n#print axioms TerminalMain28\n'
  emit(n,s+end);mods.append(n);previous=n
  summary.append(dict(tag=tag,module=n,root_value=values[tag][-1],nodes=len(root['dag']),checkpoints=2))
  continue
 blocks=[]
 work=[];count=0
 for i,node in enumerate(root['dag']):
  op=node['op'];args=node['args']
  children=[] if op in ('word','high','low','pattern','lane') else args[:1] if op in ('pow','neg') else args
  cost=(0 if op in ('word','high','low','pattern','lane') else 1)+sum(work[c] for c in children)
  if cost>=45 or i==len(root['dag'])-1:
   nm='Terminal'+label if i==len(root['dag'])-1 else f'Terminal{label}Checkpoint{i}'
   path=','.join(map(str,node['path']))
   blocks.append(f'theorem {nm} : terminal_subterm% ({root["term"]}) via [{path}] = {w(values[tag][i])} := by terminal_certificate\n'+f'terminal_fact {nm}\n#print axioms {nm}\n')
   cost=0;count+=1
  work.append(cost)
 registration=''
 if tag.startswith(('high','low','pattern','main')):
  kind='lane' if tag.startswith('main') else ''.join(c for c in tag if c.isalpha())
  ix=int(''.join(c for c in tag if c.isdigit()))
  registration=f'terminal_cell Terminal{label} cell_key "{kind};{ix}"\n'
 if len(blocks)>96:
  partprev=previous
  for j in range(0,len(blocks),64):
   part=n+f'Part{j//64:02}'
   body=f'import {partprev}\n'+head+opacity+root['attributes']+''.join(blocks[j:j+64])
   if j+64>=len(blocks):body+=registration
   emit(part,body+end);mods.append(part);partprev=part
  emit(n,f'import {partprev}\n#print axioms AspisRefine.PinnedArithmetic.Terminal{label}\n')
 else:emit(n,s+''.join(blocks)+registration+end)
 mods.append(n);previous=n
 summary.append(dict(tag=tag,module=n,root_value=values[tag][-1],nodes=len(root['dag']),checkpoints=count))
for fn,data in [('P3-JOIN-R41-MODULES.json',mods),('P3-JOIN-R41-SUMMARY.json',summary)]:
 text=json.dumps(data,indent=2)+'\n';fp=base/fn
 if check:assert fp.read_text()==text
 else:fp.write_text(text)
print('Checked' if check else 'Generated',len(decls),'bounded cells,',len(mods),'modules; terminal value',values['outer'][-1])
