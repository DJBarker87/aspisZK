"""Reproduce the first independently compiled selector preflight (--check)."""
from pathlib import Path
exec(Path(__file__).with_name('P3-JOIN-R41-GENERATE.py').read_text().split('roots=json.loads')[0])
import hashlib
out=Path('docs/research/future-version/lean/refine')
head='''set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
'''
end='end AspisRefine.PinnedArithmetic\n'
def w(a):return '(word '+' '.join(map(str,a))+')'
def scalar(raw,z):return f"(by norm_num <;> exact (ZMod.intCast_eq_intCast_iff' ({raw}) {z} {p}).mpr (by norm_num))"
def cert(op,a,b,v):
 args=' '.join(map(str,a[:4]+b[:4]+v[:4]))
 if op=='*':raw=times(a,b);h='terminal_mul_cells'
 elif op=='+':raw=plus(a,b);h='terminal_add_cells'
 elif op=='-':raw=tuple(x-y for x,y in zip(a,b));h='terminal_sub_cells'
 return '  exact '+h+' '+args+'\n'+''.join('    '+scalar(x,z)+'\n' for x,z in zip(raw[:4],v[:4]))
def key(op,a,b):return op+';'+','.join(map(str,a))+';'+','.join(map(str,b))
dag=next(r['dag'] for r in json.loads((base/'P3-JOIN-R41-DATA.json').read_text()) if r['tag']=='high00');vs=[];work=[];seen={};cs='import AspisPinnedTerminalCells\n'+head
s='import AspisPinnedTerminalPreflightCells\n'+head+'''attribute [local irreducible] QuadraticAlgebra.instAdd QuadraticAlgebra.instMul
  QuadraticAlgebra.instSub QuadraticAlgebra.instNeg word npowRec
'''
checkpoints=[]
for i,node in enumerate(dag):
 op=node['op'];args=node['args']
 if op=='word':v=tuple(args);cost=0
 else:
  a=vs[args[0]];b=vs[args[1]]
  v=red(times(a,b)) if op=='*' else red(plus(a,b)) if op=='+' else red(tuple(x-y for x,y in zip(a,b)))
  k=key(op,a,b);name='TerminalCell_'+hashlib.sha256(k.encode()).hexdigest()[:16]
  if k not in seen:
   cs+=f'theorem {name} : {w(a)} {op} {w(b)} = {w(v)} := by\n'+cert(op,a,b,v)
   cs+=f'terminal_cell {name} cell_key "{k}"\n#print axioms {name}\n'
   seen[k]=name
  cost=1+sum(work[c] for c in args)
 vs.append(v)
 if cost>=45 or i==len(dag)-1:
  name='TerminalHigh00' if i==len(dag)-1 else f'TerminalHigh00Checkpoint{i}'
  path=','.join(map(str,node['path']))
  s+=f'theorem {name} : terminal_subterm% (R0P.g2High terminalSelector 0) via [{path}] = {w(v)} := by terminal_certificate\n'
  s+=f'terminal_fact {name}\n#print axioms {name}\n'
  checkpoints.append(i);cost=0
 work.append(cost)
s+='terminal_cell TerminalHigh00 cell_key "high;0"\n'
emit('AspisPinnedTerminalPreflightCells',cs+end)
emit('AspisPinnedTerminalHigh00',s+end)
assert seen==json.loads((base/'P3-JOIN-R41-PREFLIGHT-KEYS.json').read_text())
print('cells',len(seen),'checkpoints',checkpoints,'value',vs[-1])
