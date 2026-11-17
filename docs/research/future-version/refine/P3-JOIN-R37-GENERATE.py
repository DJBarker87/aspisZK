"""Final recurrence certificates, each cell one tower operation.
Exceptional zero multipliers use symbolic zero laws, never numeral reduction.
--check regenerates every byte and validates the stored certificate offsets.
The recorded row-33 message is a diagnostic input, not an assumed model join.
"""
from pathlib import Path
import json,re,sys
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
requests={}
for f in out.glob('AspisPinnedPairs*.lean'):
 for i,ns in re.findall(r'def request(\d+) : Bytes := \(octets \[([^]]+)\]',f.read_text()):requests[int(i)]=bytes(map(int,ns.split(',')))
def parse_w(bs):return tuple(int.from_bytes(bs[j:j+4],'little') for j in range(0,32,4))
def subcell(n,a,b):
 raw=tuple(x-y for x,y in zip(a,b));r=reduced(raw)
 s=f'theorem {n} : {w(a)} - {w(b)} = {w(r)} := by\n  ext <;> norm_num [word]\n'
 for z,t in zip(raw,r):
  if z!=t:s+=f"  · exact (ZMod.intCast_eq_intCast_iff' ({z}) {t} {p}).mpr (by norm_num)\n"
 return s,r
# Row 33 is the internally computed claims frame. Its recorded bytes are
# retained as explicit constants pending the independent derived33 join.
claims=requests[115][38:];assert len(claims)==64
claimS=parse_w(claims[:32]);rhs2=parse_w(claims[32:]);lam=challenge(116,4)
s,initial=cell('FinalInitialCell',claimS,lam,rhs2)
mods=[];summary=[]
name='AspisPinnedFinalInitial'
t='import AspisPinnedFinalRecurrence\n'+head
t+=f'def FinalClaimS : WideExact := {w(claimS)}\ndef FinalRhs2 : WideExact := {w(rhs2)}\ndef FinalLambda : QM31Exact := {w(lam)}.re\ndef FinalInitial : WideExact := {w(initial)}\n'
t+=s+f'theorem FinalInitialValue : FinalClaimS + AspisR1.LiteralOpeningView.eK FinalLambda * FinalRhs2 = FinalInitial := by\n  exact FinalInitialCell\n#print axioms FinalInitialValue\n'
emit(name,t+end);mods.append(name)
current=initial
for i in range(6):
 pair=118+3*i;payload=requests[pair][38:];offset=55431+64*i
 assert payload==b[offset:offset+64]
 c0=parse_w(payload[:32]);c2=parse_w(payload[32:]);x=challenge(pair+1,4)
 stem=f'Final{i:02}';s='import AspisPinnedFinalRecurrence\n'+head
 s+=f'def {stem}Point : QM31Exact := {w(x)}.re\ndef {stem}Constant : WideExact := {w(c0)}\ndef {stem}Quadratic : WideExact := {w(c2)}\ndef {stem}Claim : WideExact := {w(current)}\n'
 text,a=subcell(stem+'Subtract0',current,c0);s+=text
 text,bb=subcell(stem+'Subtract1',a,c0);s+=text
 text,c=subcell(stem+'Subtract2',bb,c2);s+=text
 text,d=cell(stem+'Inner',c,x,c2);s+=text
 text,z=cell(stem+'Outer',c0,x,d);s+=text
 s+=f'def {stem}Result : WideExact := {w(z)}\n'
 s+=f'theorem {stem}Update : AspisFuture.StageD.nextClaim AspisR1.LiteralOpeningView.eK {stem}Claim\n    ({stem}Point,{stem}Constant,{stem}Quadratic) = {stem}Result := by\n'
 s+=f'  exact next_claim_cells _ _ _ _ _ _ _ _ _ _ {stem}Subtract0 {stem}Subtract1 {stem}Subtract2 {stem}Inner {stem}Outer\n'
 s+=f'#print axioms {stem}Update\n';m='AspisPinnedArithmetic'+stem;emit(m,s+end);mods.append(m)
 summary.append(dict(name=stem,certificate_offset=offset,absorb_pair=pair,point_pair=pair+1,claim=current,c0=c0,c2=c2,point=x,value=z));current=z
s='import AspisPinnedFinalInitial\n'+''.join('import '+m+'\n' for m in mods[1:])+head
s+='open AspisFuture.StageD AspisR1\n'
s+='def FinalRounds := ['+','.join(f'(Final{i:02}Point,Final{i:02}Constant,Final{i:02}Quadratic)' for i in range(6))+']\n'
s+='theorem FinalRoundsLength : FinalRounds.length = 6 := by rfl\n'
s+='attribute [local irreducible] nextClaim\n'
s+='theorem FinalClaimValue : finalClaim LiteralOpeningView.eK FinalRounds FinalInitial = Final05Result := by\n  unfold FinalRounds\n'
for i in range(6):
 prev='FinalInitial' if i==0 else f'Final{i-1:02}Result'
 s+=f'  rw [show {prev} = Final{i:02}Claim from rfl]\n'
 s+=f'  rw [finalClaim]\n  rw [show nextClaim LiteralOpeningView.eK _ (Final{i:02}Point,Final{i:02}Constant,Final{i:02}Quadratic) = Final{i:02}Result from Final{i:02}Update]\n'
s+='  rw [finalClaim]\n#print axioms FinalRoundsLength\n#print axioms FinalClaimValue\n'
m='AspisPinnedFinalClaim';emit(m,s+end);mods.append(m)
for name,obj in [('P3-JOIN-R37-MODULES.json',mods),('P3-JOIN-R37-FINAL-DATA.json',dict(claimS=claimS,rhs2=rhs2,lam=lam,initial=initial,rounds=summary,result=current))]:
 f=rec/name;t=json.dumps(obj,indent=2)+'\n'
 if check:assert f.read_text()==t
 else:f.write_text(t)
print('Validated' if check else 'Generated',len(mods),'final arithmetic modules')
