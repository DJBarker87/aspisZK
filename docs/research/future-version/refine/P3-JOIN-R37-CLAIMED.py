"""Named cells for the six gamma sums and kappa aggregation.
The zero tail is identified explicitly and proved by horner_zero_cell.
No expanded recurrence or aggregate arithmetic is normalized.
"""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
data=json.loads((rec/'P3-JOIN-R36-ARITHMETIC-DATA.json').read_text());n=int.from_bytes(rows[84],'little')%(p**8-1)+1
G=tuple(n//p**j%p for j in range(8));K=challenge(87,8);mods=[];sums=[];Y=[]
def generate(stem,cs,x):
 s='import AspisPinnedClaimedValueCertificates\n'+head
 s+=f'def {stem}Coefficients : Fin {len(cs)} → WideExact := !['+','.join(w(c) for c in cs)+']\n'
 s+=f'def {stem}Point : WideExact := {w(x)}\n'
 acc=zero;results={len(cs):zero}
 for i in reversed(range(len(cs))):
  if acc==zero:
   text=f'theorem {stem}Cell{i:02} : {w(cs[i])} + {w(x)} * {w(zero)} = {w(cs[i])} := horner_zero_cell _ _\n';acc=cs[i]
  else:text,acc=cell(stem+f'Cell{i:02}',cs[i],x,acc)
  s+=text;results[i]=acc
 s+='attribute [local irreducible] horner word\n'
 s+=f'def {stem}Tail{len(cs)} : List WideExact := []\n'
 s+=f'theorem {stem}Horner{len(cs)} : horner {stem}Point {stem}Tail{len(cs)} = {w(zero)} := by rw [{stem}Tail{len(cs)},horner,word]; rfl\n'
 for i in reversed(range(len(cs))):
  s+=f'def {stem}Tail{i} : List WideExact := {w(cs[i])} :: {stem}Tail{i+1}\n'
  s+=f'theorem {stem}Horner{i} : horner {stem}Point {stem}Tail{i} = {w(results[i])} := by\n  rw [{stem}Tail{i}]\n  exact horner_step _ _ _ _ _ {stem}Horner{i+1} {stem}Cell{i:02}\n'
 s+=f'theorem {stem}Spine : List.ofFn {stem}Coefficients = {stem}Tail0 := by rfl\n'
 s+=f'def {stem}Value : WideExact := {w(acc)}\n'
 s+=f'theorem {stem}Horner : horner {stem}Point (List.ofFn {stem}Coefficients) = {stem}Value := by\n  rw [{stem}Value,{stem}Spine,{stem}Horner0]\n'
 s+=f'#print axioms {stem}Horner\n';m='AspisPinnedArithmetic'+stem;emit(m,s+end);mods.append(m);return acc
for i,a in enumerate([4706,5170,5634,6098,6567,7031]):
 cs=[low(a+16*k) for k in range(29)];Y.append(cs);sums.append(generate(f'GammaSum{i}',cs,G))
val=generate('KappaSum',[wide(7495)]+sums,K)
s=''.join('import '+m+'\n' for m in mods)+'import AspisPinnedOpeningBoundaryArithmetic\n'+head
s+='open AspisR1\n'
s+='def PinnedY : Fin 6 → Fin 29 → WideExact := !['+','.join(f'GammaSum{i}Coefficients' for i in range(6))+']\n'
s+=f'def PinnedGamma : WideExact := {w(G)}\ndef PinnedKappa : WideExact := {w(K)}\ndef PinnedC0 : WideExact := {w(wide(7495))}\n'
s+='attribute [local irreducible] horner word\n'
s+='theorem PinnedClaimedValue : JointFunctionalBinding.claimedValue PinnedY PinnedC0 PinnedGamma PinnedKappa = KappaSumValue := by\n  rw [claimed_value_horner]\n'
s+='  have h (j : Fin 6) : horner PinnedGamma (List.ofFn (PinnedY j)) = !['+','.join(f'GammaSum{i}Value' for i in range(6))+'] j := by\n    fin_cases j\n'
for i in range(6):s+=f'    · exact GammaSum{i}Horner\n'
s+='  simp_rw [h]\n  change horner KappaSumPoint (List.ofFn KappaSumCoefficients) = KappaSumValue\n  exact KappaSumHorner\n'
q=(pow(4,-1,p),)+(0,)*7;t,r=cell('FirstBoundaryQuarterCell',zero,q,val);s+=t
assert r==reduced(plus(data[10]['coefficients'][0],data[10]['coefficients'][4]))
s+=f'''theorem FirstOpeningBoundaryJoin : TwoRoundComparison.boundary
    (OpeningPolynomialView.polynomial Opening0Coefficients) = RoundPairing.quarter *
      JointFunctionalBinding.claimedValue PinnedY PinnedC0 PinnedGamma PinnedKappa := by
  rw [Opening0BoundaryValue,PinnedClaimedValue,QuarterValue]
  have h := FirstBoundaryQuarterCell
  rw [show {w(zero)} = (0 : WideExact) from rfl,zero_add] at h
  exact h.symm
#print axioms PinnedClaimedValue
#print axioms FirstOpeningBoundaryJoin
'''
m='AspisPinnedClaimedValue';emit(m,s+end);mods.append(m)
f=rec/'P3-JOIN-R37-CLAIMED-MODULES.json';s=json.dumps(mods,indent=2)+'\n'
if check:assert f.read_text()==s
else:f.write_text(s)
print('Validated' if check else 'Generated',len(mods),'claimed-value arithmetic modules')
