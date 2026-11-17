"""Six bounded finite-fold levels of the stored 64-element final message.
Each level reuses an opaque predecessor. Every delta and multiply-add gets a
named cell; the unbounded index tail is discharged by finite_fold.
"""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
source=Path('docs/research/future-version/refine/P3-JOIN-R37-GENERATE.py').read_text();exec(source[source.index('def subcell('):source.index('# Row 33')])
data=json.loads((rec/'P3-JOIN-R37-FINAL-DATA.json').read_text());mods=[]
vs=[wide(8007+32*i) for i in range(64)]
s='import AspisPinnedFoldCertificates\n'+head
s+='def FinalMessageValues : Fin 64 → WideExact := !['+','.join(w(c) for c in vs)+']\n'
emit('AspisPinnedFinalMessageValues',s+end);mods.append('AspisPinnedFinalMessageValues')
for i,d in enumerate(data['rounds']):
 old='FinalMessageValues' if i==0 else f'FinalFold{i-1}Values';stem=f'FinalFold{i}';x=tuple(d['point']);us=[]
 s=f'import {mods[-1]}\nimport AspisPinnedArithmeticFinal{i:02}\nimport AspisPinnedFiniteIndexCertificates\n'+head
 for j in range(len(vs)//2):
  a,c=vs[2*j],vs[2*j+1]
  text,delta=subcell(stem+f'Delta{j:02}',c,a);s+=text
  text,z=cell(stem+f'Cell{j:02}',a,x,delta);s+=text;us.append(z)
 s+=f'def {stem}Values : Fin {len(us)} → WideExact := !['+','.join(w(z) for z in us)+']\n'
 for j,v in enumerate(vs):
  s+=f'theorem {stem}Input{j:02} : {old} ⟨{j},by omega⟩ = {w(v)} := by rfl\n'
 for j,v in enumerate(us):
  s+=f'theorem {stem}Output{j:02} : {stem}Values ⟨{j},by omega⟩ = {w(v)} := by rfl\n'
 s+=f'theorem {stem}PointValue : AspisR1.LiteralOpeningView.eK Final{i:02}Point = {w(x)} := by rfl\n'
 for j in range(len(us)):
  s+=f'theorem {stem}Index{j:02} : {old} ⟨{2*j},by omega⟩ + AspisR1.LiteralOpeningView.eK Final{i:02}Point * ({old} ⟨{2*j+1},by omega⟩ - {old} ⟨{2*j},by omega⟩) = {stem}Values ⟨{j},by omega⟩ := by\n'
  s+=f'  rw [{stem}Input{2*j:02},{stem}Input{2*j+1:02},{stem}Output{j:02},{stem}PointValue]\n'
  s+=f'  exact fold_cell _ _ _ _ _ {stem}Delta{j:02} {stem}Cell{j:02}\n'
 s+=f'attribute [local irreducible] {old} {stem}Values\n'
 s+=f'def {stem}Predicate (j : Fin {len(us)}) : Prop := {old} ⟨2*j.val,by omega⟩ + AspisR1.LiteralOpeningView.eK Final{i:02}Point * ({old} ⟨2*j.val+1,by omega⟩ - {old} ⟨2*j.val,by omega⟩) = {stem}Values j\n'
 if len(us)>8:
  for g in range(len(us)//8):
   s+=f'theorem {stem}Group{g} : ∀ j : Fin 8, {stem}Predicate ⟨{8*g}+j.val,by omega⟩ := by\n  intro j\n  fin_cases j\n'
   for j in range(8):s+=f'  · exact {stem}Index{8*g+j:02}\n'
  s+=f'theorem {stem}All : ∀ j, {stem}Predicate j := by\n  apply all_fin{len(us)}_chunks\n  intro g\n  fin_cases g\n'
  for g in range(len(us)//8):s+=f'  · exact {stem}Group{g}\n'
 else:
  s+=f'theorem {stem}All : ∀ j, {stem}Predicate j := by\n  intro j\n  fin_cases j\n'
  for j in range(len(us)):s+=f'  · exact {stem}Index{j:02}\n'
 s+=f'theorem {stem}Stage : AspisFuture.StageD.fold (AspisR1.LiteralOpeningView.eK Final{i:02}Point)\n    (finiteValues {old}) = finiteValues {stem}Values := by\n  exact finite_fold (K := WideExact) (n := {len(us)}) (AspisR1.LiteralOpeningView.eK Final{i:02}Point) {old} {stem}Values {stem}All\n'
 s+=f'#print axioms {stem}Stage\n';m='AspisPinnedArithmetic'+stem;emit(m,s+end);mods.append(m);vs=us
s='import AspisPinnedArithmeticFinalFold5\nimport AspisPinnedFinalClaim\n'+head
s+='open AspisR1 AspisFuture.StageD\n'
s+=f'def FinalMessageExtension : WideExact := {w(vs[0])}\n'
s+='theorem FinalMessageFold : foldAll LiteralOpeningView.eK (FinalRounds.map Prod.fst)\n    (AspisAcceptance.natVec FinalMessageValues) 0 = FinalMessageExtension := by\n'
s+='  change foldAll LiteralOpeningView.eK (FinalRounds.map Prod.fst) (finiteValues FinalMessageValues) 0 = _\n  unfold FinalRounds\n  simp only [List.map_cons,List.map_nil]\n'
for i in range(6):s+=f'  rw [foldAll,FinalFold{i}Stage]\n'
s+='  rw [foldAll]\n  rfl\n#print axioms FinalMessageFold\n';m='AspisPinnedFinalMessageFold';emit(m,s+end);mods.append(m)
f=rec/'P3-JOIN-R37-FOLD-MODULES.json';s=json.dumps(mods,indent=2)+'\n'
if check:assert f.read_text()==s
else:f.write_text(s)
print('Validated' if check else 'Generated',len(mods),'final-message fold modules')
