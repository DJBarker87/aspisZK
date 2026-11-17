"""Reconstruct first-fold channels algebraically, then certify the 22 cubics.
--check checks exact regeneration. The inverse itself is never evaluated.
"""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
# One bounded subtraction of eight base-field coordinates.
def subcell(name,a,b):
 raw=tuple(x-y for x,y in zip(a,b));r=reduced(raw)
 s=f'theorem {name} : {w(a)} - {w(b)} = {w(r)} := by\n  ext <;> norm_num [word,wideU,qm31R]\n'
 for z,v in zip(raw,r):
  if z!=v:s+=f"  · exact (ZMod.intCast_eq_intCast_iff' ({z}) {v} {p}).mpr (by norm_num)\n"
 return s,r
ordinary=cell
exceptions=[]
def cell(name,c,x,a):
 if a==zero:
  exceptions.append(name)
  return f'theorem {name} : {w(c)} + {w(x)} * {w(a)} = {w(c)} := by\n  exact horner_zero_cell _ _\n',c
 if name.startswith('First00Fold'):return ordinary(name,c,x,a)
 raw=plus(c,times(x,a));v=reduced(raw);args=' '.join(map(str,c+x+a+v))
 return f'theorem {name} : {w(c)} + {w(x)} * {w(a)} = {w(v)} := by\n  exact first_muladd_remainders {args}\n'+8*'    (by norm_num)\n',v
def add(a,b):return reduced(plus(a,b))
summary=json.loads((rec/'P3-JOIN-R42-DATA.json').read_text());mods=[]
extra='''set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisRefine.Pinned AspisRefine.PinnedCertificates
attribute [local irreducible] proofBytes words
'''
for row in summary:
 i=row['i'];q=row['q'];cs=[tuple(c) for c in row['coefficients']];vs=[tuple(v) for v in row['slots']];val=tuple(row['value']);stem=f'First{i:02}Fold'
 s='import AspisPinnedFirstEvaluationCertificates\n'+('import AspisPinnedFirstIntegerCells\n' if i>0 else '')+''.join(f'import AspisPinnedFirst{i:02}Slot{t}\n' for t in range(4))+f'import AspisPinnedFirstGeometry{i:02}\nimport AspisPinnedSecondValue{i:02}\n'+head+extra
 s+='open AspisV5FriConcreteEncoderCommutation\n'
 s+=f'def {stem}Coefficients : Fin 4 → WideExact := !['+','.join(w(v) for v in cs)+']\n'
 s+=f'def {stem}Fibre : Fin 4 → WideExact := !['+','.join(w(v) for v in vs)+']\n'
 s+=f'theorem {stem}Words : FirstFold.fibre\n    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK\n      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)\n    ⟨{q},by omega⟩ = {stem}Fibre := by\n  funext t\n  fin_cases t\n'
 for t in range(4):s+=f'  · exact First{i:02}Slot{t}Actual\n'
 xw=[(row['y'],)+(0,)*7,((p-row['y'])%p,)+(0,)*7,(row['x'],)+(0,)*7]
 for j in range(2):
  txt,z=cell(stem+f'Plus{j}',cs[j],xw[2],cs[j+2]);s+=txt
  txt,prod=cell(stem+f'Product{j}',zero,xw[2],cs[j+2]);s+=txt
  txt,_=subcell(stem+f'Minus{j}',cs[j],prod);s+=txt
 ap=add(cs[0],times(xw[2],cs[2]));bp=add(cs[1],times(xw[2],cs[3]))
 am=reduced(tuple(a-b for a,b in zip(cs[0],times(xw[2],cs[2]))));bm=reduced(tuple(a-b for a,b in zip(cs[1],times(xw[2],cs[3]))))
 for j,(aa,xx,bb) in enumerate([(ap,xw[0],bp),(ap,xw[0],bp),(am,xw[1],bm),(am,xw[1],bm)]):
  if j%2==0:txt,z=cell(stem+f'Evaluation{j}',aa,xx,bb);s+=txt
  else:
   txt,prod=cell(stem+f'EvalProduct{j}',zero,xx,bb);s+=txt
   txt,z=subcell(stem+f'Evaluation{j}',aa,prod);s+=txt
  assert z==vs[j]
 # Negation of a base word is a single bounded scalar cell.
 y=row['y'];ny=(p-y)%p
 s+=f'theorem {stem}NegY : -{w(xw[0])} = {w(xw[1])} := by\n  exact first_neg_base {y} {ny} ((ZMod.intCast_eq_intCast_iff\' ({-y}) {ny} {p}).mpr (by norm_num))\n'
 s+=f'theorem {stem}Evaluation : FirstFold.fibreEvaluate ⟨{q},by omega⟩ {stem}Coefficients = {stem}Fibre := by\n'
 s+=f'  unfold {stem}Coefficients\n  rw [first_evaluate_coordinates _ _ _ _ _ _ _ _ FirstGeometry{i:02}X FirstGeometry{i:02}Y {stem}NegY]\n  rw [{stem}Plus0,{stem}Plus1]\n'
 for j in range(2):
  s+=f'  have p{j} : {w(xw[2])} * {w(cs[j+2])} = {w(reduced(times(xw[2],cs[j+2])))} := by simpa only [show {w(zero)} = (0:WideExact) from rfl,zero_add] using {stem}Product{j}\n'
 s+=f'  rw [p0,p1,{stem}Minus0,{stem}Minus1]\n'
 for j,(xx,bb) in [(1,(xw[0],bp)),(3,(xw[1],bm))]:
  prod=reduced(times(xx,bb))
  s+=f'  have ep{j} : {w(xx)} * {w(bb)} = {w(prod)} := by simpa only [show {w(zero)} = (0:WideExact) from rfl,zero_add] using {stem}EvalProduct{j}\n'
 s+=f'  rw [{stem}Evaluation0,{stem}Evaluation2,ep1,ep3,{stem}Evaluation1,{stem}Evaluation3]\n  rfl\n'
 acc=zero;rs={4:zero};alpha=challenge(90,8)
 for j in reversed(range(4)):
  txt,acc=cell(stem+f'HornerCell{j}',cs[j],alpha,acc);s+=txt;rs[j]=acc
 assert acc==val
 s+=f'def {stem}Tail4 : List WideExact := []\ntheorem {stem}Horner4 : horner Opening0Point {stem}Tail4 = {w(zero)} := by rfl\n'
 for j in reversed(range(4)):
  s+=f'def {stem}Tail{j} : List WideExact := {w(cs[j])} :: {stem}Tail{j+1}\n'
  s+=f'theorem {stem}Horner{j} : horner Opening0Point {stem}Tail{j} = {w(rs[j])} := by\n  rw [{stem}Tail{j}]\n  exact horner_step _ _ _ _ _ {stem}Horner{j+1} {stem}HornerCell{j}\n'
 s+=f'theorem {stem}Spine : List.ofFn {stem}Coefficients = {stem}Tail0 := by rfl\n'
 s+='attribute [local irreducible] word Opening0Point PinnedGamma\n'
 s+=f'theorem {stem}Actual : FirstFold.foldWord Opening0Point\n    (TwoFoldExtraction.batchedWord (LiteralTypedWords.word ExactBaseProjection.embed LiteralOpeningView.eK\n      (words pinnedParsed pinnedQueries).c1 (words pinnedParsed pinnedQueries).c2) PinnedGamma)\n    (pinnedQueries ⟨{i},by omega⟩) = (words pinnedParsed pinnedQueries).final (pinnedQueries ⟨{i},by omega⟩) := by\n'
 s+=f'  have hc := first_channels _ (⟨{q},by omega⟩ : Fin 262144) {stem}Coefficients ({stem}Words.trans {stem}Evaluation.symm)\n'
 s+=f'  change FirstFold.foldWord Opening0Point _ (⟨{q},by omega⟩ : Fin 262144) = _\n  rw [first_curve_horner _ _ _ _ hc,{stem}Spine,{stem}Horner0]\n'
 s+=f'  have hv := congrFun Second{i:02}Fibre ({q%4} : Fin 4)\n  exact hv.symm\n'
 for name in [stem+'Words',stem+'Evaluation',stem+'Actual']:s+=f'#print axioms {name}\n'
 emit('AspisPinned'+stem,s+end);mods.append('AspisPinned'+stem)
for f,t in [(rec/'P3-JOIN-R42-FOLD-MODULES.json',json.dumps(mods,indent=2)+'\n'),(rec/'P3-JOIN-R42-FOLD-EXCEPTIONS.json',json.dumps(exceptions,indent=2)+'\n')]:
 if check:assert f.read_text()==t
 else:f.write_text(t)
print('Checked' if check else 'Generated',len(mods),'fold reconstructions;',len(exceptions),'named zero tails')
f=rec/'P3-JOIN-R42-FOLD-EXCEPTIONS.json';text=json.dumps(exceptions,indent=2)+'\n'
if check:assert f.read_text()==text
else:f.write_text(text)
