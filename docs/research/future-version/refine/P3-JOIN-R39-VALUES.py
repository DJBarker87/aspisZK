"""Actual selected-leaf second-fold certificates. --check reproduces sources.
Geometry is consumed by named theorems; reconstruction uses the symbolic
radix-four inverse. Each tower arithmetic certificate is one bounded cell.
"""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R39-SECOND.py').read_text().split('mods=[];known')[0])
old=(rec/'P3-JOIN-R37-GENERATE.py').read_text();exec(old[old.index('def subcell('):old.index('# Row 33')])
def add(a,b):return reduced(plus(a,b))
def sub(a,b):return tuple((x-y)%p for x,y in zip(a,b))
def scale(a,k):return tuple(x*k%p for x in a)
ordinary_cell=cell
def cell(name,c,x,a):
 if a==zero:
  return (f'theorem {name} : {w(c)} + {w(x)} * {w(a)} = {w(c)} := by\n  rw [show {w(zero)} = (0:WideExact) from rfl,mul_zero,add_zero]\n',c)
 return ordinary_cell(name,c,x,a)
mods=[];summary=[]
for i,q in enumerate(qs):
 stem=f'Second{i:02}';base=10055+832*i;off=base+672
 vs=[wide(off+32*j) for j in range(4)]
 ns=[2048+8192*rev(q//4*4,18),2048+8192*rev(q//4*4+2,18),4096+16384*rev(q//4*2,17)]
 xs=[cpow(n)[0] for n in ns]
 ev0=scale(add(vs[0],vs[1]),pow(2,-1,p));ev1=scale(add(vs[2],vs[3]),pow(2,-1,p))
 od0=scale(sub(vs[0],vs[1]),pow(2*xs[0],-1,p));od1=scale(sub(vs[2],vs[3]),pow(2*xs[1],-1,p))
 cs=[scale(add(ev0,ev1),pow(2,-1,p)),scale(add(od0,od1),pow(2,-1,p)),scale(sub(ev0,ev1),pow(2*xs[2],-1,p)),scale(sub(od0,od1),pow(2*xs[2],-1,p))]
 group=next(f.stem for f in out.glob('AspisPinnedTree2LeafGroup*.lean') if f'theorem leaf2_{i}Payload :' in f.read_text())
 s=f'import AspisPinnedSecondGeometry{i:02}\nimport AspisPinnedSecondFoldReconstruction\nimport {group}\nimport AspisPinnedOpeningDigits30\n'+head
 s+='set_option backward.isDefEq.respectTransparency false\nset_option backward.isDefEq.respectTransparency.types false\nopen AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4\nopen AspisRefine.Pinned AspisRefine.PinnedCertificates\n'
 s+=f'def {stem}Leaf : Fin 4 → WideExact := !['+','.join(w(v) for v in vs)+']\n'
 s+=f'def {stem}Coefficients : Fin 4 → WideExact := !['+','.join(w(v) for v in cs)+']\n'
 s+=f'theorem {stem}Selected : selectedPosition pinnedQueries 2 {q//4} = some {i} := by rfl\n'
 s+=f'theorem {stem}Packed : packed pinnedParsed pinnedQueries 2 {q//4} = some (slice proofBytes {off} 128) := by\n  rw [packed,{stem}Selected]\n  change some (slice (slice proofBytes {base} 832) 672 128) = _\n  rw [slice_slice proofBytes {base} 832 672 128 (by omega)]\n'
 # The 128-byte literal is split into four bounded encoder equalities.
 s+=f'theorem {stem}Decode : FoldedLeafCodec.decodeFolded (slice proofBytes {off} 128) = some {stem}Leaf := by\n  rw [leaf2_{i}Payload]\n  apply FoldedLeafCodec.decodeFolded_eq_some_iff.mpr\n  refine ⟨by rfl,?_⟩\n  intro j\n  fin_cases j\n'
 for j in range(4):s+='  · rw [FoldedLeafCodec.decodeWide_eq_some_iff]; rfl\n'
 s+=f'theorem {stem}Fibre : (fun t => (words pinnedParsed pinnedQueries).final\n    (AspisR1.childIndex (⟨{q//4},by omega⟩ : Fin 65536) t)) = {stem}Leaf :=\n  selected_final_fibre _ _ _ _ _ {stem}Packed {stem}Decode\n'
 xw=[(x,)+(0,)*7 for x in xs]
 for j in range(3):
  s+=f'theorem {stem}X{j} : SecondFoldRestoration.x{j} (K := WideExact) ⟨{q//4},by omega⟩ = {w(xw[j])} := by\n'
  s+=f'  unfold SecondFoldRestoration.x{j}\n  change algebraMap (ZMod AspisCircleGroupOrder.P) WideExact (_ ⟨{q//4*4+(2 if j==1 else 0) if j<2 else q//4*2},by omega⟩) = _\n  rw [SecondGeometry{i:02}X{j}]\n  rfl\n'
 # normalized evaluation: a,b,c,d intermediates; minus scalar encoded via cell with p-x.
 for j in range(2):
  negx=tuple((-z)%p for z in xw[j])
  txt,_=subcell(stem+f'NegX{j}',zero,xw[j]);s+=txt
  s+=f'theorem {stem}Negative{j} : -{w(xw[j])} = {w(negx)} := by\n  simpa only [show {w(zero)} = (0:WideExact) from rfl,zero_sub] using {stem}NegX{j}\n'
 for j in range(2):
  txt,z=cell(stem+f'Plus{j}',cs[j],xw[2],cs[j+2]);s+=txt
  txt,prod=cell(stem+f'Product{j}',zero,xw[2],cs[j+2]);s+=txt
  txt,_=subcell(stem+f'Minus{j}',cs[j],prod);s+=txt
 ap=add(cs[0],times(xw[2],cs[2]));bp=add(cs[1],times(xw[2],cs[3]))
 am=sub(cs[0],reduced(times(xw[2],cs[2])));bm=sub(cs[1],reduced(times(xw[2],cs[3])))
 for j,(aa,xx,bb) in enumerate([(ap,xw[0],bp),(ap,tuple((-z)%p for z in xw[0]),bp),(am,xw[1],bm),(am,tuple((-z)%p for z in xw[1]),bm)]):
  txt,z=cell(stem+f'Evaluation{j}',aa,xx,bb);s+=txt;assert z==vs[j]
 s+=f'theorem {stem}Evaluation : AspisV5FriConcreteEncoderCommutation.radix4Evaluate\n    (SecondFoldRestoration.x0 ⟨{q//4},by omega⟩) (SecondFoldRestoration.x1 ⟨{q//4},by omega⟩)\n    (SecondFoldRestoration.x2 ⟨{q//4},by omega⟩) {stem}Coefficients = {stem}Leaf := by\n'
 s+=f'  rw [{stem}X0,{stem}X1,{stem}X2]\n  unfold {stem}Coefficients\n  rw [radix4_evaluate_normalized]\n'
 s+=f'  rw [{stem}Plus0,{stem}Plus1,{stem}Negative0,{stem}Negative1]\n'
 s+=f'  have p0 : {w(xw[2])} * {w(cs[2])} = {w(reduced(times(xw[2],cs[2])))} := by simpa only [show {w(zero)} = (0:WideExact) from rfl,zero_add] using {stem}Product0\n'
 s+=f'  have p1 : {w(xw[2])} * {w(cs[3])} = {w(reduced(times(xw[2],cs[3])))} := by simpa only [show {w(zero)} = (0:WideExact) from rfl,zero_add] using {stem}Product1\n'
 s+=f'  rw [p0,p1,{stem}Minus0,{stem}Minus1,{stem}Evaluation0,{stem}Evaluation1,{stem}Evaluation2,{stem}Evaluation3]\n  rfl\n'
 # bounded Horner chain of four coefficient values
 alpha=challenge(93,8);acc=zero;rs={4:zero}
 for j in reversed(range(4)):
  txt,acc=cell(stem+f'HornerCell{j}',cs[j],alpha,acc);s+=txt;rs[j]=acc
 s+=f'def {stem}Value : WideExact := {w(acc)}\n'
 s+=f'theorem {stem}Horner : horner Opening1Point (List.ofFn {stem}Coefficients) = {stem}Value := by\n'
 s+=f'  have spine : List.ofFn {stem}Coefficients = ['+','.join(w(c) for c in cs)+'] := by rfl\n  rw [spine]\n'
 s+='  rw [horner,horner,horner,horner,horner]\n'
 s+=f'  change {w(cs[0])}+{w(alpha)}*({w(cs[1])}+{w(alpha)}*({w(cs[2])}+{w(alpha)}*({w(cs[3])}+{w(alpha)}*{w(zero)}))) = _\n'
 for j in reversed(range(4)):s+=f'  rw [{stem}HornerCell{j}]\n'
 s+=f'theorem {stem}Actual : AspisV5FriDegreeThreeCorrelatedAgreement.curveValue\n    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point\n    (AspisR1.parentIndex (pinnedQueries ⟨{i},by omega⟩)) = {stem}Value := by\n'
 s+=f'  have hc := second_channels (words pinnedParsed pinnedQueries).final\n    (⟨{q//4},by omega⟩ : Fin 65536) {stem}Coefficients\n    ({stem}Fibre.trans {stem}Evaluation.symm)\n'
 s+=f'  change AspisV5FriDegreeThreeCorrelatedAgreement.curveValue\n    (SecondFoldRestoration.channels (words pinnedParsed pinnedQueries).final) Opening1Point ⟨{q//4},by omega⟩ = _\n'
 s+=f'  rw [second_curve_horner _ _ _ _ hc,{stem}Horner]\n'
 for n in ['Selected','Packed','Decode','Fibre','X0','X1','X2','Evaluation','Horner','Actual']:s+=f'#print axioms {stem}{n}\n'
 m=f'AspisPinnedSecondValue{i:02}';emit(m,s+end);mods.append(m);summary.append(dict(query=q,coordinates=xs,coefficients=cs,value=acc))
for f,obj in [('P3-JOIN-R39-VALUE-MODULES.json',mods),('P3-JOIN-R39-SECOND-DATA.json',summary)]:
 t=json.dumps(obj,indent=2)+'\n';f=rec/f
 if check:assert f.read_text()==t
 else:f.write_text(t)
print('Validated' if check else 'Generated',len(mods),'second-fold value modules')
