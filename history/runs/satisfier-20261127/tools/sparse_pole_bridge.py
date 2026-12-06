"""Emit bounded endpoint-key projections of the selected source registry."""
import pathlib,json
E=pathlib.Path(__file__).resolve().parents[1]
rows=json.loads((E/'cert/COPY-READ-BINDING.json').read_text())['links']
def lit(m):
 t,w,l,pr,ps,pp,cr,cs,cp=m
 return f'⟨{t},{w},{l},⟨{pr},{ps},{pp}⟩,⟨{cr},{cs},{cp}⟩⟩'
s=['import R0P.CopyConstants','import SatSparseCore','','namespace PTOP.Satisfier.SparsePole','open PTOP.Satisfier.Sparse','set_option autoImplicit false','set_option maxRecDepth 4096','set_option maxHeartbeats 400000','',
'def matchKey (ep : R0P.CopyLink → R0P.CopyEndpoint) (k : Fin 2) (l : R0P.CopyLink) : Bool :=',
'  decide (((ep l).row,(ep l).slot) = ((44 : Fin 1024),k))','']
for side,offset in [('producer',3),('consumer',6)]:
 for slot in range(2):
  name=f'{side}{slot}'
  for part,a,b,source in [('before',0,14,'copyLinksBeforePositivity'),('positive',14,18,'copyPositivityLinks'),('after',18,136,'copyLinksAfterPositivity')]:
   picked=[m for m in rows[a:b] if m[offset]==44 and m[offset+1]==slot]
   assert len(picked)<=1
   rhs='['+','.join(lit(m) for m in picked)+']'
   s += [f'theorem {name}_{part} :',f'    R0P.{source}.filter (matchKey R0P.CopyLink.{side} {slot}) = {rhs} := by','  exact']
   for m in rows[a:b]:
    yes=m[offset]==44 and m[offset+1]==slot
    s.append('    filter_'+('yes' if yes else 'no')+' _ _ _ _ (by decide) (')
   s.append('    filter_nil _'+')'*(b-a));s.append('')
  picked=[m for m in rows if m[offset]==44 and m[offset+1]==slot]
  rhs='['+','.join(lit(m) for m in picked)+']'
  s += [f'theorem {name} : R0P.copyLinks.filter (matchKey R0P.CopyLink.{side} {slot}) = {rhs} := by',f'  simp only [R0P.copyLinks, List.filter_append, {name}_before, {name}_positive, {name}_after, List.append_nil]','']
s += ['#print axioms producer0','#print axioms producer1','#print axioms consumer0','#print axioms consumer1','end PTOP.Satisfier.SparsePole','']
(E/'lean/SatSparsePole.lean').write_text('\n'.join(s))
