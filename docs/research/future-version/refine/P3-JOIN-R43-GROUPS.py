exec(open('docs/research/future-version/refine/P3-JOIN-R43-SHAPES.py').read().split('mods=[]')[0])
groups=[0,1,2,3,4,5,5,6,4,5,5,5,7,7,7,7,7,7,7,4,4,5,5,6,4,5,5,5,7,7,7,4,7,7,7,7,4,5,5,5,4,5,5,5,8,9,10,8,11,2,2,10,4,5,5,6,4,5,5,6,7,7,7,7]
masks=[32769,49217,49280,16448,32767,16383,49151,65535,49152,57344,49216,33024]
def sm(xs):
 z='0'
 for x in reversed(xs):z=f'({x} + {z})'
 return z
s='import AspisPinnedProductChunk10\nimport AspisPinnedProductShape\n'+head
for i,root in enumerate(dag['eqs']):
 s+=f'theorem ProductEq{i:02}Shape : eqw (RingHom.id WideExact) ProductRoundList {i} = {root} := by\n'
 s+='  simp only ['+','.join(ancestors(root))+',eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]\n  rfl\n'
 s+=f'#print axioms ProductEq{i:02}Shape\n'
s+='def ProductEqs : Fin 64 → WideExact := !['+','.join(dag['eqs'])+']\n'
s+='theorem ProductEqsShape : (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val) = ProductEqs := by\n  funext j\n  fin_cases j\n'
for i in range(64):s+=f'  · exact ProductEq{i:02}Shape\n'
(out/'AspisPinnedProductEqs.lean').write_text(s+'#print axioms ProductEqsShape\nend AspisRefine.PinnedArithmetic\n')
for g,root in enumerate(dag['groups']):
 tails=[root]
 for k in range(64):tails.append(nodes[tails[-1]]['args'][1])
 v=f'ProductGroup{g:02}Vector'
 t='import AspisPinnedProductEqs\nimport AspisPinnedProductSegments\n'+head
 t+='attribute [local irreducible] '+' '.join(dag['eqs'])+'\n'
 t+=f'def {v} (j : Fin 64) : WideExact := if group j = ⟨{g},by omega⟩ then ProductEqs j else 0\n'
 t+=f'theorem ProductGroup{g:02}Tail64 : product_segment {v} 64 0 (by omega) = (word 0 0 0 0 0 0 0 0) := by\n  rw [product_segment_empty,product_word_zero]\n#print axioms ProductGroup{g:02}Tail64\n'
 for k in reversed(range(64)):
  t+=f'theorem ProductGroup{g:02}Tail{k:02} : product_segment {v} {k} {64-k} (by omega) = {tails[k]} := by\n'
  t+=f'  rw [product_segment_step _ {k} {63-k} (by omega),ProductGroup{g:02}Tail{k+1:02}]\n'
  t+=f'  simp only [{v},ProductEqs,{tails[k]},product_word_zero]\n  rfl\n#print axioms ProductGroup{g:02}Tail{k:02}\n'
 (out/f'AspisPinnedProductGroup{g:02}.lean').write_text(t+'end AspisRefine.PinnedArithmetic\n')
s=''.join(f'import AspisPinnedProductGroup{g:02}\n' for g in range(12))+head
s+='attribute [local irreducible] '+ ' '.join(dag['eqs'])+'\n'
s+='def ProductGroups : Fin 12 → WideExact := !['+','.join(dag['groups'])+']\n'
s+='theorem ProductGroupsShape : groupSum (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val) = ProductGroups := by\n  rw [ProductEqsShape]\n  funext g\n  fin_cases g\n'
for g,root in enumerate(dag['groups']):
 s+=f'  · change product_segment ProductGroup{g:02}Vector 0 64 (by omega) = {root}\n    exact ProductGroup{g:02}Tail00\n'
s+='def ProductColumns : Fin 16 → WideExact := !['+','.join(dag['columns'])+']\n'
s+='attribute [local irreducible] '+' '.join(dag['groups'])+'\n'
s+='theorem ProductColumnsShape : (fun s => maskColumn (groupSum (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val)) s) = ProductColumns := by\n  rw [ProductGroupsShape]\n  funext t\n  fin_cases t\n'
for t,root in enumerate(dag['columns']):
 s+='  · simp only ['+','.join(ancestors(root,dag['groups']))+',maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]\n    rfl\n'
for n in ['ProductGroupsShape','ProductColumnsShape']:s+=f'#print axioms {n}\n'
(out/'AspisPinnedProductGroups.lean').write_text(s+'end AspisRefine.PinnedArithmetic\n')
# Replace only the failed large inactive consumer. Arithmetic sources remain identical.
p=out/'AspisPinnedProductPart0.lean'
s='import AspisPinnedProductGroups\n'+head
root=dag['parts'][0]
s+='attribute [local irreducible] '+' '.join(dict.fromkeys(dag['columns']))+'\n'
s+=f'theorem ProductPart0Shape : groupedInactiveTensor Opening0Point Opening1Point (fun j => eqw (RingHom.id WideExact) ProductRoundList j.val) = {root} := by\n'
s+='  have hc (b a : Fin 4) : maskColumn (groupSum (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val)) ⟨4*b.val+a.val,by have := b.isLt; have := a.isLt; omega⟩ = ProductColumns ⟨4*b.val+a.val,by have := b.isLt; have := a.isLt; omega⟩ := congrFun ProductColumnsShape _\n'
s+='  unfold groupedInactiveTensor inactiveTensor\n  simp_rw [hc]\n'
s+='  simp only ['+','.join(ancestors(root,dag['columns']))+',ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,product_word_one]\n  rfl\n#print axioms ProductPart0Shape\nend AspisRefine.PinnedArithmetic\n'
p.write_text(s)
# Four independent low-row contractions keep the inactive consumer bounded.
root=dag['parts'][0];outer=nodes[root]['args'][1];rr=[]
for b in range(4):
 term,outer=nodes[outer]['args'];rr.append(nodes[term]['args'][1])
s='import AspisPinnedProductGroups\n'+head
s+='attribute [local irreducible] AspisR1.RoundPairing.quarter Inv.inv\n'
s+='attribute [local irreducible] '+' '.join(dict.fromkeys(dag['columns']))+'\n'
for b,rowroot in enumerate(rr):
 s+=f'theorem ProductInactiveRow{b}Shape : (∑ a : Fin 4, Opening0Point^((4-a.val)%4) * ProductColumns ⟨{4*b}+a.val,by have := a.isLt; omega⟩) = {rowroot} := by\n'
 s+='  simp only ['+','.join(ancestors(rowroot,dag['columns']))+',ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,product_word_one]\n  rfl\n'
 s+=f'#print axioms ProductInactiveRow{b}Shape\n'
s+='def ProductInactiveRows : Fin 4 → WideExact := !['+','.join(rr)+']\n'
s+='theorem ProductInactiveRowsShape : (fun b : Fin 4 => ∑ a : Fin 4, Opening0Point^((4-a.val)%4) * ProductColumns ⟨4*b.val+a.val,by have := b.isLt; have := a.isLt; omega⟩) = ProductInactiveRows := by\n  funext b\n  fin_cases b\n'
for b in range(4):s+=f'  · exact ProductInactiveRow{b}Shape\n'
s+=f'theorem ProductPart0Shape : groupedInactiveTensor Opening0Point Opening1Point (fun j => eqw (RingHom.id WideExact) ProductRoundList j.val) = {root} := by\n'
s+='  have hc (b a : Fin 4) : maskColumn (groupSum (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val)) ⟨4*b.val+a.val,by have := b.isLt; have := a.isLt; omega⟩ = ProductColumns ⟨4*b.val+a.val,by have := b.isLt; have := a.isLt; omega⟩ := congrFun ProductColumnsShape _\n'
s+='  have hr (b : Fin 4) : (∑ a : Fin 4, Opening0Point^((4-a.val)%4) * ProductColumns ⟨4*b.val+a.val,by have := b.isLt; have := a.isLt; omega⟩) = ProductInactiveRows b := congrFun ProductInactiveRowsShape b\n'
s+='  unfold groupedInactiveTensor inactiveTensor\n  simp_rw [hc,hr]\n'
s+='  simp only ['+','.join(ancestors(root,rr))+',ProductInactiveRows,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,product_word_one]\n  rfl\n'
s+='#print axioms ProductInactiveRowsShape\n#print axioms ProductPart0Shape\nend AspisRefine.PinnedArithmetic\n'
(out/'AspisPinnedProductPart0.lean').write_text(s)
