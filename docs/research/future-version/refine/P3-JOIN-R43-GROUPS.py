exec(open('docs/research/future-version/refine/P3-JOIN-R43-SHAPES.py').read().split('mods=[]')[0])
groups=[0,1,2,3,4,5,5,6,4,5,5,5,7,7,7,7,7,7,7,4,4,5,5,6,4,5,5,5,7,7,7,4,7,7,7,7,4,5,5,5,4,5,5,5,8,9,10,8,11,2,2,10,4,5,5,6,4,5,5,6,7,7,7,7]
masks=[32769,49217,49280,16448,32767,16383,49151,65535,49152,57344,49216,33024]
def sm(xs):
 z='0'
 for x in reversed(xs):z=f'({x} + {z})'
 return z
s='import AspisPinnedProductChunk10\nimport AspisPinnedProductShape\n'+head
# Generic finite table shapes: no concrete tower term is present.
for g in range(12):
 expr=sm([f'e ⟨{j},by omega⟩' if groups[j]==g else '0' for j in range(64)])
 s+=f'theorem product_group_shape{g:02} {{E : Type}} [Field E] (e : Fin 64 → E) :\n    groupSum e ⟨{g},by omega⟩ = {expr} := by\n  simp only [groupSum,Fin.sum_univ_succ,Fin.sum_univ_zero]\n  rfl\n#print axioms product_group_shape{g:02}\n'
for i,root in enumerate(dag['eqs']):
 s+=f'theorem ProductEq{i:02}Shape : eqw (RingHom.id WideExact) ProductRoundList {i} = {root} := by\n'
 s+='  simp only ['+','.join(ancestors(root))+',eqw,ProductRoundList,RingHom.id_apply,product_word_zero,product_word_one]\n  rfl\n'
 s+=f'#print axioms ProductEq{i:02}Shape\n'
s+='def ProductEqs : Fin 64 → WideExact := !['+','.join(dag['eqs'])+']\n'
s+='theorem ProductEqsShape : (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val) = ProductEqs := by\n  funext j\n  fin_cases j\n'
for i in range(64):s+=f'  · exact ProductEq{i:02}Shape\n'
s+='attribute [local irreducible] '+ ' '.join(dag['eqs'])+'\n'
s+='def ProductGroups : Fin 12 → WideExact := !['+','.join(dag['groups'])+']\n'
s+='theorem ProductGroupsShape : groupSum (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val) = ProductGroups := by\n  rw [ProductEqsShape]\n  funext g\n  fin_cases g\n'
for g,root in enumerate(dag['groups']):
 s+=f'  · rw [product_group_shape{g:02}]\n'
 s+='    simp only ['+','.join(ancestors(root,dag['eqs']))+',ProductEqs,ProductGroups,product_word_zero]\n    rfl\n'
s+='def ProductColumns : Fin 16 → WideExact := !['+','.join(dag['columns'])+']\n'
s+='attribute [local irreducible] '+' '.join(dag['groups'])+'\n'
s+='theorem ProductColumnsShape : (fun s => maskColumn (groupSum (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val)) s) = ProductColumns := by\n  rw [ProductGroupsShape]\n  funext t\n  fin_cases t\n'
for t,root in enumerate(dag['columns']):
 s+='  · simp only ['+','.join(ancestors(root,dag['groups']))+',maskColumn,ProductGroups,ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero]\n    rfl\n'
for n in ['ProductEqsShape','ProductGroupsShape','ProductColumnsShape']:s+=f'#print axioms {n}\n'
(out/'AspisPinnedProductGroups.lean').write_text(s+'end AspisRefine.PinnedArithmetic\n')
# Replace only the failed large inactive consumer. Arithmetic sources remain identical.
p=out/'AspisPinnedProductPart0.lean'
s='import AspisPinnedProductGroups\n'+head
root=dag['parts'][0]
s+='attribute [local irreducible] '+' '.join(dag['columns'])+'\n'
s+=f'theorem ProductPart0Shape : groupedInactiveTensor Opening0Point Opening1Point (fun j => eqw (RingHom.id WideExact) ProductRoundList j.val) = {root} := by\n'
s+='  have hc (b a : Fin 4) : maskColumn (groupSum (fun j : Fin 64 => eqw (RingHom.id WideExact) ProductRoundList j.val)) ⟨4*b.val+a.val,by have := b.isLt; have := a.isLt; omega⟩ = ProductColumns ⟨4*b.val+a.val,by have := b.isLt; have := a.isLt; omega⟩ := congrFun ProductColumnsShape _\n'
s+='  unfold groupedInactiveTensor inactiveTensor\n  simp_rw [hc]\n'
s+='  simp only ['+','.join(ancestors(root,dag['columns']))+',ProductColumns,Fin.sum_univ_succ,Fin.sum_univ_zero,product_word_zero,product_word_one]\n  rfl\n#print axioms ProductPart0Shape\nend AspisRefine.PinnedArithmetic\n'
p.write_text(s)
