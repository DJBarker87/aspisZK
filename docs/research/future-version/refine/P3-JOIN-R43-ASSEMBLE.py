exec(open('docs/research/future-version/refine/P3-JOIN-R43-SHAPES.py').read().split('mods=[]')[0])
parts=dag['parts']; relation=dag['relation'];query=dag['query'];result=dag['result']
last=f"AspisPinnedProductChunk{int(result[-4:])//75:02}"
s=''.join('import AspisPinnedProductPart%d\n'%i for i in range(7))+f'import {last}\n'+head
s+='def ProductParts : Fin 7 → WideExact := !['+','.join(parts)+']\n'
s+='theorem ProductPartsShape (z : Fin 2 → AspisR0.ChordGeometry.Point WideExact)\n'
for i,(x,y) in enumerate(dag['circles']):s+=f'    (h{i} : (z {i}).val = ({x},{y}))\n'
s+=f'    : optimizedParts ProductSemantic z Opening0Point Opening1Point {rs} = ProductParts := by\n  funext j\n  fin_cases j\n'
for i in range(7):
 s+='  · '
 if i==0:s+=f'change groupedInactiveTensor Opening0Point Opening1Point (fun j => eqw (RingHom.id WideExact) ProductRoundList j.val) = {parts[i]}\n'
 elif i<4:s+=f'change pointMle (RingHom.id WideExact) Opening0Point Opening1Point (SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) {i-1}) {rs} = {parts[i]}\n'
 elif i==4:s+=f'change factoredAt ProductRoundList (SelectedOpeningFunctionals.alpha ProductSemantic) Opening0Point Opening1Point = {parts[i]}\n'
 else:
  k=i-5;s+=f'change circleMle (RingHom.id WideExact) Opening0Point Opening1Point (z {k}).val.1 (z {k}).val.2 {rs} = {parts[i]}\n    rw [h{k}]\n'
 s+=f'    exact ProductPart{i}Shape\n'
s+=f'theorem ProductRelationShape : (∑ j : Fin 7, PinnedKappa^j.val * ProductParts j) = {relation} := by\n'
s+='  simp only ['+','.join(ancestors(relation,parts))+',ProductParts,Fin.sum_univ_succ,Fin.sum_univ_zero]\n  rfl\n'
s+=f'theorem ProductRelationValue (z : Fin 2 → AspisR0.ChordGeometry.Point WideExact)\n'
for i,(x,y) in enumerate(dag['circles']):s+=f'    (h{i} : (z {i}).val = ({x},{y}))\n'
s+=f'    : optimizedRelWMle ProductSemantic z PinnedKappa Opening0Point Opening1Point {rs} = '+ '(word '+' '.join(map(str,nodes[relation]['value']))+') := by\n'
s+='  unfold optimizedRelWMle\n  rw [ProductPartsShape z h0 h1,ProductRelationShape]\n  exact '+relation+'Value\n'
# Only the last product node is inspected; its ancestors are certified independently.
s+=f'theorem ProductArithmetic : Final05Result = FinalMessageExtension *\n    ((word '+ ' '.join(map(str,nodes[relation]['value']))+') + LiteralOpeningView.eK FinalLambda *\n      (word '+ ' '.join(map(str,nodes[query]['value']))+')) := by\n'
s+=f'  have h := {result}Value\n  rw ['+','.join(ancestors(result,[relation,query]))+','+relation+'Value,'+query+'Value] at h\n  exact h.symm\n'
for n in ['ProductPartsShape','ProductRelationShape','ProductRelationValue','ProductArithmetic']:s+=f'#print axioms {n}\n'
(out/'AspisPinnedProductRelation.lean').write_text(s+'end AspisRefine.PinnedArithmetic\n')
# Wide representation of the query-weight extension.
s=''.join(f'import AspisPinnedProductQuery{i:02}\n' for i in range(22))+f'import {last}\n'+head
s+='theorem ProductQueryVector :\n    (fun j : Fin 22 => (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList\n      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact\n        (2*(AspisRefine.modelGeometry (pinnedQueries j) ⟨4,by omega⟩)^2-1)))).prod) =\n      !['+','.join(dag['queries'])+'] := by\n  funext j\n  fin_cases j\n'
for i in range(22):s+=f'  · exact ProductQuery{i:02}Shape\n'
s+=f'theorem ProductQuerySumShape : (∑ j : Fin 22, (LiteralOpeningView.eK PinnedRho)^j.val *\n    (!['+','.join(dag['queries'])+f'] : Fin 22 → WideExact) j) = {query} := by\n'
s+='  simp only ['+','.join(ancestors(query,dag['queries']))+',Fin.sum_univ_succ,Fin.sum_univ_zero]\n  rfl\n'
s+='theorem ProductQuerySumValue : (∑ j : Fin 22, (LiteralOpeningView.eK PinnedRho)^j.val *\n    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList\n      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact\n        (2*(AspisRefine.modelGeometry (pinnedQueries j) ⟨4,by omega⟩)^2-1)))).prod) =\n      (word '+' '.join(map(str,nodes[query]['value']))+') := by\n  rw [show (fun j : Fin 22 => (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList\n      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact\n        (2*(AspisRefine.modelGeometry (pinnedQueries j) ⟨4,by omega⟩)^2-1)))).prod) = _ from ProductQueryVector]\n  rw [ProductQuerySumShape]\n  exact '+query+'Value\n'
for n in ['ProductQueryVector','ProductQuerySumShape','ProductQuerySumValue']:s+=f'#print axioms {n}\n'
(out/'AspisPinnedProductQuerySum.lean').write_text(s+'end AspisRefine.PinnedArithmetic\n')
