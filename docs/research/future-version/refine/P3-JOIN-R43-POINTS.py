exec(open('docs/research/future-version/refine/P3-JOIN-R43-SHAPES.py').read().split('mods=[]')[0])
# The recurrence and each point coordinate are separate symbolic declarations.
s='import AspisPinnedProductChunk13\nimport AspisPinnedProductFactorShapes\n'+head
s+='theorem ProductCarry00Shape : R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) 0 = (word 1 0 0 0 0 0 0 0) := by rw [R0P.SemSource.succCarry,product_word_one]\n'
s+='#print axioms ProductCarry00Shape\n'
for k in range(1,10):
 root=dag['carries'][k];prev=dag['carries'][k-1]
 s+=f'theorem ProductCarry{k:02}Shape : R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) {k} = {root} := by\n'
 s+=f'  change (SelectedOpeningFunctionals.alpha ProductSemantic ⟨{10-k},by omega⟩) * R0P.SemSource.succCarry (SelectedOpeningFunctionals.alpha ProductSemantic) {k-1} = _\n  rw [ProductCarry{k-1:02}Shape,ProductAlphaAt]\n'
 s+=f'  simp only [{root}]\n  rfl\n#print axioms ProductCarry{k:02}Shape\n'
for i,pt in enumerate(dag['points']):
 for j,root in enumerate(pt['points']):
  s+=f'theorem ProductPoint{i}Coordinate{j:02} : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) {i} ⟨{j},by omega⟩ = ({root}) := by\n'
  if i==0:s+=f'  change SelectedOpeningFunctionals.alpha ProductSemantic ⟨{j},by omega⟩ = _\n  exact ProductAlphaAt ⟨{j},by omega⟩\n'
  elif i==1:
   s+=f'  change R0P.SemSource.successorPoint (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨{j},by omega⟩ = _\n  simp only [R0P.SemSource.successorPoint,Fin.val_mk,Nat.reduceSub,ProductCarry{9-j:02}Shape,ProductAlphaAt]\n'
   # Four operations; keep the carry itself opaque.
   s+='  simp only ['+','.join(ancestors(root,[dag['carries'][9-j]]))+',product_word_one]\n  rfl\n'
  else:s+='  change R0P.SemSource.xor12Point (SelectedOpeningFunctionals.alpha ProductSemantic) ⟨'+str(j)+',by omega⟩ = _\n  simp only [R0P.SemSource.xor12Point,ProductAlphaAt'+(','+root if root in nodes else '')+',product_word_one]\n  rfl\n'
  s+=f'#print axioms ProductPoint{i}Coordinate{j:02}\n'
 s+=f'def ProductPoint{i}Vector : Fin 10 → WideExact := !['+','.join('('+x+')' for x in pt['points'])+']\n'
 s+=f'theorem ProductPoint{i}Shape : SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) {i} = ProductPoint{i}Vector := by\n  funext j\n  fin_cases j\n'
 for j in range(10):s+=f'  · exact ProductPoint{i}Coordinate{j:02}\n'
 s+=f'#print axioms ProductPoint{i}Shape\n'
(out/'AspisPinnedProductPoints.lean').write_text(s+'end AspisRefine.PinnedArithmetic\n')
# Prove the five factors separately before the five-factor product.
for i,pt in enumerate(dag['points']):
 root=pt['root'];s=f'import AspisPinnedProductChunk{int(root[-4:])//75:02}\nimport AspisPinnedProductPoints\n'+head
 opaque=list(dict.fromkeys(x for x in pt['points'] if x in nodes))
 if opaque:s+='attribute [local irreducible] '+' '.join(opaque)+'\n'
 for d,fs in enumerate(pt['factors']):
  s+=f'def ProductPoint{i}Factor{d} : Fin 4 → WideExact := !['+','.join('('+x+')' for x in fs)+']\n'
  s+=f'theorem ProductPoint{i}Factor{d}Shape : pointFactor ProductPoint{i}Vector {d} = ProductPoint{i}Factor{d} := by\n  funext t\n  fin_cases t\n'
  ns=sorted(set(y for x in fs for y in ancestors(x,pt['points'])))
  for t in range(4):s+='  · simp only ['+','.join(ns)+',ProductPoint'+str(i)+'Factor'+str(d)+',ProductPoint'+str(i)+'Vector,pointFactor,pairFactor,product_word_zero,product_word_one]\n    rfl\n'
  s+=f'#print axioms ProductPoint{i}Factor{d}Shape\n'
 opaque_factors=list(dict.fromkeys(x for fs in pt['factors'] for x in fs if x in nodes and x not in opaque))
 if opaque_factors:s+='attribute [local irreducible] '+' '.join(opaque_factors)+'\n'
 for d,c in enumerate(pt['contractions']):
  if d<2:expr=f'scalarFactor Opening{d}Point (ProductPoint{i}Factor{d})';rule='product_scalar_shape'
  else:expr=f'digitDot (RingHom.id WideExact) (LiteralOpeningView.eK Final{2*(d-2):02}Point) (LiteralOpeningView.eK Final{2*(d-2)+1:02}Point) (ProductPoint{i}Factor{d})';rule='product_digit_shape'
  s+=f'theorem ProductPoint{i}Contraction{d}Shape : {expr} = {c} := by\n  rw [{rule}]\n'
  s+='  simp only ['+','.join(ancestors(c,[x for fs in pt['factors'] for x in fs]))+f',ProductPoint{i}Factor{d},product_word_zero,product_word_one]\n  rfl\n'
  s+=f'#print axioms ProductPoint{i}Contraction{d}Shape\n'
 s+=f'theorem ProductPart{i+1}Shape : pointMle (RingHom.id WideExact) Opening0Point Opening1Point (SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) {i}) {rs} = {root} := by\n'
 s+=f'  rw [ProductPoint{i}Shape]\n  unfold pointMle\n  rw ['+','.join(f'ProductPoint{i}Factor{d}Shape' for d in range(5))+']\n  rw ['+','.join(f'ProductPoint{i}Contraction{d}Shape' for d in range(5))+']\n'
 s+='  simp only ['+','.join(ancestors(root,pt['contractions']))+']\n  rfl\n'
 s+=f'#print axioms ProductPart{i+1}Shape\nend AspisRefine.PinnedArithmetic\n'
 (out/f'AspisPinnedProductPart{i+1}.lean').write_text(s)
