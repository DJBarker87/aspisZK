exec(open('docs/research/future-version/refine/P3-JOIN-R43-SHAPES.py').read().split('mods=[]')[0])
mods=[]
for i,root in enumerate(dag['queries']):
 mod=f'AspisPinnedProductQuery{i:02}';mods.append(mod);last=int(root[-4:])//75
 s=f'import AspisPinnedProductChunk{last:02}\nimport AspisPinnedProductShape\nimport AspisPinnedFinalCoordinates\nimport AspisPinnedSecondGeometry{i:02}\n'+head+'attribute [local irreducible] AspisV5FriReleasedLineGeometry.storedLine17X AspisRefine.modelGeometry\n'
 q=int(json.loads((rec/'P3-JOIN-R40-SECOND-DATA.json').read_text())[i]['query'])
 src=(out/f'AspisPinnedSecondGeometry{i:02}.lean').read_text();gx=int(re.search(f'theorem SecondGeometry{i:02}X2.*?= \\((\\d+) : ZMod',src,re.S).group(1))
 word=f'(word {gx} 0 0 0 0 0 0 0)'
 s+=f'theorem ProductQuery{i:02}Geometry : AspisRefine.modelGeometry (pinnedQueries ⟨{i},by omega⟩) ⟨4,by omega⟩ = ({gx}:M31Exact) := by\n  rw [product_geometry]\n  exact SecondGeometry{i:02}X2\n'
 s+=f'theorem ProductQuery{i:02}Shape :\n    (List.zipWith (fun r t => 1+r*(t-1)) ProductRoundList\n      (AspisRefine.finalQueryFactors (algebraMap M31Exact WideExact\n        (2*(AspisRefine.modelGeometry (pinnedQueries ⟨{i},by omega⟩) ⟨4,by omega⟩)^2-1)))).prod = {root} := by\n'
 s+=f'  rw [ProductQuery{i:02}Geometry,product_map_node]\n'
 s+=f'  rw [show algebraMap M31Exact WideExact ({gx}:M31Exact) = {word} from embedded_scalar_word {gx}]\n'
 s+='  simp only ['+','.join(ancestors(root))+',ProductRoundList,AspisRefine.finalQueryFactors,AspisCircleTensorBinding.doubledFactor,List.zipWith_cons_cons,List.zipWith_nil_left,List.prod_cons,List.prod_nil,product_word_zero,product_word_one,product_word_two]\n  rfl\n'
 for x in ['Geometry','Shape']:s+=f'#print axioms ProductQuery{i:02}{x}\n'
 (out/(mod+'.lean')).write_text(s+'end AspisRefine.PinnedArithmetic\n')
(rec/'P3-JOIN-R43-QUERY-MODULES.json').write_text(json.dumps(mods,indent=2)+'\n')
