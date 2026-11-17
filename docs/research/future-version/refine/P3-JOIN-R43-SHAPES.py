from pathlib import Path
import json,re
rec=Path(__file__).parent;out=rec.parent/'lean/refine';dag=json.loads((rec/'P3-JOIN-R43-DAG.json').read_text());nodes={n['name']:n for n in dag['nodes']}
head='''set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase AspisR1 AspisFuture.StageD
open AspisRefine.Pinned
open AspisWeightsModel AspisWeightsFactors AspisWeightsComponents AspisWeightsInactive AspisWeightsLibra
open scoped BigOperators
attribute [local irreducible] word TerminalChallenges Opening0Point Opening1Point PinnedKappa
'''
rs=' '.join(f'(LiteralOpeningView.eK Final{i:02}Point)' for i in range(6))
def ancestors(root,stop=()):
 seen=set()
 def add(n):
  if n not in nodes or n in seen or n in stop:return
  seen.add(n)
  for a in nodes[n]['args']:add(a)
 add(root);return sorted(seen)
common='Fin.sum_univ_succ,Fin.sum_univ_zero,RingHom.id_apply,product_word_zero,product_word_one,product_word_two'
parts=dag['parts'];defs=['groupedInactiveTensor,inactiveTensor,maskColumn,groupSum,ProductRoundList,eqw',
'pointMle,scalarFactor,digitDot,pointFactor,pairFactor,SemanticTransport.points,SelectedOpeningFunctionals.alpha,ProductSemantic,eqw,R0P.SemSource.successorPoint,R0P.SemSource.succCarry,R0P.SemSource.xor12Point']
mods=[]
for i,root in enumerate(parts):
 last=int(root[-4:])//75;mod=f'AspisPinnedProductPart{i}';mods.append(mod)
 s=f'import AspisPinnedProductChunk{last:02}\nimport AspisPinnedProductShape\n'+head
 if i==0:expr='groupedInactiveTensor Opening0Point Opening1Point (fun j => eqw (RingHom.id WideExact) ProductRoundList j.val)';ds=defs[0]
 elif i<4:expr=f'pointMle (RingHom.id WideExact) Opening0Point Opening1Point (SemanticTransport.points (SelectedOpeningFunctionals.alpha ProductSemantic) {i-1}) {rs}';ds=defs[1]
 elif i==4:expr='factoredAt ProductRoundList (SelectedOpeningFunctionals.alpha ProductSemantic) Opening0Point Opening1Point';ds='factoredAt,factored,low,all4,first3,first2,term,ProductRoundList,eqw,SelectedOpeningFunctionals.alpha,ProductSemantic'
 else:
  k=i-5;x,y=dag['circles'][k];expr=f'circleMle (RingHom.id WideExact) Opening0Point Opening1Point {x} {y} {rs}';ds='circleMle,scalarFactor,digitDot,circleFactor,lineFactor,AspisCircleTensorBinding.doubledFactor,eqw'
 s+=f'theorem ProductPart{i}Shape : {expr} = {root} := by\n'
 ns=ancestors(root,dag['circles'][i-5] if i>=5 else ())
 s+='  simp only ['+','.join(ns)+','+ds+','+common+']\n  rfl\n'
 s+=f'#print axioms ProductPart{i}Shape\nend AspisRefine.PinnedArithmetic\n'
 (out/(mod+'.lean')).write_text(s)
(rec/'P3-JOIN-R43-SHAPE-MODULES.json').write_text(json.dumps(mods,indent=2)+'\n')
