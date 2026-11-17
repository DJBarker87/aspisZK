"""Finish only bounded index conditions before reflexivity, never field arithmetic."""
from pathlib import Path
import re
rec=Path(__file__).parent;out=rec.parent/'lean/refine'
small='Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul,Nat.reducePow,Nat.reduceDiv,Nat.reduceMod,Nat.reduceEqDiff,Nat.reduceLT,Fin.reduceEq,Fin.isValue,Fin.val_zero,Fin.val_succ,ite_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_succ'
mods=['AspisPinnedProductEqs','AspisPinnedProductGroups','AspisPinnedProductPoints','AspisPinnedProductCircles','AspisPinnedProductRelation','AspisPinnedProductQuerySum']+[f'AspisPinnedProductPart{i}' for i in range(7)]+[f'AspisPinnedProductQuery{i:02}' for i in range(22)]+[f'AspisPinnedProductGroup{i:02}' for i in range(12)]
for m in mods:
 p=out/(m+'.lean');s=p.read_text()
 # The only conditional table left in segment heads is the fixed group vector.
 if re.fullmatch('AspisPinnedProductGroup\\d\\d',m):s=s.replace('simp only [ProductGroup','simp only [AspisWeightsInactive.group,ProductGroup')
 if 'Part' in m:s=s.replace('pointFactor,pairFactor,','pointFactor,AspisR1.d18Tau,pairFactor,')
 def finish(z):
  args=z[1]
  if small not in args:args+=','+small
  return 'simp only ['+args+'] <;> rfl'
 s=re.sub(r'simp only \[([^\n]*)\]\n\s*rfl',finish,s)
 s=re.sub(r'simp only \[([^\n]*)\] <;> rfl',finish,s)
 if m=='AspisPinnedProductGroups' and 'Nat.testBit' not in s:s=s.replace('maskColumn,','maskColumn,AspisWeightsInactive.masks,Nat.testBit,Nat.reduceShiftRight,Nat.reduceAnd,Nat.reduceBNe,Bool.false_eq_true,Bool.true_eq_false,')
 if 'set_option linter.unusedSimpArgs false' not in s:s=s.replace('set_option autoImplicit false','set_option autoImplicit false\nset_option linter.unusedSimpArgs false')
 if ('Part' in m or m=='AspisPinnedProductCircles') and 'irreducible] AspisR1.RoundPairing.quarter' not in s:s=s.replace('noncomputable section','attribute [local irreducible] AspisR1.RoundPairing.quarter Inv.inv\nnoncomputable section')
 if (m.startswith('AspisPinnedProductPart') and m!='AspisPinnedProductPart0') or m=='AspisPinnedProductCircles':s=s.replace('product_word_one,','product_word_one,pow_zero,pow_one,zero_add,add_zero,one_mul,mul_one,') if 'pow_zero,pow_one,zero_add' not in s else s
 if ((m.startswith('AspisPinnedProductPart') and m!='AspisPinnedProductPart0') or m in ['AspisPinnedProductCircles','AspisPinnedProductRelation','AspisPinnedProductQuerySum']) and 'irreducible] HAdd.hAdd' not in s:s=s.replace('noncomputable section','attribute [local irreducible] HAdd.hAdd HSub.hSub HMul.hMul HPow.hPow HDiv.hDiv Neg.neg\nnoncomputable section')
 if 'irreducible] HAdd.hAdd' in s and 'Fin.val_ofNat' not in s:s=s.replace('Fin.val_succ,','Fin.val_succ,Fin.val_ofNat,')
 if 'irreducible] HAdd.hAdd' in s:
  if 'import AspisPinnedProductFiniteValues' not in s:s='import AspisPinnedProductFiniteValues\n'+s
  literals=','.join(f'product_fin{n}_val{j:02}' for n in [2,4,5,7,10,22] for j in range(n))
  if literals not in s:s=s.replace('Fin.val_ofNat,','Fin.val_ofNat,'+literals+',')
 p.write_text(s)
