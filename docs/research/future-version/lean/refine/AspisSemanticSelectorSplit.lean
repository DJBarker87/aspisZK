import AspisSemanticHorner
import AspisPreparedInvariantRefine
import AspisSemanticPoseidonOutput
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

/-- One symbolic binary split, in the native most-significant-coordinate order. -/
def selectorSplitValue {N : Usize} (a : Array aspis_core.field.QM31 N)
    (x : aspis_core.field.QM31) (count : Nat) (j : Fin N.val) : QM31Exact :=
  if j.val < 2*count then
    if j.val%2=0 then
      absQM31 (arrayAt a ⟨j.val/2,by have := j.isLt; omega⟩)*(1-absQM31 x)
    else absQM31 (arrayAt a ⟨j.val/2,by have := j.isLt; omega⟩)*absQM31 x
  else absQM31 (arrayAt a j)

/-- Exact full descending in-place selector split. The prefix of parent
cells is read before it is overwritten. No numeral expansion is evaluated. -/
theorem selector_split_refines {N : Usize} (a : Array aspis_core.field.QM31 N)
    (p : aspis_core.field.PreparedQm31Multiplier) (x : aspis_core.field.QM31)
    (i : Usize) (hp : PreparedInv p x) (ca : ∀ j, CanonQM31 (arrayAt a j))
    (hn : N.val≤64) (hi : 2*i.val≤N.val) :
    ∃ out, Selectors.expand_loop0_loop0 a p i=.ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=selectorSplitValue a x i.val j) := by
  by_cases hpos : (0 : Nat) < i.val
  · let k := Usize.wrapping_sub i 1#usize
    have ek : k.val=i.val-1 := by
      simp only [k,usize_sub_no_wrap i 1#usize (by scalar_tac),show (1#usize).val=1 from by scalar_tac]
    have hk : k.val<N.val := by omega
    let j : Fin N.val := ⟨k.val,hk⟩
    obtain ⟨r,hr,cr,er⟩ := prepared_mul_invariant_refines p x (arrayAt a j) hp (ca j)
    obtain ⟨l,hl,cl,el⟩ := qm31_sub_refines (arrayAt a j) r (ca j) cr
    let left := Usize.wrapping_mul 2#usize k
    let right := Usize.wrapping_add left 1#usize
    have hw : 128 < UScalar.size UScalarTy.Usize := by
      rw [UScalar.size_def]; change 128<2^System.Platform.numBits
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    have eleft : left.val=2*k.val := by
      simp only [left,Usize.wrapping_mul_val_eq,show (2#usize).val=2 from by scalar_tac]
      exact Nat.mod_eq_of_lt (by omega)
    have eright : right.val=2*k.val+1 := by
      simp only [right,Usize.wrapping_add_val_eq,eleft,show (1#usize).val=1 from by scalar_tac]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨a1,h1,e1⟩ := state_array_update a left l (by omega)
    have c1 : ∀ j, CanonQM31 (arrayAt a1 j) := by
      intro j; rw [e1]; split_ifs; exact cl; exact ca j
    obtain ⟨a2,h2,e2⟩ := state_array_update a1 right r (by omega)
    have c2 : ∀ j, CanonQM31 (arrayAt a2 j) := by
      intro j; rw [e2]; split_ifs; exact cr; exact c1 j
    obtain ⟨out,ho,co,eo⟩ := selector_split_refines a2 p x k hp c2 hn (by omega)
    refine ⟨out,?_,co,?_⟩
    · have body : Selectors.expand_loop0_loop0.body p a i=.ok (.cont (a2,k)) := by
        have hg : i>0#usize := by scalar_tac
        dsimp only [j] at hr hl
        simp only [Selectors.expand_loop0_loop0.body,hg,ite_true,lift,bind_ok,
          array_index_at a k hk,hr,hl,h1,h2,k,left,right]
      unfold Selectors.expand_loop0_loop0
      rw [loop.eq_1]
      simp only [uncurry,body,bind_ok]
      exact ho
    · intro t
      rw [eo]
      unfold selectorSplitValue
      by_cases ht : t.val<2*k.val
      · have ht' : t.val<2*i.val := by omega
        rw [if_pos ht,if_pos ht']
        have parent : arrayAt a2 ⟨t.val/2,by omega⟩=arrayAt a ⟨t.val/2,by omega⟩ := by
          rw [e2,e1]
          simp only [Fin.val_mk,eright,eleft,
            if_neg (show t.val/2≠2*k.val+1 by omega),
            if_neg (show t.val/2≠2*k.val by omega)]
        rw [parent]
      · rw [if_neg ht]
        rw [e2,e1]
        by_cases htl : t.val=2*k.val
        · have ht' : t.val<2*i.val := by omega
          rw [if_neg (show t.val≠right.val by omega),if_pos (show t.val=left.val by omega),if_pos ht',
            if_pos (show t.val%2=0 by omega),el,er]
          have parent : (⟨t.val/2,by have := t.isLt; omega⟩ : Fin N.val)=j := by
            apply Fin.ext; dsimp only [j]; omega
          rw [parent]
          ring
        · by_cases htr : t.val=2*k.val+1
          · have ht' : t.val<2*i.val := by omega
            rw [if_pos (show t.val=right.val by omega),if_pos ht',
              if_neg (show ¬t.val%2=0 by omega),er]
            have parent : (⟨t.val/2,by have := t.isLt; omega⟩ : Fin N.val)=j := by
              apply Fin.ext; dsimp only [j]; omega
            rw [parent]
            ring
          · have ht' : ¬t.val<2*i.val := by omega
            simp only [eright,eleft,if_neg htr,if_neg htl,if_neg ht']
  · refine ⟨a,?_,ca,?_⟩
    · have hg : ¬i>0#usize := by scalar_tac
      unfold Selectors.expand_loop0_loop0
      rw [loop.eq_1]
      simp only [uncurry,Selectors.expand_loop0_loop0.body,hg,ite_false,bind_ok]
    · intro j
      simp only [selectorSplitValue,if_neg (show ¬j.val<2*i.val by omega)]
termination_by i.val
decreasing_by
  rw [usize_sub_no_wrap i 1#usize (by scalar_tac)]
  scalar_tac

#print axioms selectorSplitValue
#print axioms selector_split_refines
end AspisRefine.Semantic
