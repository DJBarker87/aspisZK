import AspisSemanticPreweightedLoop
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Groups outside the window contribute zero; no concrete field reduction. -/
theorem preweighted_group_zero {N : Usize} (a : Array aspis_core.field.QM31 N)
    (start g : Nat) (h : g < start/4 ∨ (start+N.val-1)/4 < g) (hn : 0<N.val) :
    preweightedGroup a start g = 0 := by
  have lanes (k : Fin 4) : preweightedLane a start (4*g+k.val)=aspis_core.field.QM31.ZERO := by
    unfold preweightedLane
    apply dif_neg
    have := k.isLt
    omega
  simp only [preweightedGroup,lanes,absQM31_zero,R0P.poseidonPackingFormula,mul_zero,add_zero]

/-- Complete emitted add_preweighted on its bounded nonempty caller domain.
All wrapping arithmetic, inclusive iteration, reads, writes and packing
preconditions are proved internally. -/
theorem add_preweighted_refines {N : Usize} (a : Array aspis_core.field.QM31 N)
    (packed : Array aspis_core.field.QM31 24#usize) (start : Usize)
    (h : start.val+N.val≤96) (hn : 0<N.val)
    (hc : ∀ j, CanonQM31 (arrayAt a j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ out, add_preweighted packed start a = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j) = absQM31 (arrayAt packed j) +
        preweightedGroup a start.val j.val) := by
  have hw : 96 < UScalar.size UScalarTy.Usize := by
    rw [UScalar.size_def]
    change 96 < 2^System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hadd : (Usize.wrapping_add start N).val=start.val+N.val := by
    rw [Usize.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hsub : (Usize.wrapping_sub (Usize.wrapping_add start N) 1#usize).val=start.val+N.val-1 := by
    rw [Usize.wrapping_sub_val_eq,hadd]
    simp only [show (1#usize).val=1 from by scalar_tac]
    rw [show start.val+N.val+(UScalar.size UScalarTy.Usize-1)=
        (start.val+N.val-1)+UScalar.size UScalarTy.Usize from by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨first,hfirst,efirst⟩ := UScalar.div_spec start (y:=4#usize) (by decide)
  obtain ⟨last,hlast,elast⟩ := UScalar.div_spec
    (Usize.wrapping_sub (Usize.wrapping_add start N) 1#usize) (y:=4#usize) (by decide)
  simp only [show (4#usize).val=4 from by scalar_tac,hsub] at efirst elast
  let iter : core.ops.range.RangeInclusive Usize := ⟨first,last,false⟩
  obtain ⟨out,ho,co,eo⟩ := preweighted_loop a packed start iter h
    (by dsimp only [iter]; rw [elast]; omega) hc cp
  refine ⟨out,?_,co,?_⟩
  · simp only [add_preweighted,hfirst,lift,hlast,bind_ok,core.ops.range.RangeInclusive.new]
    exact ho
  · intro j
    rw [eo]
    simp only [iter,true_and,efirst,elast]
    by_cases hi : start.val/4≤j.val ∧ j.val≤(start.val+N.val-1)/4
    · rw [if_pos hi]
    · rw [if_neg hi,preweighted_group_zero a start.val j.val (by omega) hn]

#print axioms preweighted_group_zero
#print axioms add_preweighted_refines
end AspisRefine.Semantic
