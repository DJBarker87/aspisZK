import AspisFinalDotScalar
import AspisReduceRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing

/-- Private reducer's u64 subtract has no underflow on its guarded branch. -/
theorem final_dot_sub_no_wrap (x y : U64) (h : y.val ≤ x.val) :
    (U64.wrapping_sub x y).val = x.val-y.val := by
  rw [U64.wrapping_sub_val_eq,UScalar.size_def]
  have hx := U64.le_max x
  have hy := U64.le_max y
  change (x.val+(18446744073709551616-y.val))%18446744073709551616 = x.val-y.val
  have he : x.val+(18446744073709551616-y.val) = x.val-y.val+18446744073709551616 := by omega
  rw [he,Nat.add_mod]
  simp [Nat.mod_eq_of_lt (show x.val-y.val < 18446744073709551616 by omega)]

/-- Total source refinement for the private canonical reducer. The u64
subtraction-before-cast is proved from the guard; no wrapping site is skipped. -/
theorem final_dot_reduce (x : U64) :
    ∃ y, canonical.reduce x = Result.ok y ∧ CanonM31 y ∧ absM31 y = (x.val : M31Exact) := by
  let p := core.convert.num.FromU64U32.from canonical.P
  have hp : p.val = P := by simp [p,final_dot_prime,emitted_P_val]
  have hpcast : p = UScalar.cast .U64 aspis_core.field.P := by
    dsimp only [p]
    rw [final_dot_prime]
    rfl
  let x1 := U64.wrapping_add (x &&& p) (U64.wrapping_shr x 31#u32)
  let x2 := U64.wrapping_add (x1 &&& p) (U64.wrapping_shr x1 31#u32)
  have ex : x2.val = mersenneFold (mersenneFold x.val) := by
    simpa only [x2,x1,hpcast] using reduce_second_no_wrap x
  have bx : x2.val ≤ P+3 := by
    rw [ex]
    exact mersenneFold_second_bound _ (mersenneFold_u64_bound _ (by have := U64.le_max x; omega))
  have residue : (x2.val : M31Exact) = (x.val : M31Exact) := by
    rw [ex,mersenneFold_residue,mersenneFold_residue]
  by_cases hg : p ≤ x2
  · have hval : P ≤ x2.val := by change p.val ≤ x2.val at hg; simpa [hp] using hg
    have es := final_dot_sub_no_wrap x2 p (by simpa [hp] using hval)
    have bs : (U64.wrapping_sub x2 p).val < 2^UScalarTy.U32.numBits := by
      rw [es,hp]; change x2.val-P < 4294967296; unfold P at bx; omega
    have ec := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 (U64.wrapping_sub x2 p) bs
    refine ⟨UScalar.cast .U32 (U64.wrapping_sub x2 p),?_,?_,?_⟩
    · simp only [canonical.reduce,bind_lift]
      change (if x2 ≥ p then _ else _) = _
      simp [hg,x2,x1,p]
    · unfold CanonM31
      rw [ec,es,hp]; unfold P at bx ⊢; omega
    · unfold absM31
      rw [ec,es,hp,Nat.cast_sub hval,ZMod.natCast_self,sub_zero,residue]
  · have hval : x2.val < P := by change ¬p.val ≤ x2.val at hg; rw [hp] at hg; omega
    have ec := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x2 (by
      change x2.val < 4294967296; unfold P at hval; omega)
    refine ⟨UScalar.cast .U32 x2,?_,?_,?_⟩
    · simp only [canonical.reduce,bind_lift]
      change (if x2 ≥ p then _ else _) = _
      simp [hg,x2,x1,p]
    · simpa only [CanonM31,ec] using hval
    · simpa only [absM31,ec] using residue

#print axioms final_dot_sub_no_wrap
#print axioms final_dot_reduce
end AspisRefine
