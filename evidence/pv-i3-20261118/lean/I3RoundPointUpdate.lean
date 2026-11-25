import I3RoundSampleNode
import I3DefaultReadCoherence
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem round_index_word (platform : I1.PlatformWord64) (round : U32) (hr : round.val < 10) :
    (UScalar.cast .Usize round).val=round.val := by
  rw [UScalar.cast_val_eq]
  change round.val%2^System.Platform.numBits=round.val
  rw [platform]
  exact Nat.mod_eq_of_lt (by omega)

theorem round_point_update (platform : I1.PlatformWord64) (round : U32) (hr : round.val < 10)
    (before after : Array aspis_core.field.QM31 10#usize)
    (cb : ∀ q ∈ before.val, CanonQM31 q) (base : Nat → QM31Exact)
    (ep : ∀ i, i < round.val → absQM31 before[i]! =base i)
    (q : aspis_core.field.QM31) (cq : CanonQM31 q) (v : QM31Exact) (eq : absQM31 q=v)
    (success : Array.update before (UScalar.cast .Usize round) q=ok after) :
    (∀ q ∈ after.val, CanonQM31 q) ∧ ∀ i, i ≤ round.val →
      (selectorLine base round.val i).eval v=absQM31 after[i]! := by
  have ei := round_index_word platform round hr
  refine ⟨array_update_predicate CanonQM31 before after _ q cb cq success,?_⟩
  intro i hi
  by_cases he : i=round.val
  · subst i
    simp only [selectorLine,ite_true,Polynomial.eval_X]
    rw [←ei]
    rw [I2.update_read_written before after _ q (by simpa only [Array.length,Array.property,ei,show (10#usize).val=10 from rfl] using hr) success]
    exact eq.symm
  · have hil : i < round.val := by omega
    have hn : (UScalar.cast .Usize round).val≠i := by rw [ei]; omega
    rw [I2.update_read_frame before after _ q i hn success,ep i hil]
    simp [selectorLine,he]

#print axioms round_index_word
#print axioms round_point_update
end I3
