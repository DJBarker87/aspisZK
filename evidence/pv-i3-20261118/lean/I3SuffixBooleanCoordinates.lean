import I3SuffixBitField
import I3SuffixLoopReadback
import I3SuffixClosedForm
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem set_suffix_boolean_coordinates (platform : I1.PlatformWord64) (round remaining : U32) (assignment : Usize)
    (hr : round.val+remaining.val=9) (before out : Array aspis_core.field.QM31 10#usize)
    (cb : ∀ q ∈ before.val, CanonQM31 q)
    (success : host_sumcheck.set_suffix before round remaining assignment=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ i, round.val < i → i < 10 →
      absQM31 out[i]! =if (assignment.val/2^(9-i))%2=0 then 0 else 1 := by
  let old : Nat → Polynomial QM31Exact := fun i => C (absQM31 before[i]!)
  obtain ⟨co,eo⟩ := set_suffix_polynomial platform round remaining assignment (by omega) old 0 before out cb
    (by intro i hi; exact Polynomial.eval_C) success
  refine ⟨co,?_⟩
  intro i hlo hi
  have e := eo i hi
  rw [suffix_update_closed platform old round remaining assignment (by omega) _ le_rfl,
    if_pos (by omega),Polynomial.eval_C] at e
  have hoff : i-round.val-1 < remaining.val := by omega
  have ew := digest_shift_word (i-round.val-1) (by omega)
  have es := suffix_bit_field platform remaining (digestShiftWord (i-round.val-1)) assignment
    (by omega) (by rw [ew]; exact hoff)
  have ee : remaining.val-1-(digestShiftWord (i-round.val-1)).val=9-i := by rw [ew]; omega
  rw [ee] at es
  exact e.symm.trans es

#print axioms set_suffix_boolean_coordinates
end I3
