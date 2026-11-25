import I3SuffixClosedForm
import I3SuffixLoopReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem set_suffix_query (platform : I1.PlatformWord64) (round remaining : U32) (assignment : Usize)
    (hr : round.val+remaining.val=9) (base : Nat → QM31Exact) (x : QM31Exact)
    (before out : Array aspis_core.field.QM31 10#usize) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (ep : ∀ i, i ≤ round.val → (selectorLine base round.val i).eval x=absQM31 before[i]!)
    (success : host_sumcheck.set_suffix before round remaining assignment=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧
      (∀ i, i ≤ round.val → (selectorLine base round.val i).eval x=absQM31 out[i]!) ∧
      ∀ i, i < 10 →
        (selectorLine (suffixBase base round remaining assignment remaining.val) round.val i).eval x=absQM31 out[i]! := by
  let old : Nat → Polynomial QM31Exact := fun i => C (absQM31 before[i]!)
  obtain ⟨co,eo⟩ := set_suffix_polynomial platform round remaining assignment (by omega) old x before out cb
    (by intro i hi; exact Polynomial.eval_C) success
  have eread : ∀ i, i < 10 →
      (suffixUpdatePolynomial (selectorLine base round.val) round remaining assignment remaining.val i).eval x=absQM31 out[i]! := by
    intro i hi
    exact (suffix_update_eval_prefix platform old (selectorLine base round.val) round remaining assignment hr x
      (by intro k hk; exact (Polynomial.eval_C).trans (ep k hk).symm) i hi).symm.trans (eo i hi)
  refine ⟨co,?_,?_⟩
  · intro i hi
    have e := eread i (by omega)
    rw [suffix_update_closed platform _ round remaining assignment (by omega) _ le_rfl i,
      if_neg (by omega)] at e
    exact e
  · intro i hi
    rw [←suffix_update_line platform base round remaining assignment (by omega) remaining.val le_rfl]
    exact eread i hi

#print axioms set_suffix_query
end I3
