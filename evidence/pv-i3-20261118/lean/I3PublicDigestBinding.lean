import I3PublicDigestPrefixNative
import I3DigestSelectedBinding
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
theorem public_digest_binding_polynomial
    (platform : I1.PlatformWord64) (opened : SixteenQ)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ opened.val, CanonQM31 q)
    (high low z : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!)
    (el : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (ez : ∀ i, i < 16 → (z i).eval x=absQM31 opened[i]!)
    (before out : Array aspis_core.field.QM31 8#usize) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (old : Nat → Polynomial QM31Exact) (eb : ∀ i, i < 8 → (old i).eval x=absQM31 before[i]!)
    (block lane : Usize) (expected : Array aspis_core.field.M31 8#usize) (ce : ∀ q ∈ expected.val, CanonM31 q)
    (success : nativePublicDigestBinding before opened selectors block lane expected=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ i, i < 8 →
      (digestPublicBindingPolynomial high low z old block lane expected i).eval x=absQM31 out[i]! := by
  unfold nativePublicDigestBinding at success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  exact digest_selected_binding_polynomial platform selectors opened (digestPublicRow block lane)
    0#usize expected false ch cl cz ce (by decide) high low z old x eh el ez before out cb eb q hq success

#print axioms public_digest_binding_polynomial
end I3
