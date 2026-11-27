import I3DigestLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem digest_binding_polynomial (platform : I1.PlatformWord64)
    (selector : aspis_core.field.QM31) (opened : SixteenQ) (start : Usize)
    (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool)
    (cs : CanonQM31 selector) (cz : ∀ q ∈ opened.val, CanonQM31 q)
    (ce : ∀ q ∈ expected.val, CanonM31 q) (hb : start.val+8 ≤ 16)
    (old p : Nat → Polynomial QM31Exact) (s : Polynomial QM31Exact) (x : QM31Exact)
    (es : absQM31 selector=s.eval x) (ez : ∀ j, j < 16 → (p j).eval x=absQM31 opened[j]!)
    (before out : Array aspis_core.field.QM31 8#usize) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (eb : ∀ j, j < 8 → (old j).eval x=absQM31 before[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding before selector opened start expected tweak=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 8 →
      (digestPrefixPolynomial old p s start.val expected tweak 8 j).eval x=absQM31 out[j]! := by
  apply digest_loop_polynomial platform selector opened start expected tweak cs cz ce hb old p s x es ez before out cb eb
  simpa only [aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding,
    aspis_statement.poseidon2.DIGEST_ELEMS] using success

#print axioms digest_binding_polynomial
end I3
