import I3PublicDigestBinding
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
theorem public_digest_prefix_polynomial
    (platform : I1.PlatformWord64) (opened : SixteenQ)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ opened.val, CanonQM31 q)
    (high low z : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!)
    (el : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (ez : ∀ i, i < 16 → (z i).eval x=absQM31 opened[i]!)
    (sp : DigestPublic) (cp : DigestPublicCanonical sp) (out : Array aspis_core.field.QM31 8#usize)
    (success : nativePublicDigestPrefix sp opened selectors=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ i, i < 8 →
      (digestPublicPrefixPolynomial sp high low z i).eval x=absQM31 out[i]! := by
  unfold nativePublicDigestPrefix at success
  obtain ⟨d1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨d2,h2,success⟩ := I1.bind_returns _ _ _ success
  have c0 := I1.array_repeat_preserves CanonQM31 8#usize aspis_core.field.QM31.ZERO qm31_zero_canon
  have e0 : ∀ i, i < 8 → (0 : Polynomial QM31Exact).eval x=
      absQM31 (Array.repeat 8#usize aspis_core.field.QM31.ZERO)[i]! := by
    intro i hi
    change i < (8#usize).val at hi
    simp only [Array.getElem!_Nat_eq,Array.repeat_val,List.getElem!_replicate,hi,ite_true,absQM31_zero,Polynomial.eval_zero]
  obtain ⟨c1,e1⟩ := public_digest_binding_polynomial platform opened selectors ch cl cz high low z x eh el ez
    _ d1 c0 (fun _ => 0) e0 56#usize 11#usize sp.anchor cp.anchor h1
  obtain ⟨c2,e2⟩ := public_digest_binding_polynomial platform opened selectors ch cl cz high low z x eh el ez
    d1 d2 c1 (digestAnchorPolynomial sp high low z) e1 26#usize 11#usize sp.nullifier cp.nullifier h2
  cases er : sp.recipient with
  | none =>
    simp only [er,bind_tc_eq,bind_ok] at success
    obtain ⟨co,eo⟩ := public_digest_binding_polynomial platform opened selectors ch cl cz high low z x eh el ez
      d2 out c2 (digestNullifierPolynomial sp high low z) e2 32#usize 11#usize sp.change cp.change success
    exact ⟨co,by simpa only [digestPublicPrefixPolynomial,digestRecipientPolynomial,er] using eo⟩
  | some a =>
    simp only [er] at success
    obtain ⟨d3,h3,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨c3,e3⟩ := public_digest_binding_polynomial platform opened selectors ch cl cz high low z x eh el ez
      d2 d3 c2 (digestNullifierPolynomial sp high low z) e2 29#usize 11#usize a (cp.recipient a er) h3
    obtain ⟨co,eo⟩ := public_digest_binding_polynomial platform opened selectors ch cl cz high low z x eh el ez
      d3 out c3 (digestPublicBindingPolynomial high low z (digestNullifierPolynomial sp high low z) 29#usize 11#usize a)
      e3 32#usize 11#usize sp.change cp.change success
    exact ⟨co,by simpa only [digestPublicPrefixPolynomial,digestRecipientPolynomial,er] using eo⟩

#print axioms public_digest_prefix_polynomial
end I3
