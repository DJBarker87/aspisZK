import I3DigestStep
import I3DotIterator
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem digest_loop_polynomial (platform : I1.PlatformWord64)
    (selector : aspis_core.field.QM31) (opened : SixteenQ) (start : Usize)
    (expected : Array aspis_core.field.M31 8#usize) (tweak : Bool)
    (cs : CanonQM31 selector) (cz : ∀ q ∈ opened.val, CanonQM31 q)
    (ce : ∀ q ∈ expected.val, CanonM31 q) (hb : start.val+8 ≤ 16)
    (old p : Nat → Polynomial QM31Exact) (s : Polynomial QM31Exact) (x : QM31Exact)
    (es : absQM31 selector=s.eval x) (ez : ∀ j, j < 16 → (p j).eval x=absQM31 opened[j]!)
    (before out : Array aspis_core.field.QM31 8#usize) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (eb : ∀ j, j < 8 → (old j).eval x=absQM31 before[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop
      {start:=0#usize,«end»:=8#usize} before selector opened start expected tweak=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 8 →
      (digestPrefixPolynomial old p s start.val expected tweak 8 j).eval x=absQM31 out[j]! := by
  apply I1.loop_return_invariant
    (fun state => aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop.body selector opened start expected tweak state.1 state.2)
    (fun state => state.1.end.val=8 ∧ state.1.start.val ≤ 8 ∧ (∀ q ∈ state.2.val, CanonQM31 q) ∧
      ∀ j, j < 8 → (digestPrefixPolynomial old p s start.val expected tweak state.1.start.val j).eval x=absQM31 state.2[j]!)
    (fun result => (∀ q ∈ result.val, CanonQM31 q) ∧ ∀ j, j < 8 →
      (digestPrefixPolynomial old p s start.val expected tweak 8 j).eval x=absQM31 result[j]!)
    ?_ ({start:=0#usize,«end»:=8#usize},before) ⟨rfl,by change 0 ≤ 8; decide,cb,eb⟩ out success
  rintro ⟨it,current⟩ ⟨he,hi,cc,ec⟩ flow hh
  dsimp only at he hi cc ec
  have hh0 := hh
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop.body at hh
  obtain ⟨⟨o,it1⟩,hn,hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    have hd := small_next_none 8 (by decide) it it1 he hi hn
    cases Result.ok_injective hh
    exact ⟨cc,by simpa only [hd] using ec⟩
  | some lane =>
    obtain ⟨ek,ek1,ee,hlt⟩ := small_next_some 8 (by decide) it it1 lane he hi hn
    obtain ⟨after,ef,co,eo⟩ := digest_step_polynomial platform selector opened start expected tweak cs cz ce hb old p s x es ez
      it it1 lane (by simpa [ek] using hlt) current cc (by simpa only [ek] using ec) flow hn hh0
    subst flow
    exact ⟨by rw [ee]; exact he,by rw [ek1]; omega,co,by simpa only [ek,ek1] using eo⟩

#print axioms digest_loop_polynomial
end I3
