import I3PathFlow
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem path_loop_polynomial (platform : I1.PlatformWord64)
    (selector bit : aspis_core.field.QM31) (z succ : SixteenQ)
    (csel : CanonQM31 selector) (cbit : CanonQM31 bit)
    (cz : ∀ q ∈ z.val, CanonQM31 q) (cs : ∀ q ∈ succ.val, CanonQM31 q)
    (s b : Polynomial QM31Exact) (p ps : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (es : absQM31 selector=s.eval x) (eb : absQM31 bit=b.eval x)
    (ez : ∀ j, j < 16 → (p j).eval x=absQM31 z[j]!)
    (et : ∀ j, j < 16 → (ps j).eval x=absQM31 succ[j]!)
    (before out : Array aspis_core.field.QM31 17#usize) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (ep : ∀ j, j < 17 → (pathPrefixPolynomial s b p ps 0 j).eval x=absQM31 before[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop
      {start:=0#usize,«end»:=8#usize} selector z succ bit before=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 17 →
      (pathPrefixPolynomial s b p ps 8 j).eval x=absQM31 out[j]! := by
  apply I1.loop_return_invariant
    (fun state => aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop.body selector z succ bit state.1 state.2)
    (fun state => state.1.end.val=8 ∧ state.1.start.val ≤ 8 ∧ (∀ q ∈ state.2.val, CanonQM31 q) ∧
      ∀ j, j < 17 → (pathPrefixPolynomial s b p ps state.1.start.val j).eval x=absQM31 state.2[j]!)
    (fun result => (∀ q ∈ result.val, CanonQM31 q) ∧ ∀ j, j < 17 →
      (pathPrefixPolynomial s b p ps 8 j).eval x=absQM31 result[j]!)
    ?_ ({start:=0#usize,«end»:=8#usize},before) ⟨rfl,by change 0 ≤ 8; decide,cb,ep⟩ out success
  rintro ⟨it,current⟩ ⟨he,hi,cc,ec⟩ flow hh
  dsimp only at he hi cc ec
  have hh0 := hh
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.path_lanes_literal_loop.body at hh
  obtain ⟨next,hn,hh⟩ := I1.bind_returns _ _ _ hh
  rcases next with ⟨o,it1⟩
  cases o with
  | none =>
    have hd := small_next_none 8 (by decide) it it1 he hi hn
    cases Result.ok_injective hh
    exact ⟨cc,by simpa only [hd] using ec⟩
  | some k =>
    obtain ⟨ek,ek1,ee,hlt⟩ := small_next_some 8 (by decide) it it1 k he hi hn
    obtain ⟨out1,eflow⟩ := path_body_cont selector bit z succ it it1 k current flow hn hh0
    subst flow
    obtain ⟨co,eo⟩ := path_step_polynomial platform selector bit z succ csel cbit cz cs s b p ps x es eb ez et
      it it1 k (by simpa [ek] using hlt) current out1 cc (by simpa only [ek] using ec) hn hh0
    refine ⟨by rw [ee]; exact he,by rw [ek1]; omega,co,?_⟩
    simpa only [ek,ek1] using eo

#print axioms path_loop_polynomial
end I3
