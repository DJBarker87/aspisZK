import I3OccupancyStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem occupancy_loop_polynomial (platform : I1.PlatformWord64)
    (opened : SixteenQ) (one_minus both : aspis_core.field.QM31)
    (cz : ∀ q ∈ opened.val, CanonQM31 q) (cm : CanonQM31 one_minus) (cb : CanonQM31 both)
    (old p : Nat → Polynomial QM31Exact) (m b : Polynomial QM31Exact) (x : QM31Exact)
    (ez : ∀ j, j < 16 → (p j).eval x=absQM31 opened[j]!)
    (em : absQM31 one_minus=m.eval x) (eb : absQM31 both=b.eval x)
    (before out : Array aspis_core.field.QM31 12#usize) (ca : ∀ q ∈ before.val, CanonQM31 q)
    (ea : ∀ j, j < 12 → (old j).eval x=absQM31 before[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop
      {start:=0#usize,«end»:=8#usize} opened one_minus before both=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 12 →
      (occupancyPrefixPolynomial old p m b 8 j).eval x=absQM31 out[j]! := by
  apply I1.loop_return_invariant
    (fun state => aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop.body opened one_minus both state.1 state.2)
    (fun state => state.1.end.val=8 ∧ state.1.start.val ≤ 8 ∧ (∀ q ∈ state.2.val, CanonQM31 q) ∧
      ∀ j, j < 12 → (occupancyPrefixPolynomial old p m b state.1.start.val j).eval x=absQM31 state.2[j]!)
    (fun result => (∀ q ∈ result.val, CanonQM31 q) ∧ ∀ j, j < 12 →
      (occupancyPrefixPolynomial old p m b 8 j).eval x=absQM31 result[j]!)
    ?_ ({start:=0#usize,«end»:=8#usize},before) ⟨rfl,by change 0 ≤ 8; decide,ca,ea⟩ out success
  rintro ⟨it,current⟩ ⟨he,hi,cc,ec⟩ flow hh
  dsimp only at he hi cc ec
  have hh0 := hh
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop.body at hh
  obtain ⟨⟨o,it1⟩,hn,hh⟩ := I1.bind_returns _ _ _ hh
  cases o with
  | none =>
    have hd := small_next_none 8 (by decide) it it1 he hi hn
    cases Result.ok_injective hh
    exact ⟨cc,by simpa only [hd] using ec⟩
  | some lane =>
    obtain ⟨ek,ek1,ee,hlt⟩ := small_next_some 8 (by decide) it it1 lane he hi hn
    simp only [lift,bind_ok] at hh
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q1,hq1,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q2,hq2,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨after,ha,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    obtain ⟨co,eo⟩ := occupancy_step_polynomial platform opened one_minus both cz cm cb old p m b x ez em eb
      it it1 lane (by simpa [ek] using hlt) current after cc (by simpa only [ek] using ec) hn hh0
    exact ⟨by rw [ee]; exact he,by rw [ek1]; omega,co,by simpa only [ek,ek1] using eo⟩

#print axioms occupancy_loop_polynomial
end I3
