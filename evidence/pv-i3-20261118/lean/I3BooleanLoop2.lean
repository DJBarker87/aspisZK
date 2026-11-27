import I3BooleanStep2
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem boolean_loop2_polynomial (platform : I1.PlatformWord64)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (cv : ∀ q ∈ openings.xor12_z.val, CanonQM31 q)
    (old p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < 16 → (p j).eval x=absQM31 openings.xor12_z[j]!)
    (before out : Array aspis_core.field.QM31 33#usize)
    (openingsOut : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (cb : ∀ q ∈ before.val, CanonQM31 q)
    (eb : ∀ j, j < 33 → (old j).eval x=absQM31 before[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2
      openings before 0#usize=ok (openingsOut,out)) :
    openingsOut=openings ∧ (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 33 →
      (booleanPrefixPolynomial old p 20 10 j).eval x=absQM31 out[j]! := by
  apply I1.loop_return_invariant
    (fun state => aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body openings state.1 state.2)
    (fun state => state.2.val ≤ 10 ∧ (∀ q ∈ state.1.val, CanonQM31 q) ∧
      ∀ j, j < 33 → (booleanPrefixPolynomial old p 20 state.2.val j).eval x=absQM31 state.1[j]!)
    (fun result => result.1=openings ∧ (∀ q ∈ result.2.val, CanonQM31 q) ∧ ∀ j, j < 33 →
      (booleanPrefixPolynomial old p 20 10 j).eval x=absQM31 result.2[j]!)
    ?_ (before,0#usize) ⟨by change 0 ≤ 10; decide,cb,eb⟩ (openingsOut,out) success
  rintro ⟨current,index⟩ ⟨hi,cc,ec⟩ flow hh
  dsimp only at hi cc ec
  have hh0 := hh
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body at hh
  by_cases hcond : index < 10#usize
  · have hlt : index.val < 10 := hcond
    simp only [hcond,ite_true,lift,bind_ok] at hh
    obtain ⟨q,hq,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q1,hq1,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q2,hq2,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨after,ha,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    obtain ⟨ca,ea⟩ := boolean_step2_polynomial platform openings cv old p x ep current after index hlt cc ec hh0
    have en := I2.wrap_add_small platform index 1#usize (by simp; omega)
    simp only [show (1#usize).val=1 from rfl] at en
    exact ⟨by rw [en]; omega,ca,by simpa only [en] using ea⟩
  · simp only [hcond,ite_false] at hh
    cases Result.ok_injective hh
    have he : index.val=10 := by have hn : ¬index.val < 10 := hcond; omega
    exact ⟨rfl,cc,by simpa only [he] using ec⟩

#print axioms boolean_loop2_polynomial
end I3
