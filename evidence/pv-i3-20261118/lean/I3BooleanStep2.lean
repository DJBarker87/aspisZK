import I3BooleanPrefixModel
import I3ArrayIndexPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem boolean_step2_polynomial (platform : I1.PlatformWord64)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (cv : ∀ q ∈ openings.xor12_z.val, CanonQM31 q)
    (old p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < 16 → (p j).eval x=absQM31 openings.xor12_z[j]!)
    (before out : Array aspis_core.field.QM31 33#usize) (index : Usize) (hi : index.val < 10)
    (cb : ∀ q ∈ before.val, CanonQM31 q)
    (eb : ∀ j, j < 33 → (booleanPrefixPolynomial old p 20 index.val j).eval x=absQM31 before[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body
      openings before index=ok (.cont (out,Usize.wrapping_add index 1#usize))) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 33 →
      (booleanPrefixPolynomial old p 20 (index.val+1) j).eval x=absQM31 out[j]! := by
  have ei : (Usize.wrapping_add 20#usize index).val=20+index.val := by
    simpa only [show (20#usize).val=20 from rfl] using I2.wrap_add_small platform 20#usize index (by simp; omega)
  have hcond : index < 10#usize := hi
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body at success
  simp only [hcond,ite_true,lift,bind_ok] at success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,hq1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,hq2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨after,ha,success⟩ := I1.bind_returns _ _ _ success
  have he : after=out := congrArg Prod.fst (ControlFlow.cont.inj (Result.ok_injective success))
  obtain ⟨cq,eq⟩ := array_index_polynomial openings.xor12_z cv p x ep index (by change index.val < 16; omega) q hq
  obtain ⟨cq1,eq1⟩ := qm31_square_polynomial q q1 cq (p index.val) x eq hq1
  obtain ⟨cq2,eq2⟩ := qm31_sub_polynomial q1 q q2 cq1 cq (p index.val*p index.val) (p index.val) x (by simpa only [pow_two] using eq1) eq hq2
  obtain ⟨ca,ea⟩ := array_update_polynomial before after (Usize.wrapping_add 20#usize index) (by rw [ei]; change 20+index.val < 33; omega)
    q2 cb cq2 (booleanPrefixPolynomial old p 20 index.val) (booleanPolynomial p index.val) x eb eq2.symm ha
  rw [ei] at ea
  rw [←he]
  exact ⟨ca,fun j hj => by rw [booleanPrefixPolynomial_succ]; simpa only [Nat.zero_add] using ea j hj⟩

#print axioms boolean_step2_polynomial
end I3
