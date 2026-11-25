import I3UnalignedLanes
import I3PreweightedModel
import I3InclusiveRangeReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem preweighted_step_polynomial (platform : I1.PlatformWord64) {N : Usize}
    (values : Array aspis_core.field.QM31 N) (start group : Usize) (hg : group.val < 24) (hsize : start.val+N.val ≤ 96)
    (before out : Array aspis_core.field.QM31 24#usize)
    (cv : ∀ q ∈ values.val, CanonQM31 q) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (p old : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < N.val → (p j).eval x=absQM31 values[j]!)
    (eo : ∀ j, j < 24 → (old j).eval x=absQM31 before[j]!)
    (it it1 : core.ops.range.RangeInclusive Usize)
    (hn : core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepUsize it=ok (some group,it1))
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body start values it before=ok (.cont (it1,out))) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 24 →
      (updatePolynomial old group.val (old group.val+unalignedPackedPolynomial p start.val N.val group.val) j).eval x=absQM31 out[j]! := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body at success
  simp only [hn,lift,bind_ok] at success
  obtain ⟨lanes,hlanes,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨packed,hpacked,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨sum,hsum,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨after,hafter,success⟩ := I1.bind_returns _ _ _ success
  have hout : after=out := congrArg Prod.snd (ControlFlow.cont.inj (Result.ok_injective success))
  obtain ⟨cq,eq⟩ := array_index_polynomial before cb old x eo group (by simpa only [show (24#usize).val=24 from rfl] using hg) q hq
  obtain ⟨cp,epacked⟩ := unaligned_group_polynomial platform values start group lanes packed hg hsize cv p x ep hlanes hpacked
  obtain ⟨cs,es⟩ := qm31_add_polynomial q packed sum cq cp (old group.val)
    (unalignedPackedPolynomial p start.val N.val group.val) x eq epacked hsum
  obtain ⟨co,eafter⟩ := array_update_polynomial before after group
    (by simpa only [show (24#usize).val=24 from rfl] using hg) sum cb cs old _ x eo es.symm hafter
  rw [←hout]
  exact ⟨co,eafter⟩

theorem preweighted_body_cont {N : Usize} (values : Array aspis_core.field.QM31 N) (start group : Usize)
    (before : Array aspis_core.field.QM31 24#usize) (it it1 : core.ops.range.RangeInclusive Usize)
    (flow : ControlFlow ((core.ops.range.RangeInclusive Usize) × Array aspis_core.field.QM31 24#usize)
      (Array aspis_core.field.QM31 24#usize))
    (hn : core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next core.iter.range.StepUsize it=ok (some group,it1))
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body start values it before=ok flow) :
    ∃ out, flow=.cont (it1,out) := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted_loop.body at success
  simp only [hn,lift,bind_ok] at success
  obtain ⟨v0,h0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v1,h1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v2,h2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v3,h3,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨v4,h4,success⟩ := I1.bind_returns _ _ _ success
  exact ⟨v4,(Result.ok_injective success).symm⟩

#print axioms preweighted_step_polynomial
#print axioms preweighted_body_cont
end I3
