import I3OccupancyModel
import I3ArrayIndexPolynomial
import I3DotIterator
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem occupancy_step_polynomial (platform : I1.PlatformWord64)
    (opened : SixteenQ) (one_minus both : aspis_core.field.QM31)
    (cz : ∀ q ∈ opened.val, CanonQM31 q) (cm : CanonQM31 one_minus) (cb : CanonQM31 both)
    (old p : Nat → Polynomial QM31Exact) (m b : Polynomial QM31Exact) (x : QM31Exact)
    (ez : ∀ j, j < 16 → (p j).eval x=absQM31 opened[j]!)
    (em : absQM31 one_minus=m.eval x) (eb : absQM31 both=b.eval x)
    (it it1 : core.ops.range.Range Usize) (lane : Usize) (hl : lane.val < 8)
    (before out : Array aspis_core.field.QM31 12#usize) (ca : ∀ q ∈ before.val, CanonQM31 q)
    (ea : ∀ j, j < 12 → (occupancyPrefixPolynomial old p m b lane.val j).eval x=absQM31 before[j]!)
    (hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize it=ok (some lane,it1))
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop.body
      opened one_minus both it before=ok (.cont (it1,out))) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 12 →
      (occupancyPrefixPolynomial old p m b (lane.val+1) j).eval x=absQM31 out[j]! := by
  have e2 : (Usize.wrapping_add 2#usize lane).val=2+lane.val := by
    simpa only [show (2#usize).val=2 from rfl] using I2.wrap_add_small platform 2#usize lane (by simp; omega)
  have e3 : (Usize.wrapping_add 3#usize lane).val=3+lane.val := by
    simpa only [show (3#usize).val=3 from rfl] using I2.wrap_add_small platform 3#usize lane (by simp; omega)
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop.body at success
  simp only [hn,lift,bind_ok] at success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q1,hq1,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨q2,hq2,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨after,ha,success⟩ := I1.bind_returns _ _ _ success
  have he : after=out := congrArg Prod.snd (ControlFlow.cont.inj (Result.ok_injective success))
  obtain ⟨cq,eq⟩ := array_index_polynomial opened cz p x ez _ (by rw [e2]; change 2+lane.val < 16; omega) q hq
  rw [e2] at eq
  obtain ⟨cq1,eq1⟩ := qm31_mul_polynomial one_minus q q1 cm cq m (p (2+lane.val)) x em eq hq1
  obtain ⟨cq2,eq2⟩ := qm31_mul_polynomial both q1 q2 cb cq1 b (m*p (2+lane.val)) x eb eq1 hq2
  obtain ⟨co,eo⟩ := array_update_polynomial before after _ (by rw [e3]; change 3+lane.val < 12; omega) q2 ca cq2
    (occupancyPrefixPolynomial old p m b lane.val) (b*(m*p (2+lane.val))) x ea eq2.symm ha
  rw [e3] at eo
  rw [←he]
  exact ⟨co,fun j hj => by rw [occupancyPrefixPolynomial_succ]; exact eo j hj⟩

#print axioms occupancy_step_polynomial
end I3
