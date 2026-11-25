import I3SemanticScalarModel
import I3ArrayIndexPolynomial
import I3InternalMapCanonical
import I3LiftM31
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem semantic_scalar_calls_polynomial
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (ca : CanonM31 sp.asset_id) (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ openings.z.val, CanonQM31 q)
    (high low z : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ j, (high j).eval x=absQM31 selectors.high[j]!)
    (el : ∀ j, (low j).eval x=absQM31 selectors.low[j]!)
    (ez : ∀ j, j < 16 → (z j).eval x=absQM31 openings.z[j]!)
    (q q1 diff q2 input q3 output q4 transfer q5 q6 q7 q8 withdrawal : aspis_core.field.QM31)
    (scalars : Array aspis_core.field.QM31 2#usize)
    (hq : Array.index_usize openings.z 1#usize=ok q)
    (hq1 : aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 sp.asset_id=ok q1)
    (hdiff : aspis_core.field.QM31.sub q q1=ok diff)
    (hq2 : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
      (Usize.wrapping_add (Usize.wrapping_mul 2#usize 16#usize) 12#usize)=ok q2)
    (hinput : aspis_core.field.QM31.mul q2 diff=ok input)
    (hq3 : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
      (Usize.wrapping_add (Usize.wrapping_mul 31#usize 16#usize) 12#usize)=ok q3)
    (houtput : aspis_core.field.QM31.mul q3 diff=ok output)
    (hq4 : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
      (Usize.wrapping_add (Usize.wrapping_mul 28#usize 16#usize) 12#usize)=ok q4)
    (htransfer : aspis_core.field.QM31.mul q4 diff=ok transfer)
    (hq5 : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
      (Usize.wrapping_add (Usize.wrapping_mul 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK) 2#usize)=ok q5)
    (hq6 : Array.index_usize openings.z 10#usize=ok q6)
    (hq7 : aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31
      (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32)=ok q7)
    (hq8 : aspis_core.field.QM31.sub q6 q7=ok q8)
    (hwithdrawal : aspis_core.field.QM31.mul q5 q8=ok withdrawal)
    (hscalars : aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes sp.variant
      (core.option.Option.is_some sp.withdrawal_amount) input output transfer withdrawal=ok scalars) :
    (∀ q ∈ scalars.val, CanonQM31 q) ∧ ∀ j, j < 2 →
      (semanticScalarPolynomial sp high low z j).eval x=absQM31 scalars[j]! := by
  obtain ⟨cq,eq⟩ := array_index_polynomial openings.z cz z x ez 1#usize (by decide) q hq
  have eq1 := Result.ok_injective (hq1.symm.trans (semantic_lift_m31 sp.asset_id))
  have cq1 : CanonQM31 q1 := by rw [eq1]; exact nativeLiftM31_canonical sp.asset_id ca
  have eq1p : absQM31 q1=(C (baseToQ (absM31 sp.asset_id))).eval x := by rw [eq1,nativeLiftM31_decode,Polynomial.eval_C]
  obtain ⟨cd,ed⟩ := qm31_sub_polynomial q q1 diff cq cq1 (z 1) (C (baseToQ (absM31 sp.asset_id))) x eq eq1p hdiff
  obtain ⟨c2,e2⟩ := selector_row_polynomial selectors _ q2 ch cl high low x eh el hq2
  obtain ⟨ci,ei⟩ := qm31_mul_polynomial q2 diff input c2 cd (semanticAssetRowPolynomial high low 2#usize)
    (z 1-C (baseToQ (absM31 sp.asset_id))) x e2 ed hinput
  obtain ⟨c3,e3⟩ := selector_row_polynomial selectors _ q3 ch cl high low x eh el hq3
  obtain ⟨co,eo⟩ := qm31_mul_polynomial q3 diff output c3 cd (semanticAssetRowPolynomial high low 31#usize)
    (z 1-C (baseToQ (absM31 sp.asset_id))) x e3 ed houtput
  obtain ⟨c4,e4⟩ := selector_row_polynomial selectors _ q4 ch cl high low x eh el hq4
  obtain ⟨ct,et⟩ := qm31_mul_polynomial q4 diff transfer c4 cd (semanticAssetRowPolynomial high low 28#usize)
    (z 1-C (baseToQ (absM31 sp.asset_id))) x e4 ed htransfer
  obtain ⟨c5,e5⟩ := selector_row_polynomial selectors _ q5 ch cl high low x eh el hq5
  obtain ⟨c6,e6⟩ := array_index_polynomial openings.z cz z x ez 10#usize (by decide) q6 hq6
  have eq7 := Result.ok_injective (hq7.symm.trans (semantic_lift_m31 _))
  have c7 : CanonQM31 q7 := by rw [eq7]; exact nativeLiftM31_canonical _ cw
  have e7 : absQM31 q7=(C (baseToQ (absM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32)))).eval x := by
    rw [eq7,nativeLiftM31_decode,Polynomial.eval_C]
  obtain ⟨c8,e8⟩ := qm31_sub_polynomial q6 q7 q8 c6 c7 (z 10) (C (baseToQ (absM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32)))) x e6 e7 hq8
  obtain ⟨cwithdrawal,ewithdrawal⟩ := qm31_mul_polynomial q5 q8 withdrawal c5 c8 (semanticWithdrawalRowPolynomial high low)
    (z 10-C (baseToQ (absM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32)))) x e5 e8 hwithdrawal
  have h := scalar_lanes_polynomial sp.variant (core.option.Option.is_some sp.withdrawal_amount) input output transfer withdrawal ci co ct cwithdrawal
    _ _ _ _ x ei eo et ewithdrawal scalars hscalars
  exact ⟨array_all_from_read scalars CanonQM31 (fun j => (h j).1),fun j hj => (h ⟨j,hj⟩).2.symm⟩

#print axioms semantic_scalar_calls_polynomial
end I3
