import CompileVariant12
import RecordsFlag12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

def VariantStorage12 (c : I1.Compilation) : Prop :=
  ∃ w p, NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1 ∧
    c.trace.variant = if p.transfer then pair_trace.PoolV1PairTraceVariantV1.PrivateTransfer else pair_trace.PoolV1PairTraceVariantV1.Withdrawal

theorem compile_flagged_storage12 input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (same : core.option.Option.is_some rec = core.option.Option.is_some pub.recipient_commitment) :
    VariantStorage12 c := by
  obtain ⟨records,hr,hs⟩ := compile_storage input out rec chg pub anchor snapshot c h
  have hv := compile_variant12 input out rec chg pub anchor snapshot c h
  have flag := copy_records_flag12 input out rec chg snapshot pub.asset records hr
  exact ⟨records.w,records.p,hs,by rw [flag,same]; exact hv⟩

theorem transfer_variant_storage12 p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    VariantStorage12 c := by
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  repeat' first
    | (have impossible : Never := by assumption
       cases impossible)
    | exact compile_flagged_storage12 _ _ _ _ _ _ _ _ h (by rfl)
    | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry,bind_tc_eq,lift,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,Result.ok.injEq,reduceCtorEq] at h)
    | (obtain ⟨v,_,h⟩ := I1.bind_returns _ _ _ h; try dsimp only at h)
    | split at h

theorem withdrawal_variant_storage12 p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    VariantStorage12 c := by
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  repeat' first
    | (have impossible : Never := by assumption
       cases impossible)
    | exact compile_flagged_storage12 _ _ _ _ _ _ _ _ h (by rfl)
    | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry,bind_tc_eq,lift,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,Result.ok.injEq,reduceCtorEq] at h)
    | (obtain ⟨v,_,h⟩ := I1.bind_returns _ _ _ h; try dsimp only at h)
    | split at h


#print axioms compile_flagged_storage12
#print axioms transfer_variant_storage12
#print axioms withdrawal_variant_storage12
end I2
