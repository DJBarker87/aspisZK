import CompileSnapshot12
import VariantStorage12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
theorem records_index12 input out rec chg snapshot asset wp
    (h : records input out rec chg snapshot asset = ok wp) :
    wp.2.next_pair_index = snapshot.next_pair_index := by
  unfold records at h
  repeat' first
    | (solve | cases Result.ok_injective h; rfl)
    | (simp only [lift,bind_ok,Aeneas.Std.uncurry] at h)
    | (obtain ⟨v,hv,h⟩ := I1.bind_returns _ _ _ h)
    | split at h

theorem copy_records_index12 input out rec chg snapshot asset records
    (h : CopyRecords.new input out rec chg snapshot asset = ok records) :
    records.p.next_pair_index = snapshot.next_pair_index := by
  unfold CopyRecords.new at h
  obtain ⟨⟨w,p⟩,hp,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  exact records_index12 _ _ _ _ _ _ _ hp


def IndexStorage12 (c : I1.Compilation) : Prop :=
  ∃ w p, NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1 ∧
    p.next_pair_index=c.public_statement.live_snapshot.next_pair_index

theorem compile_index_storage12 input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c)) :
    IndexStorage12 c := by
  obtain ⟨records,hr,hs⟩ := compile_storage input out rec chg pub anchor snapshot c h
  have index := copy_records_index12 input out rec chg snapshot pub.asset records hr
  have snapshotEq := compile_snapshot12 input out rec chg pub anchor snapshot c h
  exact ⟨records.w,records.p,hs,by rw [index,snapshotEq]⟩

theorem transfer_index_storage12 p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    IndexStorage12 c := by
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  repeat' first
    | (have impossible : Never := by assumption
       cases impossible)
    | exact compile_index_storage12 _ _ _ _ _ _ _ _ h
    | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry,bind_tc_eq,lift,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,Result.ok.injEq,reduceCtorEq] at h)
    | (obtain ⟨v,_,h⟩ := I1.bind_returns _ _ _ h; try dsimp only at h)
    | split at h

theorem withdrawal_index_storage12 p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    IndexStorage12 c := by
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  repeat' first
    | (have impossible : Never := by assumption
       cases impossible)
    | exact compile_index_storage12 _ _ _ _ _ _ _ _ h
    | (simp (config := { maxSteps := 1000000 }) only [Aeneas.Std.uncurry,bind_tc_eq,lift,
        core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,Result.ok.injEq,reduceCtorEq] at h)
    | (obtain ⟨v,_,h⟩ := I1.bind_returns _ _ _ h; try dsimp only at h)
    | split at h



#print axioms records_index12
#print axioms copy_records_index12
#print axioms compile_index_storage12
#print axioms transfer_index_storage12
#print axioms withdrawal_index_storage12
end I2
