import WitnessScan
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.payment_relation
open aspis_statement.pool_v1.pair_tree_profile
abbrev Compilation := PoolV1PairForestMergedC1CompilationV1
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem transfer_return_bounds (platform : PlatformWord64)
    (p : PoolV1PrivateTransferPublicV1) (w : PoolV1PairForestPrivateTransferWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1)
    (c : Compilation)
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ScanBounds w.input (some w.recipient) w.change s p.asset_id := by
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  obtain ⟨r, hr, h⟩ := bind_returns _ _ _ h
  cases r with
  | Ok u => cases u; exact witness_return_bounds platform _ _ _ _ _ hr
  | Err e =>
    simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h

theorem withdrawal_return_bounds (platform : PlatformWord64)
    (p : PoolV1WithdrawalPublicV1) (w : PoolV1PairForestWithdrawalWitnessV1)
    (ctx : PoolV1PaymentRelationContextV1) (s : PoolV1PairLiveSnapshotV1)
    (c : Compilation)
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ScanBounds w.input none w.change s p.asset_id := by
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  obtain ⟨r, hr, h⟩ := bind_returns _ _ _ h
  cases r with
  | Ok u => cases u; exact witness_return_bounds platform _ _ _ _ _ hr
  | Err e =>
    simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at h

/-- Exactly the predecessor's output-shape predicate, keyed to this emission. -/
def BankShape (bank : Array (alloc.vec.Vec M31) 16#usize) : Prop :=
  ∀ v ∈ bank.val, v.val.length = 1024 ∧ ∀ x ∈ v.val, CanonM x

def CanonicalCompilation (c : Compilation) : Prop :=
  BankShape c.trace.stable.c1 ∧ BankShape c.trace.late ∧ BankShape c.semantic_c1.c1

/-- Remaining public-entry target; a proposition, with no proof or assumption. -/
def I1Target : Prop :=
  ∀ (_platform : PlatformWord64),
  (∀ p w ctx s c,
    compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c) →
    CanonicalCompilation c) ∧
  (∀ p w ctx s c,
    compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c) →
    CanonicalCompilation c)
#print axioms transfer_return_bounds
#print axioms withdrawal_return_bounds
#print axioms I1Target
end I1

