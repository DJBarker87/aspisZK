import AspisHistory51
import AspisTxPreimage42

/-! Round 54, part 3a. Deposit, failed transaction, withdrawal: the generic threading through `Transactions13` into `sequence_solvency51`.

`thread_history54` takes two roots `rootD` (the deposit) and `rootW` (the withdrawal) whose endpoints agree, `rootD.post = rootW.pre`, and the two `TxClass51` facts that the round 53
class theorems give for them at a common fee payer `fp`. The three transactions are
  `TxOf42 rootD (Preimage42 rootD.pre fp prior none)`, then a failed transaction `failedTx54 rootD.post fp bal none` (no instruction; the payer pays `bal`, nothing else changes: `FeeRollback43`),
  then `TxOf42 rootW (Preimage42 rootW.pre fp bal none)`.
Because `Preimage42 s fp bal none = FeeRollback43 s fp bal none` for the same `s`, `fp`, `bal`, the agreement of the roots is exactly what makes the withdrawal's entry state the failed
transaction's rolled-back state. The conclusion is `Transactions13` for the three and `SolvencyConclusion4` from `sequence_solvency51`. The failed transaction's cause is not modelled
(class `failed` does not look inside, as in `history_freeze_thaw51`). No emitted code is mentioned. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix54
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultCons.Sequence17
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix45 AspisRefine.BorrowFix48 AspisRefine.BorrowFix2
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix51
attribute [local instance] Classical.propDecidable

def failedTx54 (s : PhysicalAccountState) (fp : solana_pubkey.Pubkey) (bal : U64) : ObservedTransaction13 :=
  (⟨[], s, s, s, FeeRollback43 s fp bal none, false⟩, [])

theorem preimage_rollback54 (s : PhysicalAccountState) (fp : solana_pubkey.Pubkey) (bal : U64) :
    Preimage42 s fp bal none = FeeRollback43 s fp bal none := rfl

theorem thread_history54 (pool token system pda mint key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (rootD rootW : Execution21) (fp : solana_pubkey.Pubkey) (prior bal : U64)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (agree : rootD.post = rootW.pre)
    (init : Initial11 token mint pda initial)
    (atKey : Preimage42 rootD.pre fp prior none key = initial)
    (payer : (rootD.post fp).copied_owner = system) (le : bal.val ≤ (rootD.post fp).copied_lamports.val)
    (cD : TxClass51 pool token key initial (TxOf42 rootD (Preimage42 rootD.pre fp prior none)) (Rss42 token rootD))
    (cW : TxClass51 pool token key initial (TxOf42 rootW (Preimage42 rootW.pre fp bal none)) (Rss42 token rootW)) :
    Transactions13 [TxOf42 rootD (Preimage42 rootD.pre fp prior none), failedTx54 rootD.post fp bal,
        TxOf42 rootW (Preimage42 rootW.pre fp bal none)]
      (Preimage42 rootD.pre fp prior none) rootW.post ∧
    SolvencyConclusion4 pool token key [Rss42 token rootD, [], Rss42 token rootW]
      (Preimage42 rootD.pre fp prior none) rootW.post := by
  have cF : TxClass51 pool token key initial (failedTx54 rootD.post fp bal) [] :=
    TxClass51.failed system rfl rfl
      (fee_rollback_row43 system [] rootD.post rootD.post rootD.post fp bal none payer le (by intro nk d h; simp at h))
      ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩ systemDifferent
  have thread : Transactions13 [TxOf42 rootD (Preimage42 rootD.pre fp prior none), failedTx54 rootD.post fp bal,
        TxOf42 rootW (Preimage42 rootW.pre fp bal none)]
      (Preimage42 rootD.pre fp prior none) rootW.post := by
    simp only [Transactions13,TxOf42,failedTx54,Transaction21.after,ite_true,Bool.false_eq_true,ite_false,
      and_true,preimage_rollback54,agree]
  refine ⟨thread,?_⟩
  exact sequence_solvency51 pool token key mint pda initial _ _ _ _ init atKey thread
    (List.Forall₂.cons cD (List.Forall₂.cons cF (List.Forall₂.cons cW List.Forall₂.nil)))

#print axioms preimage_rollback54
#print axioms thread_history54
end AspisRefine.BorrowFix54
end
