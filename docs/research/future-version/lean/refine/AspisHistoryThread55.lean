import AspisHistoryThread54
import AspisWorldAgreement55

/-! Round 55, part 1d. Deposit, failed transaction, third-party lamport transaction, withdrawal: the generic threading into `sequence_solvency51`.

`thread_history55` is `thread_history54` with one more transaction, between the failed transaction and the withdrawal, in the class `foreign` (`lamp_class55`): a call to a program
`foreign` (neither the Pool nor the Token program) that changes lamports and nothing else. The deposit's post world and the withdrawal's entry world agree in owner and data at
every key (`SameOD55`), not in lamports; the failed transaction's rolled-back state `Preimage42 rootD.post fp bal none` and the withdrawal's before-state
`Preimage42 rootW.pre fp bal2 none` therefore differ at most in lamports (`LampOnly55`), and the third-party transaction goes from the first to the second. If nobody credited
or debited anything, the transaction is a no-op and `thread_history54`'s history is the special case (the lamports then agree). The failed transaction, as in round 54, has an
empty instruction list and a payer that is System-owned in the deposit's post world and holds at least `bal`; the payer is any key, inside or outside the two account sets. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix55
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultCons.Sequence17
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix43 AspisRefine.BorrowFix45 AspisRefine.BorrowFix48 AspisRefine.BorrowFix2
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix51 AspisRefine.BorrowFix54
attribute [local instance] Classical.propDecidable

theorem lamp_only_preimage55 (s t : PhysicalAccountState) (fp fp2 : solana_pubkey.Pubkey) (b b2 : U64)
    (h : ∀ k, SameOD55 (t k) (s k)) :
    LampOnly55 (Preimage42 s fp b none) (Preimage42 t fp2 b2 none) := fun k => h k

theorem thread_history55 (pool token system pda mint key foreign : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (rootD rootW : Execution21) (fp : solana_pubkey.Pubkey) (prior bal bal2 : U64)
    (systemId : solana_sdk_ids.system_program.id = .ok system) (systemDifferent : system ≠ token)
    (notPool : foreign ≠ pool) (notToken : foreign ≠ token)
    (agree : ∀ k, SameOD55 (rootW.pre k) (rootD.post k))
    (init : Initial11 token mint pda initial)
    (atKey : Preimage42 rootD.pre fp prior none key = initial)
    (payer : (rootD.post fp).copied_owner = system) (le : bal.val ≤ (rootD.post fp).copied_lamports.val)
    (cD : TxClass51 pool token key initial (TxOf42 rootD (Preimage42 rootD.pre fp prior none)) (Rss42 token rootD))
    (cW : TxClass51 pool token key initial (TxOf42 rootW (Preimage42 rootW.pre fp bal2 none)) (Rss42 token rootW)) :
    Transactions13 [TxOf42 rootD (Preimage42 rootD.pre fp prior none), failedTx54 rootD.post fp bal,
        LampTx55 foreign (Preimage42 rootD.post fp bal none) (Preimage42 rootW.pre fp bal2 none),
        TxOf42 rootW (Preimage42 rootW.pre fp bal2 none)]
      (Preimage42 rootD.pre fp prior none) rootW.post ∧
    SolvencyConclusion4 pool token key
      [Rss42 token rootD, [],
        [scopedReceipts16 token [] (call6 foreign (Preimage42 rootD.post fp bal none) (Preimage42 rootW.pre fp bal2 none)
          (.atom (Preimage42 rootD.post fp bal none) (Preimage42 rootW.pre fp bal2 none)))],
        Rss42 token rootW]
      (Preimage42 rootD.pre fp prior none) rootW.post := by
  have cF : TxClass51 pool token key initial (failedTx54 rootD.post fp bal) [] :=
    TxClass51.failed system rfl rfl
      (fee_rollback_row43 system [] rootD.post rootD.post rootD.post fp bal none payer le (by intro nk d h; simp at h))
      ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩ systemDifferent
  have cT := lamp_class55 pool token system foreign key initial (Preimage42 rootD.post fp bal none)
    (Preimage42 rootW.pre fp bal2 none) systemId systemDifferent notPool notToken
    (lamp_only_preimage55 rootD.post rootW.pre fp fp bal bal2 agree)
  have thread : Transactions13 [TxOf42 rootD (Preimage42 rootD.pre fp prior none), failedTx54 rootD.post fp bal,
        LampTx55 foreign (Preimage42 rootD.post fp bal none) (Preimage42 rootW.pre fp bal2 none),
        TxOf42 rootW (Preimage42 rootW.pre fp bal2 none)]
      (Preimage42 rootD.pre fp prior none) rootW.post := by
    simp only [Transactions13,TxOf42,failedTx54,LampTx55,Transaction21.after,ite_true,Bool.false_eq_true,ite_false,
      and_true,preimage_rollback54]
  refine ⟨thread,?_⟩
  exact sequence_solvency51 pool token key mint pda initial _ _ _ _ init atKey thread
    (List.Forall₂.cons cD (List.Forall₂.cons cF (List.Forall₂.cons cT (List.Forall₂.cons cW List.Forall₂.nil))))

#print axioms lamp_only_preimage55
#print axioms thread_history55
end AspisRefine.BorrowFix55
end
