import AspisVaultTransactionAccounting16

/-! Round 17. Finite-sequence arithmetic on the accepted CONFIG domain.
The positional root/transaction balances are retained alongside the sum.
RuntimePoolNestedOutcome15 is an instance of the adopted compiler/translation
class: see the classification in VAULT-CONS-20261117.md (AllocatorABICompilerSourceToELF,
pin-record F1/F2). EntryOwner and RuntimeOwnerChange8 remain named pending.
Failed transactions use only the separate named pending RuntimeAtomic6 theorem.
Broader composition/composed security conservation, deployment, Frozen coverage,
round-6 custody exclusion, NULLIFIER and double-spend are out of scope. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons.Sequence17
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultConfig.Split11 AspisRefine.Pool.VaultConfig.Handlers12
open AspisRefine.Pool.VaultConfig.Sequence13 Hybrid16

/-- Outer sum is over transaction positions; each flow's inner sum is over
that transaction's ordered root receipt lists. The unchanged
transactionBalances4 below retains the corresponding physical endpoints. -/
def sequenceSum17 (flow : List Receipt1 → Nat) (observations : Observations1) : Nat :=
  (observations.map (fun rss => flow rss.flatten)).sum

/-- Pure telescoping of the round-16 conclusion, not a new runtime contract.
The input balances here are DISCHARGED by per_committed_transaction16 in the
principal theorem, never added as an execution hypothesis there. -/
theorem telescope17 (pool token key : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13) (observations : Observations1)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
    (balances : transactionBalances4 pool token key ts observations) :
    ledgerValue3 (after key) + sequenceSum17 (debits16 pool token key) observations =
      ledgerValue3 (before key) + sequenceSum17 (deposits16 pool token key) observations +
        sequenceSum17 (credits16 pool token key) observations := by
  induction ts generalizing observations before after with
  | nil =>
    cases observations with
    | nil =>
      change before = after at thread
      subst after
      simp [sequenceSum17]
    | cons rss rest => exact False.elim balances
  | cons t ts ih =>
    cases observations with
    | nil => exact False.elim balances
    | cons rss rest =>
      obtain ⟨first,tail⟩ := thread
      obtain ⟨_,_,one,later⟩ := balances
      have equation := balance_equation16 pool token key _ _ rss.flatten one
      have remaining := ih rest t.1.after after tail later
      have start := congrArg (fun st => ledgerValue3 (st key)) first
      simp only [sequenceSum17,List.map_cons,List.sum_cons] at *
      omega

/-- Principal conditional source/runtime sequence theorem, for EVERY finite
committed CONFIG sequence from round 1's physical base, including the empty
sequence. Every operational hypothesis is identical to round 16. The result
retains root and transaction attribution and genuine Some endpoint amounts. -/
theorem committed_sequence_conservation17
    (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
    (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
    (postInitialization : before key = initial) :
    (∀ t ∈ ts, TransactionResult13 token mint key initial t) ∧
    transactionBalances4 pool token key ts observations ∧
    ∃ aBase aEnd : Nat,
      vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
      aEnd + sequenceSum17 (debits16 pool token key) observations =
        aBase + sequenceSum17 (deposits16 pool token key) observations +
          sequenceSum17 (credits16 pool token key) observations := by
  have result := per_committed_transaction16 pool system token mint pda key initial initialization canonical distinct
    ts observations source evidence before after thread postInitialization
  have config := committed_sequence13 pool system token mint pda key initial initialization canonical distinct
    ts source before after thread postInitialization
  refine ⟨result.1,result.2,ledgerValue3 (before key),ledgerValue3 (after key),?_,?_,
    telescope17 pool token key ts observations before after thread result.2⟩
  · exact custody_amount16 token mint pda initial _ initialization (by rw [postInitialization])
      (by rw [postInitialization]; exact initial_live13 token mint pda initial initialization)
  · exact custody_amount16 token mint pda initial _ initialization config.1 config.2.1

/-- Nat-safe solvency: recorded withdrawals plus final physical amount cover
base plus recorded deposits. U consists of explicit nonnegative external
credits, not a residual. Same hypotheses as conservation; no solvency premise. -/
theorem committed_sequence_solvency17
    (pool system token mint pda key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialization : Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (distinct : token ≠ system) (ts : List ObservedTransaction13) (observations : Observations1)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda key initial t)
    (evidence : List.Forall₂ (TransactionEvidence16 pool system token mint pda key initial) ts observations)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after)
    (postInitialization : before key = initial) :
    ∃ aBase aEnd : Nat,
      vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧
      aBase + sequenceSum17 (deposits16 pool token key) observations ≤
        aEnd + sequenceSum17 (debits16 pool token key) observations := by
  obtain ⟨_,_,a,b,base,finish,equation⟩ := committed_sequence_conservation17
    pool system token mint pda key initial initialization canonical distinct ts observations source evidence
    before after thread postInitialization
  exact ⟨a,b,base,finish,by omega⟩

/-- Separate failed-transaction case. ONLY named pending RuntimeAtomic6
supplies rollback, including outer aborts without a returned source log.
The empty EFFECTIVE flow is used, never an attempted instruction log. -/
theorem failed_transaction_amount17 (pool token key : solana_pubkey.Pubkey) (t : Transaction21)
    (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = false) :
    vaultAmount1 (t.after key) = vaultAmount1 (t.before key) ∧
    (∀ a : Nat, vaultAmount1 (t.before key) = some a → Balance4 pool token key t.before t.after []) := by
  have endpoint := runtimeAtomic6 failed
  refine ⟨by rw [endpoint],?_⟩
  intro a observed
  exact ⟨a,a,observed,by rw [endpoint]; exact observed,by simp [totals4]⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @committed_sequence_conservation17
#check @committed_sequence_solvency17
#check @failed_transaction_amount17
#print axioms telescope17
#print axioms committed_sequence_conservation17
#print axioms committed_sequence_solvency17
#print axioms failed_transaction_amount17
end AspisRefine.Pool.VaultCons.Sequence17
end
