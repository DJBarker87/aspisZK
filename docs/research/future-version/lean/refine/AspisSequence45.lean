import AspisTxClass45
import AspisVaultPhysicalProof7

/-! Round 45, part 5. The sequence theorem over `TxClass45`.

`sequence_solvency45`: for every list `ts` of observed transactions, each in `TxClass45` (a committed
one-instruction Pool transaction of one of the six kinds, with the kind class carrying no `keep` premise; a
failed transaction; a committed foreign transaction; a committed transaction with no Pool instruction that
may call the Token program), threaded by `Transactions13` from an initial vault image satisfying
`Initial11` of data length 165, `SolvencyConclusion4` holds for `key` between `before` and `after`.

Compared with `sequence_solvency44`: the only change is the class of the six kinds, which no longer assumes
that a Pool transaction keeps the vault's configuration; `class_facts45` derives it (`keep45`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix45
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13

theorem physical_seq45 (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (init : Initial11 token mint pda initial)
    (a : PhysicalAccountState) (ts : List ObservedTransaction13) (obs : Observations1)
    (classes : List.Forall₂ (TxClass45 pool token key initial) ts obs) :
    ∀ b : PhysicalAccountState, Transactions13 ts b a → Inv44 initial key b →
      List.Forall₂ (PhysicalTransaction pool token key) ts obs := by
  induction classes with
  | nil => intro b _ _; exact List.Forall₂.nil
  | @cons t rs ts' obs' c _ ih =>
    intro b thread inv
    obtain ⟨first, rest⟩ := thread
    have inv' : Inv44 initial key t.1.before := by rw [first]; exact inv
    have r := class_facts45 c init inv'
    exact List.Forall₂.cons r.1 (ih _ rest r.2)

theorem sequence_solvency45 (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState)
    (init : Initial11 token mint pda initial)
    (width : initial.copied_data.deref.val.length = 165) (start : before key = initial)
    (thread : Transactions13 ts before after)
    (classes : List.Forall₂ (TxClass45 pool token key initial) ts observations) :
    SolvencyConclusion4 pool token key observations before after := by
  have startInv : Inv44 initial key before := by
    refine ⟨by rw [start], ?_⟩
    rw [start]; exact initial_live13 token mint pda initial init
  exact AspisRefine.BorrowFix7Proof.layer2_proved7 pool token key initial ts observations before after
    width start thread (physical_seq45 pool token key mint pda initial init after ts observations classes
      before thread startInv)

#print axioms sequence_solvency45
end AspisRefine.BorrowFix45
end
