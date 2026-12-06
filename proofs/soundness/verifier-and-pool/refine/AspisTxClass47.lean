import AspisKeepTree47
import AspisVaultPhysicalProof7

/-! Round 47, part 3. `TxClass47` and `sequence_solvency47`: `TxClass45` and `sequence_solvency45` with the kind class's Token
clause restricted to the first data byte 12 (`tag12Packs47`, derived from `poolAmount12` and `execLink46` in
AspisKeepTree47.lean). The classes `failed`, `foreign`, `token` are those of `TxClass45`, field for field; the kind class
differs in `spl` only. The derivation of `keep` is `keep47`; the part of `class_facts45` for the other classes is
`class_facts44`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix47
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix43 AspisRefine.BorrowFix45
attribute [local instance] Classical.propDecidable

inductive TxClass47 (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop where
  | kind (x : Tx41 pool token t rss) (vault : x.vault = key)
      (writes : Writes6) (exec : Exec6) (trace : Raw6 writes exec (kindRoot45 x))
      (rules : PoolRules45 token pool (kindRoot45 x))
      (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token) :
      TxClass47 pool token key initial t rss
  | failed (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = false) (receipts : rss = [])
      (row : FailedTransactionRow43 system t.1)
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token) : TxClass47 pool token key initial t rss
  | foreign (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = true)
      (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
      (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token)
      (aborts : ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
      (roots : ∀ r ∈ t.2, ∃ ix infos sg b a s body, r.1 = .call ix infos sg b a s body)
      (foreignOnly : ∀ r ∈ t.2, ForeignOnly43 pool token r.1)
      (writes : Writes6) (exec : Exec6) (trace : ∀ r ∈ t.2, Raw6 writes exec r.1)
      (rules : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ForeignRules44 token ix.program_id body) :
      TxClass47 pool token key initial t rss
  | token (system pda : solana_pubkey.Pubkey)
      (canonical : Canonical11 pool pda) (initialization : ∃ mint, Initial11 token mint pda initial)
      (committed : t.1.committed = true)
      (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
      (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token)
      (aborts : ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
      (roots : ∀ r ∈ t.2, ∃ ix infos sg b a s body, r.1 = .call ix infos sg b a s body)
      (noPool : ∀ r ∈ t.2, NoPool44 pool r.1)
      (writes : Writes6) (exec : Exec6) (trace : ∀ r ∈ t.2, Raw6 writes exec r.1)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
      (domain : ∀ r ∈ t.2, AmountDomain6 token key r.1)
      (rules : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        RawRules16 pool token pda initial ix.program_id [] r.1) :
      TxClass47 pool token key initial t rss

theorem class_facts47 {pool token key mint pda : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (c : TxClass47 pool token key initial t rss) (init : Initial11 token mint pda initial)
    (inv : Inv44 initial key t.1.before) :
    PhysicalTransaction pool token key t rss ∧ Inv44 initial key t.1.after := by
  have initialOwner : initial.copied_owner = token := init.1
  cases c with
  | kind x vault writes exec trace rules spl =>
    subst vault
    exact ⟨(layer2_all_kinds41 x).1,
      keep47 x rfl mint pda init writes exec trace spl rules inv⟩
  | failed system committed receipts row preprocess systemDifferent =>
    exact class_facts44 (TxClass44.failed system committed receipts row preprocess systemDifferent)
      initialOwner inv
  | foreign system committed rootEnumeration threading receiptAssembly preprocess systemDifferent
      aborts roots foreignOnly writes exec trace rules =>
    exact class_facts44 (TxClass44.foreign system committed rootEnumeration threading receiptAssembly
      preprocess systemDifferent aborts roots foreignOnly writes exec trace rules) initialOwner inv
  | token system pda' canonical initialization committed rootEnumeration threading receiptAssembly
      preprocess systemDifferent aborts roots noPool writes exec trace spl domain rules =>
    exact class_facts44 (TxClass44.token system pda' canonical initialization committed rootEnumeration
      threading receiptAssembly preprocess systemDifferent aborts roots noPool writes exec trace spl domain
      rules) initialOwner inv

#print axioms class_facts47

theorem physical_seq47 (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (init : Initial11 token mint pda initial)
    (a : PhysicalAccountState) (ts : List ObservedTransaction13) (obs : Observations1)
    (classes : List.Forall₂ (TxClass47 pool token key initial) ts obs) :
    ∀ b : PhysicalAccountState, Transactions13 ts b a → Inv44 initial key b →
      List.Forall₂ (PhysicalTransaction pool token key) ts obs := by
  induction classes with
  | nil => intro b _ _; exact List.Forall₂.nil
  | @cons t rs ts' obs' c _ ih =>
    intro b thread inv
    obtain ⟨first, rest⟩ := thread
    have inv' : Inv44 initial key t.1.before := by rw [first]; exact inv
    have r := class_facts47 c init inv'
    exact List.Forall₂.cons r.1 (ih _ rest r.2)

theorem sequence_solvency47 (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState)
    (init : Initial11 token mint pda initial)
    (width : initial.copied_data.deref.val.length = 165) (start : before key = initial)
    (thread : Transactions13 ts before after)
    (classes : List.Forall₂ (TxClass47 pool token key initial) ts observations) :
    SolvencyConclusion4 pool token key observations before after := by
  have startInv : Inv44 initial key before := by
    refine ⟨by rw [start], ?_⟩
    rw [start]; exact initial_live13 token mint pda initial init
  exact AspisRefine.BorrowFix7Proof.layer2_proved7 pool token key initial ts observations before after
    width start thread (physical_seq47 pool token key mint pda initial init after ts observations classes
      before thread startInv)

#print axioms sequence_solvency47
end AspisRefine.BorrowFix47
end
