import AspisKeep45

/-! Round 45, part 4. `TxClass45`: the four classes of one observed transaction, as `TxClass44`, except that
the class of the six Pool kinds has NO `keep : Inv44 before → Inv44 after` field. It carries, instead of
that conclusion, the physical-tree facts from which `keep45` derives it:

  kind : `x : Tx41 pool token t rss` (one of the six kinds, vault = key), the adopted trace relation
         `Raw6 writes exec` at the kind's root, the owner-change projection `PoolRules45` at the root's
         atoms (the adopted RuntimeOwnerChange8 at each atom, as in the classes `foreign` and `token`), and
         `transferPacks45 exec token` (candidate projection of the adopted round 12 row poolAmount12 for the
         Token call of the Pool).

The classes `failed`, `foreign` and `token` are those of `TxClass44`, field for field.

`class_facts45`: each class, from `Initial11 token mint pda initial` and `Inv44` of the transaction's
`before` state, gives `PhysicalTransaction` and `Inv44` of its `after` state. The three old classes are
handled by `class_facts44` through the corresponding constructors of `TxClass44`; the kind class by
`layer2_all_kinds41` and `keep45`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix45
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix43
attribute [local instance] Classical.propDecidable

inductive TxClass45 (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop where
  | kind (x : Tx41 pool token t rss) (vault : x.vault = key)
      (writes : Writes6) (exec : Exec6) (trace : Raw6 writes exec (kindRoot45 x))
      (rules : PoolRules45 token pool (kindRoot45 x))
      (spl : AspisContracts.SPL_LEGACY_EXEC21.transferPacks45 exec token) :
      TxClass45 pool token key initial t rss
  | failed (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = false) (receipts : rss = [])
      (row : FailedTransactionRow43 system t.1)
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token) : TxClass45 pool token key initial t rss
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
      TxClass45 pool token key initial t rss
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
      TxClass45 pool token key initial t rss

theorem class_facts45 {pool token key mint pda : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (c : TxClass45 pool token key initial t rss) (init : Initial11 token mint pda initial)
    (inv : Inv44 initial key t.1.before) :
    PhysicalTransaction pool token key t rss ∧ Inv44 initial key t.1.after := by
  have initialOwner : initial.copied_owner = token := init.1
  cases c with
  | kind x vault writes exec trace rules spl =>
    subst vault
    exact ⟨(layer2_all_kinds41 x).1,
      keep45 x rfl mint pda init writes exec trace spl rules inv⟩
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

#print axioms class_facts45
end AspisRefine.BorrowFix45
end
