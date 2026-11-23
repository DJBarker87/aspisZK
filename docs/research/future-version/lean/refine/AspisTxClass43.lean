import AspisFailedRow43

/-! Round 43, part 2. Classification of one observed transaction and the proof that each class is a
`PhysicalTransaction` for the sequence's vault `key`.

`TxClass43 pool token key t rss` has three constructors.

(a) `kind`: a committed one-instruction Pool transaction of one of the six kinds `Tx41`, whose vault is
    `key`. Nothing new is assumed; `layer2_all_kinds41` supplies `PhysicalTransaction`.

(b) `failed`: `t.1.committed = false`, no receipts, the corrected failed-transaction row
    `FailedTransactionRow43` (owner item 10), and three further facts that the row does not state:
    the validator preprocessing relation `preprocess13` (the same contract hypothesis as `TxFacts41`;
    it supplies `(entry key).copied_data = (before key).copied_data`, the first conjunct of
    `PhysicalTransaction4`), `system ≠ token`, and that the vault is Token-owned in `t.1.before`
    (so that it is neither the fee payer nor the nonce account).

(c) `foreign`: a committed transaction every root of which is a call tree containing no call to the
    Pool and no call to the Token program, in which every atom obeys the adopted owner-only data frame
    `RUNTIME_CUSTODY21.rawForeignWrite16` (taken at each atom of the observed tree, with `current` the
    program of the enclosing call) and the vault is Token-owned at every atom's before state; plus the
    error-abort row (adopted, owner item 9) `AllCallsSucceeded`, the tree wiring `Endpoints4`, and
    the transaction-level facts shared with `TxFacts41`.
    The unpassed-account row (`RuntimeCpi.unpassedAccountsAt18`, R:131) is NOT what makes the vault
    unchanged here: as formalised it equates the root's whole `pre` and `post` states, while
    `Frames4` is an atom-level statement, and its adopted wording is about CPIs. The Token-owned
    data frame `rawForeignWrite16` gives the atom-level statement for any Token-owned account,
    passed or not, so "the vault is not passed" is not used.

`class_physical43` : every class gives `PhysicalTransaction`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix43
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41
attribute [local instance] Classical.propDecidable

/-- No call in the tree is addressed to the Pool or to the Token program. -/
def ForeignOnly43 (pool token : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => ForeignOnly43 pool token a ∧ ForeignOnly43 pool token b
  | .call ix _ _ _ _ _ body => ix.program_id ≠ pool ∧ ix.program_id ≠ token ∧ ForeignOnly43 pool token body

/-- The adopted owner-only data frame at every atom, with `cur` the program of the enclosing call,
and the vault Token-owned in every atom's before state. -/
def ForeignWrites43 (token key : solana_pubkey.Pubkey) : solana_pubkey.Pubkey → Execution21 → Prop
  | cur, .atom b a => AspisContracts.RUNTIME_CUSTODY21.rawForeignWrite16 cur token b a ∧
      (b key).copied_owner = token
  | cur, .seq a b => ForeignWrites43 token key cur a ∧ ForeignWrites43 token key cur b
  | _, .call ix _ _ _ _ _ body => ForeignWrites43 token key ix.program_id body

theorem frames_foreign43 (pool token key : solana_pubkey.Pubkey) (tree : Execution21) :
    ∀ (cur : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey), cur ≠ token →
    ForeignOnly43 pool token tree → ForeignWrites43 token key cur tree →
    Frames4 pool token key anc tree := by
  induction tree with
  | atom b a =>
    intro cur anc hcur _ w
    exact w.1 key w.2 hcur
  | seq x y ihx ihy =>
    intro cur anc hcur f w
    exact ⟨ihx cur anc hcur f.1 w.1, ihy cur anc hcur f.2 w.2⟩
  | call ix infos sg b a success body ih =>
    intro cur anc hcur f w
    intro _ _ _
    exact ih ix.program_id _ f.2.1 f.2.2 w

theorem scope_foreign43 (pool token key : solana_pubkey.Pubkey) (tree : Execution21) :
    ∀ anc : List solana_pubkey.Pubkey, ForeignOnly43 pool token tree → Scope4 pool token key anc tree := by
  induction tree with
  | atom b a => intro anc _; trivial
  | seq x y ihx ihy => intro anc f; exact ⟨ihx anc f.1, ihy anc f.2⟩
  | call ix infos sg b a success body ih =>
    intro anc f
    exact ⟨fun h => absurd h f.2.1, fun _ _ _ => ih _ f.2.2⟩

theorem nested_foreign43 (pool token : solana_pubkey.Pubkey) (tree : Execution21) :
    ∀ anc : List solana_pubkey.Pubkey, ForeignOnly43 pool token tree → Nested4 pool token anc tree := by
  induction tree with
  | atom b a => intro anc _; trivial
  | seq x y ihx ihy => intro anc f; exact ⟨ihx anc f.1, ihy anc f.2⟩
  | call ix infos sg b a success body ih =>
    intro anc f
    exact ⟨fun h => absurd h f.1, fun _ _ => ih _ f.2.2⟩

theorem tokenEffects_foreign43 (pool token key : solana_pubkey.Pubkey) (tree : Execution21) :
    ∀ anc : List solana_pubkey.Pubkey, ForeignOnly43 pool token tree → TokenEffects4 pool token key anc tree := by
  induction tree with
  | atom b a => intro anc _; trivial
  | seq x y ihx ihy => intro anc f; exact ⟨ihx anc f.1, ihy anc f.2⟩
  | call ix infos sg b a success body ih =>
    intro anc f
    exact ⟨fun h => absurd h f.2.1, fun _ _ _ => ih _ f.2.2⟩

theorem rootSuccess43 (e : Execution21) (aborts : AllCallsSucceeded e)
    (shape : ∃ ix infos sg b a s body, e = .call ix infos sg b a s body) : e.RootSuccess := by
  obtain ⟨ix, infos, sg, b, a, s, body, rfl⟩ := shape
  exact aborts.1

/-- The three classes of one observed transaction in a sequence about the vault `key`. -/
inductive TxClass43 (pool token key : solana_pubkey.Pubkey) (t : ObservedTransaction13)
    (rss : List (List Receipt1)) : Prop where
  | kind (x : Tx41 pool token t rss) (vault : x.vault = key) : TxClass43 pool token key t rss
  | failed (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = false) (receipts : rss = [])
      (row : FailedTransactionRow43 system t.1)
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token)
      (vaultOwner : (t.1.before key).copied_owner = token) : TxClass43 pool token key t rss
  | foreign (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = true)
      (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
      (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token)
      (vaultOwner : (t.1.before key).copied_owner = token)
      (aborts : ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
      (roots : ∀ r ∈ t.2, ∃ ix infos sg b a s body, r.1 = .call ix infos sg b a s body)
      (foreignOnly : ∀ r ∈ t.2, ForeignOnly43 pool token r.1)
      (wiring : ∀ r ∈ t.2, Endpoints4 pool token [] r.1)
      (writes : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        ForeignWrites43 token key ix.program_id body) :
      TxClass43 pool token key t rss

theorem class_physical43 {pool token key : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} (c : TxClass43 pool token key t rss) :
    PhysicalTransaction pool token key t rss := by
  cases c with
  | kind x vault =>
    subst vault
    exact (layer2_all_kinds41 x).1
  | failed system committed receipts row preprocess systemDifferent vaultOwner =>
    have notSystem : (t.1.before key).copied_owner ≠ system := by
      rw [vaultOwner]; exact fun h => systemDifferent h.symm
    have entryData : (t.1.entry key).copied_data = (t.1.before key).copied_data := by
      rcases (preprocess.2 key).2 with h | h
      · exact h
      · exact absurd h notSystem
    refine ⟨⟨entryData, ?_⟩, fun _ => failed_vault_data43 system key t.1 row notSystem, ?_⟩
    · simp [committed, receipts]
    · intro h; rw [committed] at h; exact absurd h (by simp)
  | foreign system committed rootEnumeration threading receiptAssembly preprocess systemDifferent
      vaultOwner aborts roots foreignOnly wiring writes =>
    have notSystem : (t.1.before key).copied_owner ≠ system := by
      rw [vaultOwner]; exact fun h => systemDifferent h.symm
    have entryData : (t.1.entry key).copied_data = (t.1.before key).copied_data := by
      rcases (preprocess.2 key).2 with h | h
      · exact h
      · exact absurd h notSystem
    refine ⟨⟨entryData, ?_⟩, fun h => by rw [committed] at h; exact absurd h (by simp), fun _ => aborts⟩
    simp only [committed, if_true]
    refine ⟨rootEnumeration, threading, receiptAssembly, ?_⟩
    intro r hr
    have ab : AllCallsSucceeded r.1 := aborts r.1 (by rw [rootEnumeration]; exact List.mem_map_of_mem hr)
    refine ⟨rootSuccess43 r.1 ab (roots r hr), wiring r hr, ?_, nested_foreign43 pool token r.1 [] (foreignOnly r hr),
      tokenEffects_foreign43 pool token key r.1 [] (foreignOnly r hr),
      scope_foreign43 pool token key r.1 [] (foreignOnly r hr)⟩
    obtain ⟨ix, infos, sg, b, a, s, body, h⟩ := roots r hr
    have fo := foreignOnly r hr
    rw [h] at fo ⊢
    exact (fun _ _ _ => frames_foreign43 pool token key body ix.program_id _ fo.2.1 fo.2.2
      (writes r hr ix infos sg b a s body h))

#print axioms frames_foreign43
#print axioms class_physical43
end AspisRefine.BorrowFix43
end
