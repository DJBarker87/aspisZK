import AspisTokenTree44

/-! Round 44, part 3. `TxClass44`: the four classes of one observed transaction in a sequence about the
vault `key`, with the vault invariant `Inv44` carried along the sequence instead of being assumed
per transaction.

`Inv44 token initial key s` : the vault's custody-configuration bytes in `s` (owner, mint, authority,
delegate, delegated amount, close authority; `custodyConfigurationBytes`) equal those of the initial
image and its state byte is live (1 or 2, `Live11`). With `initial.copied_owner = token` it gives
"the vault is Token-owned". The invariant is established at the start of a sequence from the initial
image (`Initial11`, `initial_live13`) and each class proves that it keeps it:

(a) `kind`: a committed Tx41 kind (round 41). The kind's own antecedent does not state that the vault's
    configuration and live byte survive the transaction; that is the explicit field `keep` (a premise,
    not derived here).
(b) `failed`: the corrected failed-transaction row. The vault is Token-owned (from `Inv44` and
    `initialOwner`), hence neither fee payer nor nonce account; owner and data are unchanged.
(c) `foreign`: committed, no Pool call and no Token call anywhere. The adopted data frame and the
    RuntimeOwnerChange8 projection at each atom (`ForeignRules44`), the complete-trace relation `Raw6`
    (wiring). "Token-owned at every atom" is DERIVED (`frames_owner44`).
(d) `token`: committed, no Pool instruction, Token calls allowed (as roots or CPIs). The adopted rows of
    `RawRules16`, the SPL amount-effect row, `AmountDomain6`, `Canonical11`, `Initial11`, the complete
    trace, the error-abort row (`tree44`).

`class_facts44` : each class, from `Inv44` of the transaction's `before` state and an initial image
owned by the Token program, gives `PhysicalTransaction` and `Inv44` of its `after` state. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix44
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix43
attribute [local instance] Classical.propDecidable

def Inv44 (initial : account_write.AccountCopyV1) (key : solana_pubkey.Pubkey)
    (s : PhysicalAccountState) : Prop :=
  custodyConfigurationBytes (s key) = custodyConfigurationBytes initial ∧ Live11 (s key)

theorem inv_owner44 {token key : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {s : PhysicalAccountState} (initialOwner : initial.copied_owner = token) (h : Inv44 initial key s) :
    (s key).copied_owner = token :=
  (congrArg Prod.fst h.1).trans initialOwner

theorem inv_same44 {initial : account_write.AccountCopyV1} {key : solana_pubkey.Pubkey}
    {s s' : PhysicalAccountState} (o : (s' key).copied_owner = (s key).copied_owner)
    (d : (s' key).copied_data = (s key).copied_data) (h : Inv44 initial key s) : Inv44 initial key s' := by
  obtain ⟨c, l⟩ := h
  refine ⟨?_, ?_⟩
  · have : custodyConfigurationBytes (s' key) = custodyConfigurationBytes (s key) := by
      simp only [custodyConfigurationBytes, o, d]
    exact this.trans c
  · unfold Live11 stateByte11 at *
    rw [d]; exact l

theorem inv_entry44 (system token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialOwner : initial.copied_owner = token) (t : Transaction21)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t) (distinct : system ≠ token)
    (h : Inv44 initial key t.before) : Inv44 initial key t.entry := by
  have pre := preprocessing_split13 system token key t preprocess distinct.symm
    (inv_owner44 initialOwner h)
  refine ⟨pre.1.trans h.1, ?_⟩
  have live := h.2
  unfold Live11 at live ⊢
  rw [pre.2]; exact live

theorem inv_failed44 (system token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (initialOwner : initial.copied_owner = token) (t : Transaction21)
    (row : FailedTransactionRow43 system t) (distinct : system ≠ token)
    (h : Inv44 initial key t.before) : Inv44 initial key t.rolledBack := by
  have notSystem : (t.before key).copied_owner ≠ system := by
    rw [inv_owner44 initialOwner h]; exact fun e => distinct e.symm
  have d := failed_vault_data43 system key t row notSystem
  obtain ⟨fp, nonce, -, -, owners, -, -, -⟩ := row
  exact inv_same44 (owners key) d h

theorem thread_roots44 (P : PhysicalAccountState → Prop) (Q : Execution21 → Prop)
    (es : List Execution21) (b a : PhysicalAccountState) (thread : Thread21 es b a) :
    (∀ e ∈ es, P e.pre → Q e ∧ P e.post) → P b → (∀ e ∈ es, Q e) ∧ P a := by
  induction thread with
  | nil s => intro _ h; exact ⟨by simp, h⟩
  | cons e es b a link rest ih =>
    intro step start
    have s1 := step e List.mem_cons_self (by rw [link]; exact start)
    have r := ih (fun x hx => step x (List.mem_cons_of_mem _ hx)) s1.2
    refine ⟨fun x hx => ?_, r.2⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact s1.1
    · exact r.1 x hx

/-- The five physical facts of one root. -/
def RootFacts44 (pool token key : solana_pubkey.Pubkey) (e : Execution21) : Prop :=
  Endpoints4 pool token [] e ∧ Frames4 pool token key [] e ∧ Nested4 pool token [] e ∧
    TokenEffects4 pool token key [] e ∧ Scope4 pool token key [] e

theorem foreign_step44 (writes : Writes6) (exec : Exec6) (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (initialOwner : initial.copied_owner = token)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (s : Bool) (body : Execution21)
    (fo : ForeignOnly43 pool token (.call ix infos sg b a s body))
    (ab : AllCallsSucceeded (.call ix infos sg b a s body))
    (tr : Raw6 writes exec (.call ix infos sg b a s body))
    (rules : ForeignRules44 token ix.program_id body)
    (inv : Inv44 initial key (Execution21.call ix infos sg b a s body).pre) :
    RootFacts44 pool token key (.call ix infos sg b a s body) ∧
      Inv44 initial key (Execution21.call ix infos sg b a s body).post := by
  have ep := endpoints_of_raw6 writes exec pool token (.call ix infos sg b a s body) [] tr
  have own : ((Execution21.call ix infos sg b a s body).pre key).copied_owner = token :=
    inv_owner44 initialOwner inv
  have fr := frames_owner44 pool token key (.call ix infos sg b a s body) ix.program_id []
    fo.2.1 fo ab ep rules own
  refine ⟨⟨ep, fr.1, nested_foreign43 pool token _ [] fo, tokenEffects_foreign43 pool token key _ [] fo,
    scope_foreign43 pool token key _ [] fo⟩, ?_⟩
  exact inv_same44 (fr.2.1.trans own.symm) fr.2.2 inv

theorem token_step44 (writes : Writes6) (exec : Exec6) (pool token pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (initialization : ∃ mint, Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (s : Bool) (body : Execution21)
    (np : NoPool44 pool (.call ix infos sg b a s body))
    (ab : AllCallsSucceeded (.call ix infos sg b a s body))
    (tr : Raw6 writes exec (.call ix infos sg b a s body))
    (dom : AmountDomain6 token key (.call ix infos sg b a s body))
    (rules : RawRules16 pool token pda initial ix.program_id [] (.call ix infos sg b a s body))
    (inv : Inv44 initial key (Execution21.call ix infos sg b a s body).pre) :
    RootFacts44 pool token key (.call ix infos sg b a s body) ∧
      Inv44 initial key (Execution21.call ix infos sg b a s body).post := by
  have r := tree44 writes exec pool token pda key initial initialization canonical spl
    (.call ix infos sg b a s body) ix.program_id [] (Or.inr trivial) (by simp) np ab tr dom rules
    inv.1 inv.2
  exact ⟨⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1⟩, r.2.2.2.2.2⟩

/-- The four classes of one observed transaction. -/
inductive TxClass44 (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop where
  | kind (x : Tx41 pool token t rss) (vault : x.vault = key)
      (keep : Inv44 initial key t.1.before → Inv44 initial key t.1.after) :
      TxClass44 pool token key initial t rss
  | failed (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = false) (receipts : rss = [])
      (row : FailedTransactionRow43 system t.1)
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token) : TxClass44 pool token key initial t rss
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
      TxClass44 pool token key initial t rss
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
      TxClass44 pool token key initial t rss

/-- Shared assembly of the committed classes from a per-root step. -/
theorem committed_assembly44 (pool token key system : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (initialOwner : initial.copied_owner = token)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (systemDifferent : system ≠ token)
    (aborts : ∀ e ∈ t.1.instructions, AllCallsSucceeded e)
    (roots : ∀ r ∈ t.2, ∃ ix infos sg b a s body, r.1 = .call ix infos sg b a s body)
    (step : ∀ e ∈ t.1.instructions, (∃ ix infos sg b a s body, e = .call ix infos sg b a s body) →
      Inv44 initial key e.pre → RootFacts44 pool token key e ∧ Inv44 initial key e.post)
    (inv : Inv44 initial key t.1.before) :
    PhysicalTransaction pool token key t rss ∧ Inv44 initial key t.1.after := by
  have notSystem : (t.1.before key).copied_owner ≠ system := by
    rw [inv_owner44 initialOwner inv]; exact fun h => systemDifferent h.symm
  have entryData : (t.1.entry key).copied_data = (t.1.before key).copied_data := by
    rcases (preprocess.2 key).2 with h | h
    · exact h
    · exact absurd h notSystem
  have entryInv := inv_entry44 system token key initial initialOwner t.1 preprocess systemDifferent inv
  have shapes : ∀ e ∈ t.1.instructions, ∃ ix infos sg b a s body, e = .call ix infos sg b a s body := by
    intro e he
    rw [rootEnumeration] at he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    exact roots r hr
  have result := thread_roots44 (Inv44 initial key) (RootFacts44 pool token key) _ _ _ threading
    (fun e he => step e he (shapes e he)) entryInv
  have endpoint : t.1.after = t.1.tentative := by simp [Transaction21.after, committed]
  refine ⟨⟨⟨entryData, ?_⟩, fun h => by rw [committed] at h; exact absurd h (by simp), fun _ => aborts⟩,
    by rw [endpoint]; exact result.2⟩
  simp only [committed, if_true]
  refine ⟨rootEnumeration, threading, receiptAssembly, ?_⟩
  intro r hr
  have mem : r.1 ∈ t.1.instructions := by rw [rootEnumeration]; exact List.mem_map_of_mem hr
  have ab : AllCallsSucceeded r.1 := aborts r.1 mem
  have facts := result.1 r.1 mem
  exact ⟨rootSuccess43 r.1 ab (roots r hr), facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1,
    facts.2.2.2.2⟩

theorem class_facts44 {pool token key : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (c : TxClass44 pool token key initial t rss) (initialOwner : initial.copied_owner = token)
    (inv : Inv44 initial key t.1.before) :
    PhysicalTransaction pool token key t rss ∧ Inv44 initial key t.1.after := by
  cases c with
  | kind x vault keep =>
    subst vault
    exact ⟨(layer2_all_kinds41 x).1, keep inv⟩
  | failed system committed receipts row preprocess systemDifferent =>
    have notSystem : (t.1.before key).copied_owner ≠ system := by
      rw [inv_owner44 initialOwner inv]; exact fun h => systemDifferent h.symm
    have entryData : (t.1.entry key).copied_data = (t.1.before key).copied_data := by
      rcases (preprocess.2 key).2 with h | h
      · exact h
      · exact absurd h notSystem
    have afterEq : t.1.after = t.1.rolledBack := by simp [Transaction21.after, committed]
    refine ⟨⟨⟨entryData, ?_⟩, fun _ => failed_vault_data43 system key t.1 row notSystem, ?_⟩, ?_⟩
    · simp [committed, receipts]
    · intro h; rw [committed] at h; exact absurd h (by simp)
    · rw [afterEq]; exact inv_failed44 system token key initial initialOwner t.1 row systemDifferent inv
  | foreign system committed rootEnumeration threading receiptAssembly preprocess systemDifferent
      aborts roots foreignOnly writes exec trace rules =>
    refine committed_assembly44 pool token key system initial initialOwner t rss committed
      rootEnumeration threading receiptAssembly preprocess systemDifferent aborts roots ?_ inv
    intro e he shape pre
    rw [rootEnumeration] at he
    obtain ⟨r, hr, hre⟩ := List.mem_map.mp he
    have abe : AllCallsSucceeded e := aborts e (by rw [rootEnumeration]; exact he)
    obtain ⟨ix, infos, sg, b, a, s, body, rfl⟩ := shape
    have hr1 : r.1 = .call ix infos sg b a s body := hre
    have fo := foreignOnly r hr
    have tr := trace r hr
    have ru := rules r hr ix infos sg b a s body hr1
    rw [hr1] at fo tr
    exact foreign_step44 writes exec pool token key initial initialOwner ix infos sg b a s body fo abe tr ru pre
  | token system pda canonical initialization committed rootEnumeration threading receiptAssembly
      preprocess systemDifferent aborts roots noPool writes exec trace spl domain rules =>
    refine committed_assembly44 pool token key system initial initialOwner t rss committed
      rootEnumeration threading receiptAssembly preprocess systemDifferent aborts roots ?_ inv
    intro e he shape pre
    rw [rootEnumeration] at he
    obtain ⟨r, hr, hre⟩ := List.mem_map.mp he
    have abe : AllCallsSucceeded e := aborts e (by rw [rootEnumeration]; exact he)
    obtain ⟨ix, infos, sg, b, a, s, body, rfl⟩ := shape
    have hr1 : r.1 = .call ix infos sg b a s body := hre
    have np := noPool r hr
    have tr := trace r hr
    have dm := domain r hr
    have ru := rules r hr ix infos sg b a s body hr1
    rw [hr1] at np tr dm ru
    exact token_step44 writes exec pool token pda key initial initialization canonical spl
      ix infos sg b a s body np abe tr dm ru pre

#print axioms inv_entry44
#print axioms inv_failed44
#print axioms thread_roots44
#print axioms foreign_step44
#print axioms token_step44
#print axioms committed_assembly44
#print axioms class_facts44
end AspisRefine.BorrowFix44
end
