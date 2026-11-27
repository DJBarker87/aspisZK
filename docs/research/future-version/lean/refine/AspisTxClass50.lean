import AspisTokenEffects50
import AspisTx49

/-! Round 50, part 3. Third-party Token transactions without the not-frozen assumption, and `sequence_solvency50`.

`tree50` is `tree44` (AspisTokenTree44.lean) with these changes and no others:
 * the domain `AmountDomain6` (`NonNative3` at every successful Token call) is replaced by `AmountDomain50`
   (`NonNativeShape48`: owner, width 165 and the `is_native` tag bytes, with NO state byte condition);
 * the conclusion `TokenEffects4` is replaced by `TokenEffects50`;
 * at a successful Token call the vault is either frozen or not. Not frozen: the live state byte is 1, so `NonNative3` holds and
   the adopted `amountEffect3`, `rawAuthority16` and `rawCustody16` apply exactly as in `tree44`. Frozen: the packed alternative of
   `rawCustody16` (the only one left, since no Pool instruction is an ancestor) gives the post width 165; rows G and H give an
   unchanged amount (`frozen_amount50`); row F gives a zero debit (`no_debit_frozen49`).
 The hypotheses rows F (`frozenRefuses49`), G (`freezeThawState49`) and H (`frozenOnlyThawClose50`) are added; `amountEffect3`,
 `RawRules16`, `Canonical11`, `Initial11`, the complete trace `Raw6`, `AllCallsSucceeded` and `NoPool44` are those of `tree44`.

`TxClass50` has the classes of `TxClass49` with the same fields for `kind`, `failed` and `foreign`; its `token` class takes
`AmountDomain50` and rows F, G, H instead of `AmountDomain6`. `sequence_solvency50` has the conclusion of `sequence_solvency49`
(`SolvencyConclusion4`); no premise anywhere mentions the state byte of the vault except through the case split above. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix50
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44 AspisRefine.BorrowFix48
  AspisRefine.BorrowFix49
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix43 AspisRefine.BorrowFix45 AspisRefine.BorrowFix47
attribute [local instance] Classical.propDecidable

/-- Domain at every successful Token call: the shape of the legacy vault image without the state byte. -/
def AmountDomain50 (token key : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => AmountDomain50 token key a ∧ AmountDomain50 token key b
  | .call ix _ _ b _ success body => if success then
      (ix.program_id = token → NonNativeShape48 token (b key)) ∧ AmountDomain50 token key body
    else True

theorem tree50 (writes : Writes6) (exec : Exec6) (pool token pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (initialization : ∃ mint, Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (rowG : AspisContracts.SPL_LEGACY_EXEC21.freezeThawState49 exec token)
    (rowH : AspisContracts.SPL_LEGACY_EXEC21.frozenOnlyThawClose50 exec token) (e : Execution21) :
    ∀ (cur : solana_pubkey.Pubkey) (anc : List solana_pubkey.Pubkey),
      (cur ≠ token ∨ IsCall44 e) → pool ∉ anc → NoPool44 pool e → AllCallsSucceeded e →
      Raw6 writes exec e → AmountDomain50 token key e →
      RawRules16 pool token pda initial cur anc e →
      custodyConfigurationBytes (e.pre key) = custodyConfigurationBytes initial → Live11 (e.pre key) →
      Endpoints4 pool token anc e ∧ Frames4 pool token key anc e ∧ Nested4 pool token anc e ∧
      TokenEffects50 pool token key anc e ∧ Scope4 pool token key anc e ∧
      custodyConfigurationBytes (e.post key) = custodyConfigurationBytes initial ∧
      Live11 (e.post key) := by
  have initialOwner : initial.copied_owner = token := initialization.choose_spec.1
  induction e with
  | atom b a =>
    intro cur anc hcur hpool np ab valid dom rules entry live
    have hcur' : cur ≠ token := by
      rcases hcur with h | h
      · exact h
      · exact absurd h (by simp [IsCall44])
    have own : (b key).copied_owner = token := (congrArg Prod.fst entry).trans initialOwner
    have data : (a key).copied_data = (b key).copied_data := rules.1 key own hcur'
    have owner : (a key).copied_owner = (b key).copied_owner :=
      owner_kept_live44 cur key b a rules.2 live
    refine ⟨trivial, data, trivial, trivial, trivial, ?_, ?_⟩
    · change custodyConfigurationBytes (a key) = _
      have : custodyConfigurationBytes (a key) = custodyConfigurationBytes (b key) := by
        simp only [custodyConfigurationBytes, owner, data]
      exact this.trans entry
    · change Live11 (a key)
      change Live11 (b key) at live
      unfold Live11 stateByte11 at *
      rw [data]; exact live
  | seq x y ihx ihy =>
    intro cur anc hcur hpool np ab valid dom rules entry live
    have hcur' : cur ≠ token ∨ IsCall44 x := by
      rcases hcur with h | h
      · exact Or.inl h
      · exact absurd h (by simp [IsCall44])
    have hcur'' : cur ≠ token ∨ IsCall44 y := by
      rcases hcur with h | h
      · exact Or.inl h
      · exact absurd h (by simp [IsCall44])
    have first := ihx cur anc hcur' hpool np.1 ab.1 valid.1 dom.1 rules.1 entry live
    have link : x.post = y.pre := valid.2.2
    have second := ihy cur anc hcur'' hpool np.2 ab.2 valid.2.1 dom.2 rules.2
      (by rw [← link]; exact first.2.2.2.2.2.1) (by rw [← link]; exact first.2.2.2.2.2.2)
    exact ⟨⟨link, first.1, second.1⟩, ⟨first.2.1, second.2.1⟩, ⟨first.2.2.1, second.2.2.1⟩,
      ⟨first.2.2.2.1, second.2.2.2.1⟩, ⟨first.2.2.2.2.1, second.2.2.2.2.1⟩,
      second.2.2.2.2.2.1, second.2.2.2.2.2.2⟩
  | call ix infos signers b a success body ih =>
    intro cur anc hcur hpool np ab valid dom rules entry live
    obtain ⟨hs, abb⟩ := ab
    subst hs
    obtain ⟨notPool, npb⟩ := np
    obtain ⟨ordinary, custody, authority, origin, _, bodyRules⟩ := rules
    have absent : pda ∉ signers := fun signed => hpool (origin signed)
    have postEq : (Execution21.call ix infos signers b a true body).post = a := by
      simp [Execution21.post]
    have domT : (ix.program_id = token → NonNativeShape48 token (b key)) ∧ AmountDomain50 token key body := by
      simpa [AmountDomain50] using dom
    have entry' : custodyConfigurationBytes (b key) = custodyConfigurationBytes initial := entry
    have live' : Live11 (b key) := live
    by_cases isToken : ix.program_id = token
    · have shape : NonNativeShape48 token (b key) := domT.1 isToken
      have packedOrSigned := custody canonical initialization key isToken rfl live' entry'
        (ordinary isToken rfl)
      rcases packedOrSigned with packed | signed
      · have execEq : exec ix b = some a := valid.1
        have width := packed_width44 _ _ packed.1
        by_cases fz : FrozenAccount48 token (b key)
        · have amt := frozen_amount50 (key := key) rowG rowH (ix, anc) b a isToken execEq
            (frozenNonNative_of_shape50 token (b key) shape fz) width
          refine ⟨fun _ h => absurd isToken h, fun _ h => absurd isToken h,
            ⟨fun h => absurd h notPool, fun _ h => absurd isToken h⟩,
            ⟨fun _ _ => ⟨width, Or.inr ⟨fz, hpool, amt⟩⟩, fun _ h => absurd isToken h⟩,
            ⟨fun _ _ op' decoded' => ⟨fun hp => absurd hp hpool, fun _ =>
              no_debit_frozen49 rowF (ix, anc) b a op' isToken execEq decoded' fz⟩,
              fun _ h => absurd isToken h⟩, ?_, ?_⟩
          · rw [postEq]; exact (packed_effect_custody11 _ _ packed.1).trans entry'
          · rw [postEq]; exact packed.2
        · have nn : NonNative3 token (b key) :=
            (nonNative3_iff48 token (b key)).2 ⟨shape, state_one_of_not_frozen48 token (b key) live' shape fz⟩
          obtain ⟨op, decoded, effect⟩ := spl (ix, anc) b a key isToken nn execEq
          refine ⟨fun _ h => absurd isToken h, fun _ h => absurd isToken h,
            ⟨fun h => absurd h notPool, fun _ h => absurd isToken h⟩,
            ⟨fun _ _ => ⟨width, Or.inl ⟨op, decoded, effect⟩⟩, fun _ h => absurd isToken h⟩,
            ⟨fun _ _ op' decoded' => ⟨fun hp => absurd hp hpool, fun _ => ?_⟩,
              fun _ h => absurd isToken h⟩, ?_, ?_⟩
          · by_contra h
            exact absent (authority canonical initialization key anc op' isToken rfl entry'
              (ordinary isToken rfl) nn decoded' (by omega))
          · rw [postEq]; exact (packed_effect_custody11 _ _ packed.1).trans entry'
          · rw [postEq]; exact packed.2
      · exact absurd signed absent
    · have bodyPre : body.pre = b := valid.2.2.1
      have bodyPost : body.post = a := valid.2.2.2
      have hcurBody : ix.program_id ≠ token ∨ IsCall44 body := Or.inl isToken
      have nextNoPool : pool ∉ anc ++ [ix.program_id] := by
        simp [hpool, Ne.symm notPool]
      have child := ih ix.program_id (anc ++ [ix.program_id]) hcurBody nextNoPool npb abb valid.2.1
        domT.2 (bodyRules rfl isToken notPool) (by rw [bodyPre]; exact entry')
        (by rw [bodyPre]; exact live')
      rw [bodyPost] at child
      exact ⟨fun _ _ _ => ⟨bodyPre, bodyPost, child.1⟩, fun _ _ _ => child.2.1,
        ⟨fun h => absurd h notPool, fun _ _ => child.2.2.1⟩,
        ⟨fun h => absurd h isToken, fun _ _ _ => child.2.2.2.1⟩,
        ⟨fun h => absurd h isToken, fun _ _ _ => child.2.2.2.2.1⟩,
        by rw [postEq]; exact child.2.2.2.2.2.1, by rw [postEq]; exact child.2.2.2.2.2.2⟩

/-- The five physical facts of one root, with `TokenEffects50`. -/
def RootFacts50 (pool token key : solana_pubkey.Pubkey) (e : Execution21) : Prop :=
  Endpoints4 pool token [] e ∧ Frames4 pool token key [] e ∧ Nested4 pool token [] e ∧
    TokenEffects50 pool token key [] e ∧ Scope4 pool token key [] e

theorem token_step50 (writes : Writes6) (exec : Exec6) (pool token pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (initialization : ∃ mint, Initial11 token mint pda initial) (canonical : Canonical11 pool pda)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.amountEffect3 exec token)
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (rowG : AspisContracts.SPL_LEGACY_EXEC21.freezeThawState49 exec token)
    (rowH : AspisContracts.SPL_LEGACY_EXEC21.frozenOnlyThawClose50 exec token)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (s : Bool) (body : Execution21)
    (np : NoPool44 pool (.call ix infos sg b a s body))
    (ab : AllCallsSucceeded (.call ix infos sg b a s body))
    (tr : Raw6 writes exec (.call ix infos sg b a s body))
    (dom : AmountDomain50 token key (.call ix infos sg b a s body))
    (rules : RawRules16 pool token pda initial ix.program_id [] (.call ix infos sg b a s body))
    (inv : Inv44 initial key (Execution21.call ix infos sg b a s body).pre) :
    RootFacts50 pool token key (.call ix infos sg b a s body) ∧
      Inv44 initial key (Execution21.call ix infos sg b a s body).post := by
  have r := tree50 writes exec pool token pda key initial initialization canonical spl rowF rowG rowH
    (.call ix infos sg b a s body) ix.program_id [] (Or.inr trivial) (by simp) np ab tr dom rules
    inv.1 inv.2
  exact ⟨⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1⟩, r.2.2.2.2.2⟩

theorem committed_assembly50 (pool token key system : solana_pubkey.Pubkey)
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
      Inv44 initial key e.pre → RootFacts50 pool token key e ∧ Inv44 initial key e.post)
    (inv : Inv44 initial key t.1.before) :
    PhysicalTransactionC50 pool token key t rss ∧ Inv44 initial key t.1.after := by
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
  have result := thread_roots44 (Inv44 initial key) (RootFacts50 pool token key) _ _ _ threading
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

inductive TxClass50 (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop where
  | kind (x : Tx49 pool token t rss) (vault : x.vault = key)
      (writes : Writes6) (exec : Exec6)
      (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
      (trace : Raw6 writes exec x.root)
      (rules : PoolRules45 token pool x.root)
      (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token) :
      TxClass50 pool token key initial t rss
  | failed (system : solana_pubkey.Pubkey)
      (committed : t.1.committed = false) (receipts : rss = [])
      (row : FailedTransactionRow43 system t.1)
      (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
      (systemDifferent : system ≠ token) : TxClass50 pool token key initial t rss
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
      TxClass50 pool token key initial t rss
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
      (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
      (rowG : AspisContracts.SPL_LEGACY_EXEC21.freezeThawState49 exec token)
      (rowH : AspisContracts.SPL_LEGACY_EXEC21.frozenOnlyThawClose50 exec token)
      (domain : ∀ r ∈ t.2, AmountDomain50 token key r.1)
      (rules : ∀ r ∈ t.2, ∀ ix infos sg b a s body, r.1 = .call ix infos sg b a s body →
        RawRules16 pool token pda initial ix.program_id [] r.1) :
      TxClass50 pool token key initial t rss

theorem class_facts50 {pool token key mint pda : solana_pubkey.Pubkey} {initial : account_write.AccountCopyV1}
    {t : ObservedTransaction13} {rss : List (List Receipt1)}
    (c : TxClass50 pool token key initial t rss) (init : Initial11 token mint pda initial)
    (inv : Inv44 initial key t.1.before) :
    PhysicalTransactionC50 pool token key t rss ∧ Inv44 initial key t.1.after := by
  have initialOwner : initial.copied_owner = token := init.1
  cases c with
  | kind x vault writes exec rowF trace rules spl =>
    have r := AspisRefine.BorrowFix47.class_facts47 (mint := mint) (pda := pda)
      (AspisRefine.BorrowFix49.toClass47 (TxClass49.kind x vault writes exec rowF trace rules spl)) init inv
    exact ⟨physical50_of r.1, r.2⟩
  | failed system committed receipts row preprocess systemDifferent =>
    have r : PhysicalTransaction pool token key t rss ∧ Inv44 initial key t.1.after :=
      class_facts44 (pool := pool) (TxClass44.failed (pool := pool) system committed receipts row preprocess systemDifferent)
      initialOwner inv
    exact ⟨physical50_of r.1, r.2⟩
  | foreign system committed rootEnumeration threading receiptAssembly preprocess systemDifferent
      aborts roots foreignOnly writes exec trace rules =>
    have r : PhysicalTransaction pool token key t rss ∧ Inv44 initial key t.1.after :=
      class_facts44 (pool := pool) (TxClass44.foreign (pool := pool) system committed rootEnumeration threading receiptAssembly
      preprocess systemDifferent aborts roots foreignOnly writes exec trace rules) initialOwner inv
    exact ⟨physical50_of r.1, r.2⟩
  | token system pda' canonical initialization committed rootEnumeration threading receiptAssembly
      preprocess systemDifferent aborts roots noPool writes exec trace spl rowF rowG rowH domain rules =>
    refine committed_assembly50 pool token key system initial initialOwner t rss committed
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
    exact token_step50 writes exec pool token pda' key initial initialization canonical spl rowF rowG rowH
      ix infos sg b a s body np abe tr dm ru pre

theorem physical_seq50 (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (init : Initial11 token mint pda initial)
    (a : PhysicalAccountState) (ts : List ObservedTransaction13) (obs : Observations1)
    (classes : List.Forall₂ (TxClass50 pool token key initial) ts obs) :
    ∀ b : PhysicalAccountState, Transactions13 ts b a → Inv44 initial key b →
      List.Forall₂ (PhysicalTransactionC50 pool token key) ts obs := by
  induction classes with
  | nil => intro b _ _; exact List.Forall₂.nil
  | @cons t rs ts' obs' c _ ih =>
    intro b thread inv
    obtain ⟨first, rest⟩ := thread
    have inv' : Inv44 initial key t.1.before := by rw [first]; exact inv
    have r := class_facts50 c init inv'
    exact List.Forall₂.cons r.1 (ih _ rest r.2)

theorem sequence_solvency50 (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : Observations1) (before after : PhysicalAccountState)
    (init : Initial11 token mint pda initial)
    (width : initial.copied_data.deref.val.length = 165) (start : before key = initial)
    (thread : Transactions13 ts before after)
    (classes : List.Forall₂ (TxClass50 pool token key initial) ts observations) :
    SolvencyConclusion4 pool token key observations before after := by
  have startInv : Inv44 initial key before := by
    refine ⟨by rw [start], ?_⟩
    rw [start]; exact initial_live13 token mint pda initial init
  exact layer2_sequence50 pool token key initial ts observations before after width start thread
    (physical_seq50 pool token key mint pda initial init after ts observations classes before thread startInv)

#print axioms tree50
#print axioms token_step50
#print axioms committed_assembly50
#print axioms class_facts50
#print axioms sequence_solvency50
end AspisRefine.BorrowFix50
end
