import AspisFrozenCall50

/-! Round 50, part 2. The Layer 2 arithmetic of round 7 with a Token-call clause that does not demand `NonNative3`.

`TokenEffects4` (AspisVaultPhysicalStatement4.lean:53) demands, at every successful Token call, `NonNative3 token (b key)` (an
Initialized, non-native image, state byte 1), the post width 165, and a decoded raw effect `RawEffect3 op key (b key) (a key)`.
Round 7's accounting proof destructures the `NonNative3` conjunct and never uses it (AspisVaultPhysicalProof7.lean:75,
`obtain ⟨domain,outWidth,op,decoded,effect⟩`). `TokenEffects50` replaces the conjunct by a case split on the call:

 (a) the post width is 165 and the decoded raw effect holds (as before, without `NonNative3`), or
 (b) the vault image before is frozen, no Pool instruction is an ancestor, the post width is 165 and the amount observation
     is unchanged.

`PhysicalTransaction50` and `PhysicalTransactionC50` are `PhysicalTransaction4` and `PhysicalTransaction` with `TokenEffects50`.
`physical50_of`: every `PhysicalTransaction` is a `PhysicalTransactionC50` (clause (a), forgetting `NonNative3`).

The accounting becomes an inequality: `ledger(pre) + deposits ≤ ledger(post) + debits`, with the credits dropped. Round 7's
equation `ledger(post) + debits = ledger(pre) + deposits + credits` cannot hold at clause (b) in general: a Token instruction
that decodes as a MintTo of a positive amount to the frozen vault leaves the data unchanged under rows F, G and H, so its
decoded credit has no counterpart in the data. At clause (b) the deposit and debit contributions of the receipt are zero
(no Pool ancestor, `frozen_contrib50`), so the inequality is what the conclusion `SolvencyConclusion4` needs:
`aBase + deposits ≤ aEnd + debits`.

`layer2_sequence50` is the sequence form: the exact conclusion of `layer2_proved7` for a list of `PhysicalTransactionC50`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix50
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix48 AspisRefine.BorrowFix7Proof
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
attribute [local instance] Classical.propDecidable

def TokenEffects50 (pool token key : solana_pubkey.Pubkey)
    (ancestors : List solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => TokenEffects50 pool token key ancestors a ∧ TokenEffects50 pool token key ancestors b
  | .call ix _ _ b a success body =>
      (ix.program_id = token → success = true →
        (a key).copied_data.deref.val.length = 165 ∧
        ((∃ op, instructionOp3 (ix,ancestors) = some op ∧ RawEffect3 op key (b key) (a key)) ∨
          (FrozenAccount48 token (b key) ∧ pool ∉ ancestors ∧
            vaultAmount1 (a key) = vaultAmount1 (b key)))) ∧
      (success = true → ix.program_id ≠ token →
        (ix.program_id = pool → ancestors = []) →
        TokenEffects50 pool token key (ancestors ++ [ix.program_id]) body)

theorem tokenEffects50_of4 (pool token key : solana_pubkey.Pubkey) (e : Execution21) :
    ∀ anc, TokenEffects4 pool token key anc e → TokenEffects50 pool token key anc e := by
  induction e with
  | atom b a => intro anc _; trivial
  | seq x y ihx ihy => intro anc h; exact ⟨ihx anc h.1, ihy anc h.2⟩
  | call ix infos sg b a s body ih =>
    intro anc h
    refine ⟨fun p ok => ?_, fun hs ht hp => ih _ (h.2 hs ht hp)⟩
    obtain ⟨-, w, op, d, ef⟩ := h.1 p ok
    exact ⟨w, Or.inl ⟨op, d, ef⟩⟩

def PhysicalTransaction50 (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  (t.1.entry key).copied_data = (t.1.before key).copied_data ∧
  if t.1.committed then
    t.1.instructions = t.2.map Prod.fst ∧
    Thread21 t.1.instructions t.1.entry t.1.tentative ∧
    rss = t.2.map (fun r => scopedReceipts16 token [] r.1) ∧
    ∀ r ∈ t.2, r.1.RootSuccess ∧ Endpoints4 pool token [] r.1 ∧
      Frames4 pool token key [] r.1 ∧ Nested4 pool token [] r.1 ∧
      TokenEffects50 pool token key [] r.1 ∧ Scope4 pool token key [] r.1
  else rss = []

def PhysicalTransactionC50 (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  PhysicalTransaction50 pool token key t rss ∧
  (t.1.committed = false →
    (t.1.rolledBack key).copied_data = (t.1.before key).copied_data) ∧
  (t.1.committed = true → ∀ e ∈ t.1.instructions, AllCallsSucceeded e)

theorem physical50_of {pool token key : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} (h : PhysicalTransaction pool token key t rss) :
    PhysicalTransactionC50 pool token key t rss := by
  obtain ⟨⟨entry, rest⟩, rb, ac⟩ := h
  refine ⟨⟨entry, ?_⟩, rb, ac⟩
  by_cases hc : t.1.committed = true
  · rw [if_pos hc] at rest ⊢
    obtain ⟨a, b, c, d⟩ := rest
    exact ⟨a, b, c, fun r hr => by
      obtain ⟨x1, x2, x3, x4, x5, x6⟩ := d r hr
      exact ⟨x1, x2, x3, x4, tokenEffects50_of4 _ _ _ _ _ x5, x6⟩⟩
  · rw [if_neg hc] at rest ⊢
    exact rest

theorem contrib_nopool50 (pool token key : solana_pubkey.Pubkey) (r : Receipt1) (h : pool ∉ r.2) :
    (contribution4 pool token key r).1 = 0 ∧ (contribution4 pool token key r).2.1 = 0 := by
  unfold contribution4
  split
  · simp
  · split
    · simp
    · split_ifs <;> simp_all

theorem tree_accounting50 (pool token key : solana_pubkey.Pubkey) (e : Execution21)
    (anc : List solana_pubkey.Pubkey)
    (endpoints : Endpoints4 pool token anc e) (frames : Frames4 pool token key anc e)
    (nested : Nested4 pool token anc e) (effects : TokenEffects50 pool token key anc e)
    (scope : Scope4 pool token key anc e)
    (width : (e.pre key).copied_data.deref.val.length = 165) :
    (e.post key).copied_data.deref.val.length = 165 ∧
    ledgerValue3 (e.pre key) + deposits16 pool token key (scopedReceipts16 token anc e) ≤
      ledgerValue3 (e.post key) + debits16 pool token key (scopedReceipts16 token anc e) := by
  induction e generalizing anc with
  | atom b a =>
    refine ⟨?_,?_⟩
    · change (a key).copied_data.deref.val.length = 165
      rw [frames]; exact width
    · have same := data_amount7 _ _ frames
      simp [Execution21.pre,Execution21.post,scopedReceipts16,debits16,deposits16,ledgerValue3,same]
  | seq a b ia ib =>
    obtain ⟨link,ea,eb⟩ := endpoints
    have first := ia anc ea frames.1 nested.1 effects.1 scope.1 width
    have nextWidth : (b.pre key).copied_data.deref.val.length = 165 := by rw [← link]; exact first.1
    have last := ib anc eb frames.2 nested.2 effects.2 scope.2 nextWidth
    refine ⟨last.1,?_⟩
    have amounts := congrArg (fun st => ledgerValue3 (st key)) link
    simp only [Execution21.pre,Execution21.post,scopedReceipts16,debits16,deposits16,
      List.map_append,List.sum_append] at *
    omega
  | call ix infos signers b a success body ih =>
    cases success with
    | false =>
      exact ⟨width,by simp [Execution21.pre,Execution21.post,scopedReceipts16,debits16,deposits16]⟩
    | true =>
      by_cases tok : ix.program_id = token
      · obtain ⟨outWidth,h⟩ := effects.1 tok rfl
        refine ⟨outWidth,?_⟩
        have sc : scopedReceipts16 token anc (.call ix infos signers b a true body) = [(ix,anc)] := by
          simp [scopedReceipts16, tok]
        rw [sc]
        simp only [Execution21.pre,Execution21.post,debits16,deposits16,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,Nat.add_zero,if_true,ite_true]
        rcases h with ⟨op,decoded,effect⟩ | ⟨-,nopool,amt⟩
        · have eqn := token_ledger7 pool token key (ix,anc) op (b key) (a key) tok decoded effect
            (scope.1 tok rfl op decoded)
          omega
        · have z := contrib_nopool50 pool token key (ix,anc) nopool
          have same : ledgerValue3 (a key) = ledgerValue3 (b key) := by simp [ledgerValue3, amt]
          omega
      · have top : ix.program_id = pool → anc = [] := by
          intro hp
          by_contra hn
          have impossible := nested.1 hp hn
          cases impossible
        obtain ⟨start,finish,ep⟩ := endpoints rfl tok top
        have childWidth : (body.pre key).copied_data.deref.val.length = 165 := by rw [start]; exact width
        have child := ih (anc ++ [ix.program_id]) ep (frames rfl tok top)
          (nested.2 rfl tok) (effects.2 rfl tok top) (scope.2 rfl tok top) childWidth
        rw [start,finish] at child
        simpa [Execution21.pre,Execution21.post,scopedReceipts16,tok] using child

theorem roots_accounting50 (pool token key : solana_pubkey.Pubkey)
    (es : List Execution21) (b a : PhysicalAccountState) (thread : Thread21 es b a)
    (physical : ∀ e ∈ es, Endpoints4 pool token [] e ∧ Frames4 pool token key [] e ∧
      Nested4 pool token [] e ∧ TokenEffects50 pool token key [] e ∧ Scope4 pool token key [] e)
    (width : (b key).copied_data.deref.val.length = 165) :
    (a key).copied_data.deref.val.length = 165 ∧
    ledgerValue3 (b key) + deposits16 pool token key (es.flatMap (scopedReceipts16 token [])) ≤
      ledgerValue3 (a key) + debits16 pool token key (es.flatMap (scopedReceipts16 token [])) := by
  induction thread with
  | nil b => exact ⟨width,by simp [debits16,deposits16]⟩
  | cons e es b a link rest ih =>
    obtain ⟨ep,fr,ne,ef,sc⟩ := physical e List.mem_cons_self
    have one := tree_accounting50 pool token key e [] ep fr ne ef sc (by rw [link]; exact width)
    have later := ih (fun x hx => physical x (List.mem_cons_of_mem _ hx)) one.1
    refine ⟨later.1,?_⟩
    have begin := congrArg (fun st => ledgerValue3 (st key)) link
    simp only [List.flatMap_cons,debits16,deposits16,List.map_append,List.sum_append] at *
    omega

theorem transaction_accounting50 (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (physical : PhysicalTransaction50 pool token key t rss)
    (rollback : t.1.committed = false →
      (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)
    (width : (t.1.before key).copied_data.deref.val.length = 165) :
    (t.1.after key).copied_data.deref.val.length = 165 ∧
    ledgerValue3 (t.1.before key) + deposits16 pool token key rss.flatten ≤
      ledgerValue3 (t.1.after key) + debits16 pool token key rss.flatten := by
  obtain ⟨entry,rest⟩ := physical
  cases hc : t.1.committed with
  | false =>
    have rs : rss = [] := by simpa only [hc,Bool.false_eq_true,ite_false] using rest
    have data := rollback hc
    subst rss
    refine ⟨?_,?_⟩
    · simpa only [Transaction21.after,hc,Bool.false_eq_true,ite_false,data] using width
    · have same := data_amount7 _ _ data
      simp [Transaction21.after,hc,ledgerValue3,debits16,deposits16,same]
  | true =>
    have rest' := rest
    simp only [hc,ite_true] at rest'
    obtain ⟨roots,thread,receipts,rules⟩ := rest'
    have entryWidth : (t.1.entry key).copied_data.deref.val.length = 165 := by rw [entry]; exact width
    have actual : ∀ e ∈ t.1.instructions, Endpoints4 pool token [] e ∧ Frames4 pool token key [] e ∧
        Nested4 pool token [] e ∧ TokenEffects50 pool token key [] e ∧ Scope4 pool token key [] e := by
      intro e he
      rw [roots] at he
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp he
      subst e
      exact (rules r hr).2
    have result := roots_accounting50 pool token key _ _ _ thread actual entryWidth
    have eqReceipts : rss.flatten = t.1.instructions.flatMap (scopedReceipts16 token []) := by
      rw [receipts,roots]
      simp only [List.flatMap_map]
      induction t.2 with
      | nil => rfl
      | cons x xs ih =>
        simpa only [List.map_cons,List.flatten_cons,List.flatMap_cons] using
          congrArg (fun ys : List Receipt1 => scopedReceipts16 token [] x.1 ++ ys) ih
    rw [eqReceipts]
    have pre := data_amount7 _ _ entry
    simpa only [Transaction21.after,hc,ite_true,ledgerValue3,pre] using result

theorem sequence_accounting50 (pool token key : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13) (obs : Observations1) (b a : PhysicalAccountState)
    (thread : Transactions13 ts b a)
    (physical : List.Forall₂ (fun t rs => PhysicalTransaction50 pool token key t rs ∧
      (t.1.committed = false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)) ts obs)
    (width : (b key).copied_data.deref.val.length = 165) :
    (a key).copied_data.deref.val.length = 165 ∧
    ledgerValue3 (b key) + sequenceSum17 (deposits16 pool token key) obs ≤
      ledgerValue3 (a key) + sequenceSum17 (debits16 pool token key) obs := by
  induction physical generalizing b a with
  | nil =>
    change b = a at thread
    subst a
    exact ⟨width,by simp [sequenceSum17]⟩
  | @cons t rs ts obs one tail ih =>
    obtain ⟨first,rest⟩ := thread
    have next := transaction_accounting50 pool token key t rs one.1 one.2 (by rw [first]; exact width)
    have later := ih _ _ rest next.1
    refine ⟨later.1,?_⟩
    have begin := congrArg (fun st => ledgerValue3 (st key)) first
    simp only [sequenceSum17,List.map_cons,List.sum_cons] at *
    omega

theorem layer2_sequence50 (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (ts : List ObservedTransaction13) (observations : Observations1)
    (before after : PhysicalAccountState)
    (width : initial.copied_data.deref.val.length = 165) (start : before key = initial)
    (thread : Transactions13 ts before after)
    (physical : List.Forall₂ (PhysicalTransactionC50 pool token key) ts observations) :
    SolvencyConclusion4 pool token key observations before after := by
  have evidence : List.Forall₂ (fun t rs => PhysicalTransaction50 pool token key t rs ∧
      (t.1.committed = false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)) ts observations :=
    physical.imp (fun _ _ h => ⟨h.1,h.2.1⟩)
  have startWidth : (before key).copied_data.deref.val.length = 165 := by rw [start]; exact width
  have result := sequence_accounting50 pool token key ts observations before after thread evidence startWidth
  exact ⟨ledgerValue3 (before key),ledgerValue3 (after key),width_amount7 _ startWidth,
    width_amount7 _ result.1,result.2⟩

#print axioms tokenEffects50_of4
#print axioms physical50_of
#print axioms contrib_nopool50
#print axioms tree_accounting50
#print axioms sequence_accounting50
#print axioms layer2_sequence50
end AspisRefine.BorrowFix50
end
