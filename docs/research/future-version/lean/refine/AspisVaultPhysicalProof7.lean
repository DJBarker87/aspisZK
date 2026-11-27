import AspisVaultPhysicalCorrected6

/-! Layer 2 arithmetic only. No environment-dependent interpretation appears.
AllCallsSucceeded and RootSuccess are unnecessary for the amount inequality;
they remain in the corrected statement as real-execution restrictions. -/
noncomputable section
namespace AspisRefine.BorrowFix7Proof
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected
attribute [local instance] Classical.propDecidable

theorem data_amount7 (b a : account_write.AccountCopyV1)
    (h : a.copied_data = b.copied_data) : vaultAmount1 a = vaultAmount1 b := by
  simp only [vaultAmount1,h]

theorem width_amount7 (a : account_write.AccountCopyV1)
    (h : a.copied_data.deref.val.length = 165) :
    vaultAmount1 a = some (ledgerValue3 a) := by
  simp [vaultAmount1,ledgerValue3,h]

/-- Token one-occurrence arithmetic, by application of the old physical lemmas. -/
theorem token_ledger7 (pool token key : solana_pubkey.Pubkey) (r : Receipt1)
    (op : AmountOp3) (b a : account_write.AccountCopyV1)
    (program : r.1.program_id = token) (decoded : instructionOp3 r = some op)
    (effect : RawEffect3 op key b a)
    (scope : (pool ∈ r.2 → (∃ src dst n, op = .transfer src dst n) ∨ op = .unchanged) ∧
      (pool ∉ r.2 → (movement3 key op).2 = 0)) :
    ledgerValue3 a + (contribution4 pool token key r).2.1 =
      ledgerValue3 b + (contribution4 pool token key r).1 + (contribution4 pool token key r).2.2 := by
  by_cases hp : pool ∈ r.2
  · obtain ⟨eqn,zero,_⟩ := pool_ledger16 pool token key r op b a program hp decoded (scope.1 hp) effect
    omega
  · obtain ⟨eqn,d,w,_⟩ := unsigned_ledger16 pool token key r op b a program hp decoded effect (scope.2 hp)
    omega

/-- Induction on the physical effective tree. Failed calls use their effective
pre-state; nested successful Pool scopes contradict Nested4. Token scopes are
summarized once, so their implementation bodies are deliberately not unfolded. -/
theorem tree_accounting7 (pool token key : solana_pubkey.Pubkey) (e : Execution21)
    (anc : List solana_pubkey.Pubkey)
    (endpoints : Endpoints4 pool token anc e) (frames : Frames4 pool token key anc e)
    (nested : Nested4 pool token anc e) (effects : TokenEffects4 pool token key anc e)
    (scope : Scope4 pool token key anc e)
    (width : (e.pre key).copied_data.deref.val.length = 165) :
    (e.post key).copied_data.deref.val.length = 165 ∧
    ledgerValue3 (e.post key) + debits16 pool token key (scopedReceipts16 token anc e) =
      ledgerValue3 (e.pre key) + deposits16 pool token key (scopedReceipts16 token anc e) +
        credits16 pool token key (scopedReceipts16 token anc e) := by
  induction e generalizing anc with
  | atom b a =>
    refine ⟨?_,?_⟩
    · change (a key).copied_data.deref.val.length = 165
      rw [frames]; exact width
    · simp only [Execution21.pre,Execution21.post,scopedReceipts16,debits16,deposits16,
        credits16,List.map_nil,List.sum_nil,Nat.add_zero,ledgerValue3]
      rw [data_amount7 _ _ frames]
  | seq a b ia ib =>
    obtain ⟨link,ea,eb⟩ := endpoints
    have first := ia anc ea frames.1 nested.1 effects.1 scope.1 width
    have nextWidth : (b.pre key).copied_data.deref.val.length = 165 := by rw [← link]; exact first.1
    have last := ib anc eb frames.2 nested.2 effects.2 scope.2 nextWidth
    refine ⟨last.1,?_⟩
    have amounts := congrArg (fun st => ledgerValue3 (st key)) link
    simp only [Execution21.pre,Execution21.post,scopedReceipts16,debits16,deposits16,credits16,
      List.map_append,List.sum_append] at *
    omega
  | call ix infos signers b a success body ih =>
    cases success with
    | false =>
      exact ⟨width,by simp [Execution21.pre,Execution21.post,scopedReceipts16,debits16,deposits16,credits16]⟩
    | true =>
      by_cases tok : ix.program_id = token
      · obtain ⟨domain,outWidth,op,decoded,effect⟩ := effects.1 tok rfl
        have eqn := token_ledger7 pool token key (ix,anc) op (b key) (a key) tok decoded effect
          (scope.1 tok rfl op decoded)
        exact ⟨outWidth,by simpa [Execution21.pre,Execution21.post,scopedReceipts16,tok,
          debits16,deposits16,credits16] using eqn⟩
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

/-- Ordered physical instruction thread, with no source callbacks. -/
theorem roots_accounting7 (pool token key : solana_pubkey.Pubkey)
    (es : List Execution21) (b a : PhysicalAccountState) (thread : Thread21 es b a)
    (physical : ∀ e ∈ es, Endpoints4 pool token [] e ∧ Frames4 pool token key [] e ∧
      Nested4 pool token [] e ∧ TokenEffects4 pool token key [] e ∧ Scope4 pool token key [] e)
    (width : (b key).copied_data.deref.val.length = 165) :
    (a key).copied_data.deref.val.length = 165 ∧
    ledgerValue3 (a key) + debits16 pool token key (es.flatMap (scopedReceipts16 token [])) =
      ledgerValue3 (b key) + deposits16 pool token key (es.flatMap (scopedReceipts16 token [])) +
        credits16 pool token key (es.flatMap (scopedReceipts16 token [])) := by
  induction thread with
  | nil b => exact ⟨width,by simp [debits16,deposits16,credits16]⟩
  | cons e es b a link rest ih =>
    obtain ⟨ep,fr,ne,ef,sc⟩ := physical e List.mem_cons_self
    have one := tree_accounting7 pool token key e [] ep fr ne ef sc (by rw [link]; exact width)
    have later := ih (fun x hx => physical x (List.mem_cons_of_mem _ hx)) one.1
    refine ⟨later.1,?_⟩
    have begin := congrArg (fun st => ledgerValue3 (st key)) link
    simp only [List.flatMap_cons,debits16,deposits16,credits16,List.map_append,List.sum_append] at *
    omega

/-- A failed transaction's data frame is sufficient; fees remain visible in
other fields. The committed call-success clause is not needed for accounting. -/
theorem transaction_accounting7 (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (physical : PhysicalTransaction4 pool token key t rss)
    (rollback : t.1.committed = false →
      (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)
    (width : (t.1.before key).copied_data.deref.val.length = 165) :
    (t.1.after key).copied_data.deref.val.length = 165 ∧
    ledgerValue3 (t.1.after key) + debits16 pool token key rss.flatten =
      ledgerValue3 (t.1.before key) + deposits16 pool token key rss.flatten + credits16 pool token key rss.flatten := by
  obtain ⟨entry,rest⟩ := physical
  cases hc : t.1.committed with
  | false =>
    have rs : rss = [] := by simpa only [hc,Bool.false_eq_true,if_false] using rest
    have data := rollback hc
    subst rss
    refine ⟨?_,?_⟩
    · simpa only [Transaction21.after,hc,Bool.false_eq_true,ite_false,data] using width
    · simp only [Transaction21.after,hc,Bool.false_eq_true,ite_false,List.flatten_nil,debits16,deposits16,
        credits16,List.map_nil,List.sum_nil,Nat.add_zero,ledgerValue3]
      rw [data_amount7 _ _ data]
  | true =>
    have rest' := rest
    simp only [hc,ite_true] at rest'
    obtain ⟨roots,thread,receipts,rules⟩ := rest'
    have entryWidth : (t.1.entry key).copied_data.deref.val.length = 165 := by rw [entry]; exact width
    have actual : ∀ e ∈ t.1.instructions, Endpoints4 pool token [] e ∧ Frames4 pool token key [] e ∧
        Nested4 pool token [] e ∧ TokenEffects4 pool token key [] e ∧ Scope4 pool token key [] e := by
      intro e he
      rw [roots] at he
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp he
      subst e
      exact (rules r hr).2
    have result := roots_accounting7 pool token key _ _ _ thread actual entryWidth
    have eqReceipts : rss.flatten = t.1.instructions.flatMap (scopedReceipts16 token []) := by
      rw [receipts,roots]
      simp only [List.flatMap_map,Function.comp_def]
      induction t.2 with
      | nil => rfl
      | cons x xs ih =>
        simpa only [List.map_cons,List.flatten_cons,List.flatMap_cons] using
          congrArg (fun ys : List Receipt1 => scopedReceipts16 token [] x.1 ++ ys) ih
    rw [eqReceipts]
    have pre := data_amount7 _ _ entry
    simpa only [Transaction21.after,hc,ite_true,ledgerValue3,pre] using result

/-- General sequence induction with rollback data only. This also proves that
AllCallsSucceeded admits no single-premise conclusion violator. -/
theorem sequence_accounting7 (pool token key : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13) (obs : Observations1) (b a : PhysicalAccountState)
    (thread : Transactions13 ts b a)
    (physical : List.Forall₂ (fun t rs => PhysicalTransaction4 pool token key t rs ∧
      (t.1.committed = false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)) ts obs)
    (width : (b key).copied_data.deref.val.length = 165) :
    (a key).copied_data.deref.val.length = 165 ∧
    ledgerValue3 (a key) + sequenceSum17 (debits16 pool token key) obs =
      ledgerValue3 (b key) + sequenceSum17 (deposits16 pool token key) obs +
        sequenceSum17 (credits16 pool token key) obs := by
  induction physical generalizing b a with
  | nil =>
    change b = a at thread
    subst a
    exact ⟨width,by simp [sequenceSum17]⟩
  | @cons t rs ts obs one tail ih =>
    obtain ⟨first,rest⟩ := thread
    have next := transaction_accounting7 pool token key t rs one.1 one.2 (by rw [first]; exact width)
    have later := ih _ _ rest next.1
    refine ⟨later.1,?_⟩
    have begin := congrArg (fun st => ledgerValue3 (st key)) first
    simp only [sequenceSum17,List.map_cons,List.sum_cons] at *
    omega

/-- Corrected BorrowFix6Corrected statement, with exactly its original binders. -/
theorem layer2_proved7 : Layer2Statement := by
  intro pool token key initial ts obs b a width init thread physical
  have evidence : List.Forall₂ (fun t rs => PhysicalTransaction4 pool token key t rs ∧
      (t.1.committed = false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)) ts obs :=
    physical.imp (fun _ _ h => ⟨h.1,h.2.1⟩)
  have startWidth : (b key).copied_data.deref.val.length = 165 := by rw [init]; exact width
  have result := sequence_accounting7 pool token key ts obs b a thread evidence startWidth
  exact ⟨ledgerValue3 (b key),ledgerValue3 (a key),width_amount7 _ startWidth,
    width_amount7 _ result.1,by omega⟩

#print axioms token_ledger7
#print axioms tree_accounting7
#print axioms transaction_accounting7
#print axioms sequence_accounting7
#print axioms layer2_proved7
end AspisRefine.BorrowFix7Proof
end
