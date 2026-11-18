import AspisVaultPhysicalFlowTeeth7

noncomputable section
namespace AspisRefine.BorrowFix7Teeth
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7 AspisRefine.BorrowFix7Proof
attribute [local instance] Classical.propDecidable

theorem root_except_of_full7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey)
    (root : Execution21) (rs : List (List Receipt1))
    (h : PhysicalTransaction pool token key (committed6 root) rs) : rootExcept7 dropped pool token key root := by
  obtain ⟨_,_,_,rules⟩ := h.1.2
  obtain ⟨su,ep,fr,ne,ef,sc⟩ := rules (root,[]) (by simp [committed6])
  exact ⟨Or.inr su,Or.inr ep,Or.inr fr,Or.inr ne,Or.inr ef,Or.inr sc⟩

/-- Exact effect of the one-unit fixture, with arbitrary account slices. -/
theorem outgoing_full7 (pool token key mint dst authority : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (kd : key ≠ dst)
    (outer inner : Slice solana_account_info.AccountInfo) :
    let b := state5 token 1#u8
    let a := state5 token 0#u8
    let root := wrap7 outer pool b a (transfer7 inner token key mint dst authority b a)
    PhysicalTransaction pool token key (committed6 root) [scopedReceipts16 token [] root] := by
  dsimp only
  apply transfer_physical7
  · exact pt
  · exact (token_byte_amount3 _ _ _).1
  · exact (token_byte_amount3 _ _ _).1.2.1
  · apply byte_transfer6 _ _ _ _ kd
    · simp [movement3,kd,Ne.symm kd]
    · simp [movement3,kd,Ne.symm kd]

/-- Withdrawing one unit but omitting its receipt violates only receipt equality. -/
theorem tooth_receipts7 (pool token key mint dst authority : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (kd : key ≠ dst)
    (outer inner : Slice solana_account_info.AccountInfo) : Tooth7 .receipts pool token key := by
  let b := state5 token 1#u8
  let a := state5 token 0#u8
  let root := wrap7 outer pool b a (transfer7 inner token key mint dst authority b a)
  have full := outgoing_full7 pool token key mint dst authority pt kd outer inner
  refine ⟨root.pre key,[committed6 root],[[[]]],root.pre,root.post,?_,?_⟩
  · exact single_premises7 .receipts pool token key root [[]] (token_byte_amount3 _ _ _).1.2.1
      (root_except_of_full7 .receipts pool token key root _ full) (Or.inl rfl)
      (Or.inr ⟨rfl,rfl,True.intro⟩)
  · exact zero_root_bad7 pool token key _ _ (amount5 token 1#u8) (amount5 token 0#u8)

/-- A fake deposit observation with no transaction violates only the positional
matching premise; roots/data/amounts inside the fake observation are immaterial. -/
theorem tooth_positional7 (pool token key mint src authority : solana_pubkey.Pubkey)
    (sk : src ≠ key) : Tooth7 .positional pool token key := by
  let r : Receipt1 := (transferOne2 token src mint key authority,[pool])
  let b := state5 token 1#u8
  refine ⟨b key,[],[[[r]]],b,b,?_,?_⟩
  · exact ⟨Or.inr (token_byte_amount3 _ _ _).1.2.1,Or.inr rfl,Or.inr rfl,Or.inl rfl⟩
  · apply numeric_bad7 pool token key [[[r]]] b b 1 1 1 0
    · exact amount5 token 1#u8
    · exact amount5 token 1#u8
    · simp [r,sequenceSum17,deposits16,transfer_contribution7,sk,Ne.symm sk]
    · simp [r,sequenceSum17,debits16,transfer_contribution7,sk,Ne.symm sk]
    · omega

/-- The observed root is a genuine one-unit deposit, but the transaction has
no instructions and stays at the before state: only root-list identity fails. -/
theorem tooth_roots7 (pool token key mint src authority : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (sk : src ≠ key)
    (outer inner : Slice solana_account_info.AccountInfo) : Tooth7 .roots pool token key := by
  let b := state5 token 1#u8
  let a := state5 token 2#u8
  let root := wrap7 outer pool b a (transfer7 inner token src mint key authority b a)
  let t : ObservedTransaction13 := (⟨[],b,b,b,b,true⟩,[(root,[])])
  let rs := [scopedReceipts16 token [] root]
  have full : PhysicalTransaction pool token key (committed6 root) rs := by
    apply transfer_physical7
    · exact pt
    · exact (token_byte_amount3 _ _ _).1
    · exact (token_byte_amount3 _ _ _).1.2.1
    · apply byte_transfer6 _ _ _ _ sk
      · simp [movement3,sk,Ne.symm sk]
      · simp [movement3,sk,Ne.symm sk]
  have rules := root_except_of_full7 .roots pool token key root rs full
  refine ⟨b key,[t],[rs],b,b,?_,?_⟩
  · refine ⟨Or.inr (token_byte_amount3 _ _ _).1.2.1,Or.inr rfl,Or.inr ⟨rfl,rfl⟩,Or.inr (.cons ?_ .nil)⟩
    refine ⟨Or.inr rfl,?_,Or.inr (by simp [t]),Or.inr (by simp [t])⟩
    refine ⟨Or.inl rfl,Or.inr (.nil b),Or.inr rfl,?_⟩
    intro r hr; simp only [t,List.mem_singleton] at hr; subst r; exact rules
  · have prog : (transferOne2 token src mint key authority).program_id = token := rfl
    apply numeric_bad7 pool token key [rs] b b 1 1 1 0
    · exact amount5 token 1#u8
    · exact amount5 token 1#u8
    · simp [rs,root,wrap7,call7,transfer7,plainIx6,scopedReceipts16,pt,prog,
        sequenceSum17,deposits16,transfer_contribution7,sk,Ne.symm sk]
    · simp [rs,root,wrap7,call7,transfer7,plainIx6,scopedReceipts16,pt,prog,
        sequenceSum17,debits16,transfer_contribution7,sk,Ne.symm sk]
    · omega

/-- Committed with a failed call inside: every clause except allSuccess holds.
The amount conclusion still holds, as the no-single-violator theorem requires. -/
theorem committed_failed_child7 (pool token foreign key : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (fp : foreign ≠ pool) (ft : foreign ≠ token)
    (outer inner : Slice solana_account_info.AccountInfo) :
    let s := state5 token 1#u8
    let child := call7 inner foreign s s (.atom s s) false
    let root := call7 outer pool s s child
    transactionExcept7 .allSuccess pool token key (committed6 root) [[]] ∧
    ¬ AllCallsSucceeded root ∧
    SolvencyConclusion4 pool token key [[[]]] s s := by
  dsimp only
  let s := state5 token 1#u8
  let child := call7 inner foreign s s (.atom s s) false
  let root := call7 outer pool s s child
  have rules : rootExcept7 .allSuccess pool token key root := by
    simp [root,child,call7,plainIx6,rootExcept7,retain7,Execution21.RootSuccess,
      Execution21.pre,Execution21.post,Endpoints4,Frames4,Nested4,TokenEffects4,Scope4,pt]
  have premises := single_premises7 .allSuccess pool token key root [[]]
    (token_byte_amount3 _ _ _).1.2.1 rules (Or.inr (by simp [root,child,call7,plainIx6,scopedReceipts16,pt])) (Or.inl rfl)
  refine ⟨?_,?_,1,1,amount5 token 1#u8,amount5 token 1#u8,?_⟩
  · rcases premises.2.2.2 with same | matched
    · cases same
    · cases matched with | cons one tail => exact one
  · simp [root,child,call7,AllCallsSucceeded]
  · simp [sequenceSum17,deposits16,debits16]

/-- Exactly PhysicalTransaction4, omitting RootSuccess alone. -/
def PhysicalWithoutRootSuccess7 (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  (t.1.entry key).copied_data = (t.1.before key).copied_data ∧
  if t.1.committed then
    t.1.instructions = t.2.map Prod.fst ∧
    Thread21 t.1.instructions t.1.entry t.1.tentative ∧
    rss = t.2.map (fun r => scopedReceipts16 token [] r.1) ∧
    ∀ r ∈ t.2, Endpoints4 pool token [] r.1 ∧ Frames4 pool token key [] r.1 ∧
      Nested4 pool token [] r.1 ∧ TokenEffects4 pool token key [] r.1 ∧ Scope4 pool token key [] r.1
  else rss = []

theorem transaction_no_root_success7 (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (physical : PhysicalWithoutRootSuccess7 pool token key t rss)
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
      exact rules r hr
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
theorem sequence_no_root_success7 (pool token key : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13) (obs : Observations1) (b a : PhysicalAccountState)
    (thread : Transactions13 ts b a)
    (physical : List.Forall₂ (fun t rs => PhysicalWithoutRootSuccess7 pool token key t rs ∧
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
    have next := transaction_no_root_success7 pool token key t rs one.1 one.2 (by rw [first]; exact width)
    have later := ih _ _ rest next.1
    refine ⟨later.1,?_⟩
    have begin := congrArg (fun st => ledgerValue3 (st key)) first
    simp only [sequenceSum17,List.map_cons,List.sum_cons] at *
    omega

/-- RootSuccess has no single-premise solvency violator. -/
theorem no_single_rootSuccess7 (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (obs : Observations1) (b a : PhysicalAccountState)
    (width : initial.copied_data.deref.val.length = 165) (image : b key = initial)
    (thread : Transactions13 ts b a)
    (physical : List.Forall₂ (fun t rs => PhysicalWithoutRootSuccess7 pool token key t rs ∧
      (t.1.committed = false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)) ts obs) :
    SolvencyConclusion4 pool token key obs b a := by
  have start : (b key).copied_data.deref.val.length = 165 := by rw [image]; exact width
  have result := sequence_no_root_success7 pool token key ts obs b a thread physical start
  exact ⟨_,_,width_amount7 _ start,width_amount7 _ result.1,by omega⟩

#print axioms no_single_rootSuccess7
#print axioms tooth_receipts7
#print axioms tooth_positional7
#print axioms tooth_roots7
#print axioms committed_failed_child7
end AspisRefine.BorrowFix7Teeth
end
