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

#print axioms tooth_receipts7
#print axioms tooth_positional7
#print axioms tooth_roots7
#print axioms committed_failed_child7
end AspisRefine.BorrowFix7Teeth
end
