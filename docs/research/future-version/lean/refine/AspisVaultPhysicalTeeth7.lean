import AspisVaultPhysicalSatisfier7
import AspisVaultPhysicalProof7

noncomputable section
namespace AspisRefine.BorrowFix7Teeth
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7 AspisRefine.BorrowFix7Proof
attribute [local instance] Classical.propDecidable

/-- Omission indices refer to expanded antecedent clauses, not conclusions. -/
inductive Clause7 where
  | width | initial | thread | positional | entry | roots | rootThread | receipts
  | rootSuccess | endpoints | frames | nested | effects | scope | rollback | allSuccess
  deriving DecidableEq

def retain7 (dropped clause : Clause7) (p : Prop) : Prop := dropped = clause ∨ p

def rootExcept7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey) (e : Execution21) : Prop :=
  retain7 dropped .rootSuccess e.RootSuccess ∧
  retain7 dropped .endpoints (Endpoints4 pool token [] e) ∧
  retain7 dropped .frames (Frames4 pool token key [] e) ∧
  retain7 dropped .nested (Nested4 pool token [] e) ∧
  retain7 dropped .effects (TokenEffects4 pool token key [] e) ∧
  retain7 dropped .scope (Scope4 pool token key [] e)

def transactionExcept7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  retain7 dropped .entry ((t.1.entry key).copied_data = (t.1.before key).copied_data) ∧
  (if t.1.committed then
    retain7 dropped .roots (t.1.instructions = t.2.map Prod.fst) ∧
    retain7 dropped .rootThread (Thread21 t.1.instructions t.1.entry t.1.tentative) ∧
    retain7 dropped .receipts (rss = t.2.map (fun r => scopedReceipts16 token [] r.1)) ∧
    ∀ r ∈ t.2, rootExcept7 dropped pool token key r.1
  else retain7 dropped .receipts (rss = [])) ∧
  retain7 dropped .rollback (t.1.committed = false →
    (t.1.rolledBack key).copied_data = (t.1.before key).copied_data) ∧
  retain7 dropped .allSuccess (t.1.committed = true → ∀ e ∈ t.1.instructions, AllCallsSucceeded e)

def premisesExcept7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (obs : Observations1) (b a : PhysicalAccountState) : Prop :=
  retain7 dropped .width (initial.copied_data.deref.val.length = 165) ∧
  retain7 dropped .initial (b key = initial) ∧
  retain7 dropped .thread (Transactions13 ts b a) ∧
  retain7 dropped .positional (List.Forall₂ (transactionExcept7 dropped pool token key) ts obs)

/-- A complete conclusion violation, retaining every clause except the named
one. The proved Layer 2 theorem ensures the omitted clause cannot also hold. -/
def Tooth7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey) : Prop :=
  ∃ initial ts obs b a, premisesExcept7 dropped pool token key initial ts obs b a ∧
    ¬ SolvencyConclusion4 pool token key obs b a

/-- An empty instruction transaction, useful for boundary/frame tests. -/
def emptyTx7 (b e a : PhysicalAccountState) : ObservedTransaction13 :=
  (⟨[],b,e,a,b,true⟩,[])

theorem zero_flow_bad7 (pool token key : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
    (hb : vaultAmount1 (b key) = some 1) (ha : vaultAmount1 (a key) = some 0) :
    ¬ SolvencyConclusion4 pool token key [[]] b a := by
  rintro ⟨x,y,hx,hy,ineq⟩
  have xx := Option.some.inj (hx.symm.trans hb)
  have yy := Option.some.inj (hy.symm.trans ha)
  simp [sequenceSum17,deposits16,debits16,xx,yy] at ineq

theorem nil_bad7 (pool token key : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
    (hb : vaultAmount1 (b key) = some 1) (ha : vaultAmount1 (a key) = some 0) :
    ¬ SolvencyConclusion4 pool token key [] b a := by
  rintro ⟨x,y,hx,hy,ineq⟩
  have xx := Option.some.inj (hx.symm.trans hb)
  have yy := Option.some.inj (hy.symm.trans ha)
  simp [sequenceSum17,xx,yy] at ineq

/-- Every counterexample below quantifies over the actual call slices. -/
def down7 (infos : Slice solana_account_info.AccountInfo) (program token : solana_pubkey.Pubkey)
    (body : Execution21) : Execution21 :=
  call7 infos program (state5 token 1#u8) (state5 token 0#u8) body

theorem tooth_width7 (pool token key : solana_pubkey.Pubkey) : Tooth7 .width pool token key := by
  let blank : account_write.AccountCopyV1 := ⟨token,0#u64,⟨Slice.from [] (by simp)⟩⟩
  refine ⟨blank,[],[],(fun _ => blank),(fun _ => blank),?_,?_⟩
  · simp [premisesExcept7,retain7,Transactions13]
  · rintro ⟨x,y,hx,hy,ineq⟩
    simp [vaultAmount1,blank,alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val] at hx

theorem tooth_initial7 (pool token key : solana_pubkey.Pubkey) : Tooth7 .initial pool token key := by
  let blank : account_write.AccountCopyV1 := ⟨token,0#u64,⟨Slice.from [] (by simp)⟩⟩
  refine ⟨account5 token 1#u8,[],[],(fun _ => blank),(fun _ => blank),?_,?_⟩
  · have width : (account5 token 1#u8).copied_data.deref.val.length = 165 :=
      (token_byte_amount3 _ token (1#u8)).1.2.1
    simp [premisesExcept7,retain7,Transactions13,account5] at *
    exact width
  · rintro ⟨x,y,hx,hy,ineq⟩
    simp [vaultAmount1,blank,alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val] at hx

theorem tooth_thread7 (pool token key : solana_pubkey.Pubkey) : Tooth7 .thread pool token key := by
  refine ⟨account5 token 1#u8,[],[],state5 token 1#u8,state5 token 0#u8,?_,
    nil_bad7 pool token key _ _ (amount5 token 1#u8) (amount5 token 0#u8)⟩
  have width : (account5 token 1#u8).copied_data.deref.val.length = 165 :=
      (token_byte_amount3 _ token (1#u8)).1.2.1
  simpa [premisesExcept7,retain7,state5,account5] using width

theorem tooth_entry7 (pool token key : solana_pubkey.Pubkey) : Tooth7 .entry pool token key := by
  let b := state5 token 1#u8
  let a := state5 token 0#u8
  refine ⟨account5 token 1#u8,[emptyTx7 b a a],[[]],b,a,?_,
    zero_flow_bad7 pool token key b a (amount5 token 1#u8) (amount5 token 0#u8)⟩
  have width : (account5 token 1#u8).copied_data.deref.val.length = 165 :=
      (token_byte_amount3 _ token (1#u8)).1.2.1
  refine ⟨Or.inr width,Or.inr rfl,Or.inr ⟨rfl,rfl⟩,Or.inr (.cons ?_ .nil)⟩
  simp [transactionExcept7,retain7,emptyTx7]
  exact Thread21.nil a

theorem tooth_rootThread7 (pool token key : solana_pubkey.Pubkey) : Tooth7 .rootThread pool token key := by
  let b := state5 token 1#u8
  let a := state5 token 0#u8
  refine ⟨account5 token 1#u8,[emptyTx7 b b a],[[]],b,a,?_,
    zero_flow_bad7 pool token key b a (amount5 token 1#u8) (amount5 token 0#u8)⟩
  have width : (account5 token 1#u8).copied_data.deref.val.length = 165 :=
      (token_byte_amount3 _ token (1#u8)).1.2.1
  refine ⟨Or.inr width,Or.inr rfl,Or.inr ⟨rfl,rfl⟩,Or.inr (.cons ?_ .nil)⟩
  simp [transactionExcept7,retain7,emptyTx7]

/-- The old failed-data counterexample isolates only the corrected rollback. -/
theorem tooth_rollback7 (pool token key : solana_pubkey.Pubkey) : Tooth7 .rollback pool token key := by
  refine ⟨account5 token 1#u8,[failed5 token],[[]],state5 token 1#u8,state5 token 0#u8,?_,?_⟩
  · have width : (account5 token 1#u8).copied_data.deref.val.length = 165 :=
      (token_byte_amount3 _ token (1#u8)).1.2.1
    refine ⟨Or.inr width,Or.inr rfl,Or.inr ⟨rfl,rfl⟩,Or.inr (.cons ?_ .nil)⟩
    simp [transactionExcept7,retain7,failed5]
  · exact (failed_rollback_counterexample5 pool token key).2.2.2.2

theorem zero_root_bad7 (pool token key : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
    (hb : vaultAmount1 (b key) = some 1) (ha : vaultAmount1 (a key) = some 0) :
    ¬ SolvencyConclusion4 pool token key [[[]]] b a := by
  rintro ⟨x,y,hx,hy,ineq⟩
  have xx := Option.some.inj (hx.symm.trans hb)
  have yy := Option.some.inj (hy.symm.trans ha)
  simp [sequenceSum17,deposits16,debits16,xx,yy] at ineq

theorem root_tooth7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey)
    (root : Execution21)
    (pre : root.pre = state5 token 1#u8) (post : root.post = state5 token 0#u8)
    (rules : rootExcept7 dropped pool token key root) (success : AllCallsSucceeded root)
    (empty : scopedReceipts16 token [] root = []) : Tooth7 dropped pool token key := by
  refine ⟨account5 token 1#u8,[committed6 root],[[[]]],root.pre,root.post,?_,?_⟩
  · refine ⟨Or.inr (token_byte_amount3 _ _ _).1.2.1,Or.inr ?_,
      Or.inr ⟨rfl,rfl⟩,Or.inr (.cons ?_ .nil)⟩
    · rw [pre]; rfl
    · refine ⟨Or.inr rfl,?_,Or.inr (by simp [committed6]),Or.inr ?_⟩
      · refine ⟨Or.inr rfl,Or.inr (.cons _ _ _ _ rfl (.nil _)),Or.inr ?_,?_⟩
        · simp [committed6,empty]
        · intro r hr; simp only [committed6,List.mem_singleton] at hr; subst r; exact rules
      · intro _ e he; simp only [committed6,List.mem_singleton] at he; subst e; exact success
  · apply zero_root_bad7
    · rw [pre]; exact amount5 _ _
    · rw [post]; exact amount5 _ _

theorem tooth_endpoints7 (pool token foreign key : solana_pubkey.Pubkey)
    (np : foreign ≠ pool) (nt : foreign ≠ token)
    (infos : Slice solana_account_info.AccountInfo) : Tooth7 .endpoints pool token key := by
  let b := state5 token 1#u8
  let root := down7 infos foreign token (.atom b b)
  apply root_tooth7 .endpoints pool token key root rfl rfl
  · simp [root,down7,call7,plainIx6,rootExcept7,retain7,Endpoints4,Frames4,Nested4,
      TokenEffects4,Scope4,Execution21.RootSuccess,np,nt]
  · exact ⟨rfl,True.intro⟩
  · simp [root,down7,call7,plainIx6,scopedReceipts16,nt]

theorem tooth_frames7 (pool token foreign key : solana_pubkey.Pubkey)
    (np : foreign ≠ pool) (nt : foreign ≠ token)
    (infos : Slice solana_account_info.AccountInfo) : Tooth7 .frames pool token key := by
  let b := state5 token 1#u8
  let a := state5 token 0#u8
  let root := down7 infos foreign token (.atom b a)
  apply root_tooth7 .frames pool token key root rfl rfl
  · simp [root,down7,call7,plainIx6,rootExcept7,retain7,Endpoints4,Frames4,Nested4,
      TokenEffects4,Scope4,Execution21.RootSuccess,Execution21.pre,Execution21.post,np,nt,b,a]
  · exact ⟨rfl,True.intro⟩
  · simp [root,down7,call7,plainIx6,scopedReceipts16,nt]

/-- Successful Pool at a nested depth; only Nested4 is removed. -/
theorem tooth_nested7 (pool token foreign key : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (np : foreign ≠ pool) (nt : foreign ≠ token)
    (outer inner : Slice solana_account_info.AccountInfo) : Tooth7 .nested pool token key := by
  let b := state5 token 1#u8
  let a := state5 token 0#u8
  let child := call7 inner pool b a (.atom b a)
  let root := down7 outer foreign token child
  apply root_tooth7 .nested pool token key root rfl rfl
  · simp [root,child,down7,call7,plainIx6,rootExcept7,retain7,Endpoints4,Frames4,Nested4,
      TokenEffects4,Scope4,Execution21.RootSuccess,Execution21.pre,Execution21.post,pt,np,nt,b,a]
  · exact ⟨rfl,rfl,True.intro⟩
  · simp [root,child,down7,call7,plainIx6,scopedReceipts16,pt,nt]

/-- Physical transaction evidence implies every corresponding retained clause. -/
theorem full_implies_except7 (dropped : Clause7) (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rs : List (List Receipt1))
    (h : PhysicalTransaction pool token key t rs) : transactionExcept7 dropped pool token key t rs := by
  obtain ⟨⟨entry,rest⟩,rollback,success⟩ := h
  refine ⟨Or.inr entry,?_,Or.inr rollback,Or.inr success⟩
  cases hc : t.1.committed <;> simp only [hc,Bool.false_eq_true,ite_false,ite_true] at rest ⊢
  · exact Or.inr rest
  · obtain ⟨roots,thread,receipts,rules⟩ := rest
    refine ⟨Or.inr roots,Or.inr thread,Or.inr receipts,?_⟩
    intro r hr
    obtain ⟨su,ep,fr,ne,ef,sc⟩ := rules r hr
    exact ⟨Or.inr su,Or.inr ep,Or.inr fr,Or.inr ne,Or.inr ef,Or.inr sc⟩

/-- AllCallsSucceeded can be removed without changing the amount conclusion.
Hence no single-premise conclusion violator for this clause exists. -/
theorem no_single_allSuccess7 (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (obs : Observations1) (b a : PhysicalAccountState)
    (width : initial.copied_data.deref.val.length = 165) (image : b key = initial)
    (thread : Transactions13 ts b a)
    (physical : List.Forall₂ (fun t rs => PhysicalTransaction4 pool token key t rs ∧
      (t.1.committed = false → (t.1.rolledBack key).copied_data = (t.1.before key).copied_data)) ts obs) :
    SolvencyConclusion4 pool token key obs b a := by
  have start : (b key).copied_data.deref.val.length = 165 := by rw [image]; exact width
  have result := sequence_accounting7 pool token key ts obs b a thread physical start
  exact ⟨_,_,width_amount7 _ start,width_amount7 _ result.1,by omega⟩

#print axioms tooth_width7
#print axioms tooth_initial7
#print axioms tooth_thread7
#print axioms tooth_entry7
#print axioms tooth_rootThread7
#print axioms tooth_rollback7
#print axioms tooth_endpoints7
#print axioms tooth_frames7
#print axioms tooth_nested7
#print axioms no_single_allSuccess7
end AspisRefine.BorrowFix7Teeth
end
