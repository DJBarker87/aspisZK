import AspisVaultPhysicalTeeth7
import AspisVaultPhysicalFlowTeeth7

/-! Round 9 preflight. Token bodies are complete Execution21 subtrees, but
Nested4 and the four guarded predicates summarize Token calls without descent.+Keep the full-tree and summarized-tree statements visibly different. -/
noncomputable section
namespace AspisRefine.BorrowFix9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix5 AspisRefine.BorrowFix6Corrected
open AspisRefine.BorrowFix7 AspisRefine.BorrowFix7Teeth
attribute [local instance] Classical.propDecidable

/-- Literally every call in the complete tree, including Token bodies. -/
def AllPoolScopesTop9 (pool : solana_pubkey.Pubkey)
    (anc : List solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => AllPoolScopesTop9 pool anc a ∧ AllPoolScopesTop9 pool anc b
  | .call ix _ _ _ _ _ body =>
      (ix.program_id = pool → anc = []) ∧
      AllPoolScopesTop9 pool (anc ++ [ix.program_id]) body

/-- The traversal used by Endpoints4/Frames4/TokenEffects4/Scope4: Token
calls are leaves. This is weaker than AllPoolScopesTop9, not a replacement. -/
def GuardedPoolScopesTop9 (pool token : solana_pubkey.Pubkey)
    (anc : List solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => GuardedPoolScopesTop9 pool token anc a ∧ GuardedPoolScopesTop9 pool token anc b
  | .call ix _ _ _ _ _ body =>
      (ix.program_id = pool → anc = []) ∧
      (ix.program_id ≠ token → GuardedPoolScopesTop9 pool token (anc ++ [ix.program_id]) body)

/-- Precisely two operational premises: item 9 and Nested4. -/
theorem guarded_top9 (pool token : solana_pubkey.Pubkey) (e : Execution21)
    (anc : List solana_pubkey.Pubkey)
    (succeeded : AllCallsSucceeded e) (nested : Nested4 pool token anc e) :
    GuardedPoolScopesTop9 pool token anc e := by
  induction e generalizing anc with
  | atom b a => trivial
  | seq a b ia ib =>
      exact ⟨ia anc succeeded.1 nested.1, ib anc succeeded.2 nested.2⟩
  | call ix infos signers b a success body ih =>
      refine ⟨?_,fun nt => ih _ succeeded.2 (nested.2 succeeded.1 nt)⟩
      intro hp
      by_contra hn
      have rejected := nested.1 hp hn
      rw [succeeded.1] at rejected
      cases rejected

theorem committed_guarded_top9 (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1))
    (physical : PhysicalTransaction pool token key t rss)
    (committed : t.1.committed = true) :
    ∀ e ∈ t.1.instructions, GuardedPoolScopesTop9 pool token [] e := by
  intro e he
  have rest := physical.1.2
  simp only [committed,ite_true] at rest
  obtain ⟨roots,_,_,rules⟩ := rest
  have member := he
  rw [roots] at member
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp member
  subst e
  exact guarded_top9 pool token r.1 [] (physical.2.2 committed r.1 he)
    (rules r hr).2.2.2.1

/-- All physical clauses can hold while a successful nested Pool scope occurs
inside a Token body. The full-tree statement therefore does not follow. -/
theorem token_body_counterexample9
    (pool token src mint key authority : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (sk : src ≠ key)
    (outer tokenInfos inner : Slice solana_account_info.AccountInfo) :
    let b := state5 token 1#u8
    let a := state5 token 2#u8
    let child := call7 inner pool b a (.atom b a)
    let tokenCall := Execution21.call (transferOne2 token src mint key authority)
      tokenInfos [authority] b a true child
    let root := call7 outer pool b a tokenCall
    PhysicalTransaction pool token key (committed6 root)
      [scopedReceipts16 token [] root] ∧
    ¬ AllPoolScopesTop9 pool [] root := by
  dsimp only
  let b := state5 token 1#u8
  let a := state5 token 2#u8
  let child := call7 inner pool b a (.atom b a)
  let tokenCall := Execution21.call (transferOne2 token src mint key authority)
    tokenInfos [authority] b a true child
  let root := call7 outer pool b a tokenCall
  have domain : NonNative3 token (b key) := (token_byte_amount3 _ token (1#u8)).1
  have width : (a key).copied_data.deref.val.length = 165 :=
    (token_byte_amount3 _ token (2#u8)).1.2.1
  have effect : RawEffect3 (.transfer src key 1) key (b key) (a key) := by
    apply byte_transfer6 _ _ _ _ sk
    · simp [movement3,sk]
    · simp [movement3,sk]
  have decode (anc : List solana_pubkey.Pubkey) :
      instructionOp3 (transferOne2 token src mint key authority,anc) = some (.transfer src key 1) :=
    transfer_one_decodes2 token src mint key authority
  constructor
  · refine ⟨⟨rfl,rfl,.cons _ _ _ _ rfl (.nil _),rfl,?_⟩,?_,?_⟩
    · intro r hr
      simp only [committed6,List.mem_singleton] at hr
      subst r
      refine ⟨rfl,?_,?_,?_,?_,?_⟩
      · simp [call7,plainIx6,Endpoints4,pt,transferOne2,
          Execution21.pre,Execution21.post]
      · simp [call7,plainIx6,Frames4,pt,transferOne2]
      · simp [call7,plainIx6,Nested4,pt,Ne.symm pt,transferOne2]
      · change (_ → _ → _) ∧ (_ → _ → _ → _)
        refine ⟨fun hp _ => False.elim (pt hp),fun _ _ _ => ?_⟩
        change (_ → _ → _) ∧ (_ → _ → _ → _)
        exact ⟨fun _ _ => ⟨domain,width,_,decode _,effect⟩,
          fun _ hn _ => False.elim (hn rfl)⟩
      · change (_ → _ → _) ∧ (_ → _ → _ → _)
        refine ⟨fun hp _ => False.elim (pt hp),fun _ _ _ => ?_⟩
        change (_ → _ → _) ∧ (_ → _ → _ → _)
        refine ⟨?_,fun _ hn _ => False.elim (hn rfl)⟩
        intro _ _ op decoded
        have same := Option.some.inj ((decode _).symm.trans decoded)
        subst op
        exact ⟨fun _ => Or.inl ⟨src,key,1,rfl⟩,fun h => False.elim (h (by simp [plainIx6]))⟩
    · simp [committed6]
    · intro _ e he
      simp only [committed6,List.mem_singleton] at he
      subst e
      exact ⟨rfl,rfl,rfl,True.intro⟩
  · intro top
    have bad := top.2.2.1 rfl
    have lengths := congrArg List.length bad
    simp [plainIx6,transferOne2] at lengths

/-- A nonvacuous refutation of the literal full-tree claim, relative only to
the adopted argument-determined SDK byte contract providing distinct keys. -/
theorem full_tree_claim_fails9
    (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    ¬ (∀ (pool token key : solana_pubkey.Pubkey)
      (t : ObservedTransaction13) (rss : List (List Receipt1)),
      PhysicalTransaction pool token key t rss → t.1.committed = true →
      ∀ e ∈ t.1.instructions, AllPoolScopesTop9 pool [] e) := by
  obtain ⟨ks,inj,_⟩ := keys_of_arrays6 keyArrays6 key_arrays_distinct6 sdk
  have pt : ks 0 ≠ ks 1 := by
    intro h
    have bad := congrArg Fin.val (inj h)
    norm_num at bad
  have sk : ks 2 ≠ ks 4 := by
    intro h
    have bad := congrArg Fin.val (inj h)
    norm_num at bad
  have counter := token_body_counterexample9 (ks 0) (ks 1) (ks 2) (ks 3) (ks 4) (ks 5)
    pt sk emptyInfos6 emptyInfos6 emptyInfos6
  dsimp only at counter
  intro claim
  exact counter.2 (claim _ _ _ _ _ counter.1 rfl _ (by simp [committed6]))

/-- Remove only Nested4: a committed foreign root has a successful Pool child.
All other PhysicalTransaction clauses remain, including item 9. -/
theorem without_nested9 (pool token foreign key : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (fp : foreign ≠ pool) (ft : foreign ≠ token)
    (outer inner : Slice solana_account_info.AccountInfo) :
    let s := state5 token 1#u8
    let root := call7 outer foreign s s (call7 inner pool s s (.atom s s))
    transactionExcept7 .nested pool token key (committed6 root) [[]] ∧
    ¬ GuardedPoolScopesTop9 pool token [] root := by
  dsimp only
  let s := state5 token 1#u8
  let root := call7 outer foreign s s (call7 inner pool s s (.atom s s))
  have rules : rootExcept7 .nested pool token key root := by
    simp [root,call7,plainIx6,rootExcept7,retain7,Execution21.RootSuccess,
      Execution21.pre,Execution21.post,Endpoints4,Frames4,Nested4,TokenEffects4,Scope4,pt,fp,ft]
  have premises := single_premises7 .nested pool token key root [[]]
    (token_byte_amount3 _ _ _).1.2.1 rules
    (Or.inr (by simp [root,call7,plainIx6,scopedReceipts16,pt,ft]))
    (Or.inr ⟨rfl,rfl,True.intro⟩)
  constructor
  · rcases premises.2.2.2 with wrong | matched
    · cases wrong
    · cases matched with | cons one tail => exact one
  · intro h
    have bad := (h.2 ft).1 rfl
    have lengths := congrArg List.length bad
    simp at lengths

/-- Remove only item 9: a committed foreign root has a failed Pool child.
Nested4 and every other PhysicalTransaction clause remain. -/
theorem without_all_success9 (pool token foreign key : solana_pubkey.Pubkey)
    (pt : pool ≠ token) (fp : foreign ≠ pool) (ft : foreign ≠ token)
    (outer inner : Slice solana_account_info.AccountInfo) :
    let s := state5 token 1#u8
    let root := call7 outer foreign s s (call7 inner pool s s (.atom s s) false)
    transactionExcept7 .allSuccess pool token key (committed6 root) [[]] ∧
    ¬ GuardedPoolScopesTop9 pool token [] root := by
  dsimp only
  let s := state5 token 1#u8
  let root := call7 outer foreign s s (call7 inner pool s s (.atom s s) false)
  have rules : rootExcept7 .allSuccess pool token key root := by
    simp [root,call7,plainIx6,rootExcept7,retain7,Execution21.RootSuccess,
      Execution21.pre,Execution21.post,Endpoints4,Frames4,Nested4,TokenEffects4,Scope4,pt,fp,ft]
  have premises := single_premises7 .allSuccess pool token key root [[]]
    (token_byte_amount3 _ _ _).1.2.1 rules
    (Or.inr (by simp [root,call7,plainIx6,scopedReceipts16,pt,ft])) (Or.inl rfl)
  constructor
  · rcases premises.2.2.2 with wrong | matched
    · cases wrong
    · cases matched with | cons one tail => exact one
  · intro h
    have bad := (h.2 ft).1 rfl
    have lengths := congrArg List.length bad
    simp at lengths

#print axioms guarded_top9
#print axioms committed_guarded_top9
#print axioms token_body_counterexample9
#print axioms full_tree_claim_fails9
#print axioms without_nested9
#print axioms without_all_success9
end AspisRefine.BorrowFix9
end
