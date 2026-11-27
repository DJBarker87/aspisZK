import AspisVaultPhysicalFreshSatisfier7
import AspisVaultPhysicalAudit7

noncomputable section
namespace AspisRefine.BorrowFix7Real
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7 AspisRefine.BorrowFix7Proof
open AspisRefine.BorrowFix7Fresh
attribute [local instance] Classical.propDecidable

theorem verifier_transfer_physical7 (n : U8) (pool token src mint dst authority key : solana_pubkey.Pubkey)
    (outer inner : Slice solana_account_info.AccountInfo)
    (verifier : solana_pubkey.Pubkey) (vt : verifier ≠ token) (vp : verifier ≠ pool)
    (vInfos : Slice solana_account_info.AccountInfo)
    (different : pool ≠ token) (b a : PhysicalAccountState)
    (domain : NonNative3 token (b key))
    (width : (a key).copied_data.deref.val.length = 165)
    (effect : RawEffect3 (.transfer src dst n.val) key (b key) (a key)) :
    let root := wrap7 outer pool b a (.seq (call7 vInfos verifier b b (.atom b b))
      (transferCallN7 n inner token src mint dst authority b a))
    PhysicalTransaction pool token key (committed6 root)
      [scopedReceipts16 token [] root] := by
  dsimp only
  have decode (anc : List solana_pubkey.Pubkey) :
      instructionOp3 (transferN7 n token src mint dst authority,anc) = some (.transfer src dst n.val) :=
    transferN_decodes7 n token src mint dst authority _
  refine ⟨⟨rfl,rfl,?_,rfl,?_⟩,?_,?_⟩
  · exact .cons _ _ _ _ rfl (.nil _)
  · intro r hr
    simp only [committed6,List.mem_singleton] at hr
    subst r
    refine ⟨rfl,?_,?_,?_,?_,?_⟩
    · simp [Endpoints4,wrap7,call7,transferCallN7,plainIx6,different,Execution21.pre,Execution21.post,vt,vp]
    · simp [Frames4,wrap7,call7,transferCallN7,plainIx6,transferN7,transferOne2,different,vt,vp]
    · simp [Nested4,wrap7,call7,transferCallN7,plainIx6,transferN7,transferOne2,different,Ne.symm different,vt,vp]
    · simp only [TokenEffects4,wrap7,call7,plainIx6,transferCallN7]
      refine ⟨?_,fun _ _ _ => ⟨⟨fun h => False.elim (vt h),fun _ _ _ => True.intro⟩,
        ⟨fun _ _ => ⟨domain,width,_,decode _,effect⟩,fun _ h _ => False.elim (h rfl)⟩⟩⟩
      intro h; exact False.elim (different h)
    · simp only [Scope4,wrap7,call7,plainIx6,transferCallN7]
      refine ⟨?_,fun _ _ _ => ⟨⟨fun h => False.elim (vt h),fun _ _ _ => True.intro⟩,
        ⟨?_,fun _ h _ => False.elim (h rfl)⟩⟩⟩
      · intro h; exact False.elim (different h)
      · intro _ _ op decoded
        have same := Option.some.inj ((decode _).symm.trans decoded)
        subst op
        exact ⟨fun _ => Or.inl ⟨src,dst,n.val,rfl⟩,fun h => False.elim (h (by simp))⟩
  · simp [committed6]
  · intro _ e he
    simp only [committed6,List.mem_singleton] at he
    subst e
    exact ⟨rfl,⟨rfl,True.intro⟩,rfl,True.intro⟩

/-- A separate verifier program key, distinct from the seven existing keys. -/
def firstSeven7 (ks : Fin 12 → solana_pubkey.Pubkey) : Fin 7 → solana_pubkey.Pubkey :=
  fun i => ks ⟨i.val,by omega⟩
def firstNine7 (infos : Fin 10 → Slice solana_account_info.AccountInfo) :
    Fin 9 → Slice solana_account_info.AccountInfo := fun i => infos ⟨i.val,by omega⟩

theorem first_seven_injective7 (ks : Fin 12 → solana_pubkey.Pubkey) (h : Function.Injective ks) :
    Function.Injective (firstSeven7 ks) := by
  intro i j eq
  exact Fin.ext (congrArg (fun x : Fin 12 => x.val) (h eq))

def realRoots7 (ks : Fin 12 → solana_pubkey.Pubkey)
    (infos : Fin 10 → Slice solana_account_info.AccountInfo) (i : Fin 3) : Execution21 :=
  let k := firstSeven7 ks
  let f := firstNine7 infos
  let src := if i.val = 0 then ks 3 else ks 2
  let dst := if i.val = 0 then ks 2 else ks 4
  let authority := if i.val = 0 then ks 10 else ks 9
  let n := if i.val = 0 then 3#u8 else 1#u8
  let b := freshStates7 k ⟨i.val,by omega⟩
  let a := freshStates7 k ⟨i.val+1,by omega⟩
  let tokenCall := transferCallN7 n (infos ⟨2*i.val+1,by omega⟩) (ks 1) src (ks 8) dst authority b a
  wrap7 (infos ⟨2*i.val,by omega⟩) (ks 0) b a
    (if i.val = 1 then .seq (call7 (infos 9) (ks 7) b b (.atom b b)) tokenCall else tokenCall)

def realTransactions7 (ks : Fin 12 → solana_pubkey.Pubkey)
    (infos : Fin 10 → Slice solana_account_info.AccountInfo) : List ObservedTransaction13 :=
  let k := firstSeven7 ks
  let f := firstNine7 infos
  [committed6 (realRoots7 ks infos 0),committed6 (realRoots7 ks infos 1),
    committed6 (realRoots7 ks infos 2),freshFailure7 k f,committed6 (freshQuiet7 k f)]

def realObservations7 (ks : Fin 12 → solana_pubkey.Pubkey)
    (infos : Fin 10 → Slice solana_account_info.AccountInfo) : Observations1 :=
  [[scopedReceipts16 (ks 1) [] (realRoots7 ks infos 0)],
   [scopedReceipts16 (ks 1) [] (realRoots7 ks infos 1)],
   [scopedReceipts16 (ks 1) [] (realRoots7 ks infos 2)],[],[[]]]

theorem real_roots_physical7 (ks : Fin 12 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (infos : Fin 10 → Slice solana_account_info.AccountInfo) (i : Fin 3) :
    PhysicalTransaction (ks 0) (ks 1) (ks 2) (committed6 (realRoots7 ks infos i))
      [scopedReceipts16 (ks 1) [] (realRoots7 ks infos i)] := by
  have distinct (i j : Fin 12) (ne : i ≠ j) : ks i ≠ ks j := fun eq => ne (h eq)
  have kh := first_seven_injective7 ks h
  have state := stage_vault7 (firstSeven7 ks) kh
  fin_cases i <;> unfold realRoots7 <;> dsimp only
  · apply transferN_physical7
    · exact distinct 0 1 (by decide)
    · change NonNative3 (ks 1) (stage7 (firstSeven7 ks) 0#u8 3#u8 0#u8 2#u64 (firstSeven7 ks 2))
      rw [state]; exact (token_byte_amount3 _ _ _).1
    · change (stage7 (firstSeven7 ks) 3#u8 0#u8 0#u8 2#u64 (firstSeven7 ks 2)).copied_data.deref.val.length = 165
      rw [state]; exact (token_byte_amount3 _ _ _).1.2.1
    · change RawEffect3 (.transfer (ks 3) (ks 2) 3) (ks 2)
        (stage7 (firstSeven7 ks) 0#u8 3#u8 0#u8 2#u64 (firstSeven7 ks 2))
        (stage7 (firstSeven7 ks) 3#u8 0#u8 0#u8 2#u64 (firstSeven7 ks 2))
      rw [state,state]
      apply byte_transferN7 (3#u8) _ _ _ _ (distinct 3 2 (by decide))
      · simp [movement3,firstSeven7,distinct 3 2 (by decide),distinct 2 3 (by decide)]
      · simp [movement3,firstSeven7,distinct 3 2 (by decide),distinct 2 3 (by decide)]
  · apply verifier_transfer_physical7
    · exact distinct 7 1 (by decide)
    · exact distinct 7 0 (by decide)
    · exact distinct 0 1 (by decide)
    · change NonNative3 (ks 1) (stage7 (firstSeven7 ks) 3#u8 0#u8 0#u8 2#u64 (firstSeven7 ks 2))
      rw [state]; exact (token_byte_amount3 _ _ _).1
    · change (stage7 (firstSeven7 ks) 2#u8 0#u8 1#u8 2#u64 (firstSeven7 ks 2)).copied_data.deref.val.length = 165
      rw [state]; exact (token_byte_amount3 _ _ _).1.2.1
    · change RawEffect3 (.transfer (ks 2) (ks 4) 1) (ks 2)
        (stage7 (firstSeven7 ks) 3#u8 0#u8 0#u8 2#u64 (firstSeven7 ks 2))
        (stage7 (firstSeven7 ks) 2#u8 0#u8 1#u8 2#u64 (firstSeven7 ks 2))
      rw [state,state]
      apply byte_transferN7 (1#u8) _ _ _ _ (distinct 2 4 (by decide))
      · simp [movement3,firstSeven7,distinct 2 4 (by decide),distinct 4 2 (by decide)]
      · simp [movement3,firstSeven7,distinct 2 4 (by decide),distinct 4 2 (by decide)]
  · apply transferN_physical7
    · exact distinct 0 1 (by decide)
    · change NonNative3 (ks 1) (stage7 (firstSeven7 ks) 2#u8 0#u8 1#u8 2#u64 (firstSeven7 ks 2))
      rw [state]; exact (token_byte_amount3 _ _ _).1
    · change (stage7 (firstSeven7 ks) 1#u8 0#u8 2#u8 2#u64 (firstSeven7 ks 2)).copied_data.deref.val.length = 165
      rw [state]; exact (token_byte_amount3 _ _ _).1.2.1
    · change RawEffect3 (.transfer (ks 2) (ks 4) 1) (ks 2)
        (stage7 (firstSeven7 ks) 2#u8 0#u8 1#u8 2#u64 (firstSeven7 ks 2))
        (stage7 (firstSeven7 ks) 1#u8 0#u8 2#u8 2#u64 (firstSeven7 ks 2))
      rw [state,state]
      apply byte_transferN7 (1#u8) _ _ _ _ (distinct 2 4 (by decide))
      · simp [movement3,firstSeven7,distinct 2 4 (by decide),distinct 4 2 (by decide)]
      · simp [movement3,firstSeven7,distinct 2 4 (by decide),distinct 4 2 (by decide)]

theorem real_joint_premises7 (ks : Fin 12 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (infos : Fin 10 → Slice solana_account_info.AccountInfo) :
    let k := firstSeven7 ks
    (freshStates7 k 0 (ks 2)).copied_data.deref.val.length = 165 ∧
    Transactions13 (realTransactions7 ks infos) (freshStates7 k 0) (freshStates7 k 4) ∧
    List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
      (realTransactions7 ks infos) (realObservations7 ks infos) := by
  dsimp only
  have kh := first_seven_injective7 ks h
  have all := fresh_joint_premises7 (firstSeven7 ks) kh (firstNine7 infos)
  have tail : List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
      [freshFailure7 (firstSeven7 ks) (firstNine7 infos),committed6 (freshQuiet7 (firstSeven7 ks) (firstNine7 infos))]
      [[],[[]]] := by
    cases all.2.2.1 with | cons _ t => cases t with | cons _ t => cases t with | cons _ t => exact t
  refine ⟨all.1,?_,?_⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact .cons (real_roots_physical7 ks h infos 0) (.cons (real_roots_physical7 ks h infos 1)
      (.cons (real_roots_physical7 ks h infos 2) tail))

def twelveArrays7 (i : Fin 12) : Array U8 32#usize :=
  Array.make 32#usize (List.replicate 32 (U8.ofNatCore i.val (by have := i.isLt; change i.val < 256; omega)))

theorem twelve_arrays_distinct7 : Function.Injective twelveArrays7 := by
  intro i j h
  have heads := congrArg (fun a : Array U8 32#usize => a.val.head?) h
  simp only [twelveArrays7,Array.make,Array.from_val,List.head?_replicate,Nat.reduceEqDiff,ite_false,
    Option.some.injEq] at heads
  exact Fin.ext (congrArg (fun x : U8 => x.val) heads)

/-- Final B: verifier CPI included; the ONLY external Prop hypothesis is SDK
key bytes. Ten actual call-node slices are supplied universally without tests. -/
theorem real_satisfier7 (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    ∃ ks : Fin 12 → solana_pubkey.Pubkey, Function.Injective ks ∧
      ∀ infos : Fin 10 → Slice solana_account_info.AccountInfo,
      (freshStates7 (firstSeven7 ks) 0 (ks 2)).copied_data.deref.val.length = 165 ∧
      Transactions13 (realTransactions7 ks infos) (freshStates7 (firstSeven7 ks) 0) (freshStates7 (firstSeven7 ks) 4) ∧
      List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
        (realTransactions7 ks infos) (realObservations7 ks infos) := by
  obtain ⟨ks,h,_⟩ := keys_of_arrays6 twelveArrays7 twelve_arrays_distinct7 sdk
  exact ⟨ks,h,real_joint_premises7 ks h⟩

theorem real_conclusion7 (ks : Fin 12 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (infos : Fin 10 → Slice solana_account_info.AccountInfo) :
    SolvencyConclusion4 (ks 0) (ks 1) (ks 2) (realObservations7 ks infos)
      (freshStates7 (firstSeven7 ks) 0) (freshStates7 (firstSeven7 ks) 4) := by
  have all := real_joint_premises7 ks h infos
  exact layer2_proved7 (ks 0) (ks 1) (ks 2) (freshStates7 (firstSeven7 ks) 0 (ks 2))
    (realTransactions7 ks infos) (realObservations7 ks infos) _ _ all.1 rfl all.2.1 all.2.2

theorem real_totals7 (ks : Fin 12 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (infos : Fin 10 → Slice solana_account_info.AccountInfo) :
    sequenceSum17 (deposits16 (ks 0) (ks 1) (ks 2)) (realObservations7 ks infos) = 3 ∧
    sequenceSum17 (debits16 (ks 0) (ks 1) (ks 2)) (realObservations7 ks infos) = 2 := by
  have ne (i j : Fin 12) (diff : i ≠ j) : ks i ≠ ks j := fun eq => diff (h eq)
  have prog (n : U8) (src mint dst auth : solana_pubkey.Pubkey) :
      (transferN7 n (ks 1) src mint dst auth).program_id = ks 1 := rfl
  have contribution (n : U8) (src mint dst auth : solana_pubkey.Pubkey) :
      contribution4 (ks 0) (ks 1) (ks 2) (transferN7 n (ks 1) src mint dst auth,[ks 0]) =
      (if src = dst then (0,0,0) else (if dst = ks 2 then n.val else 0,if src = ks 2 then n.val else 0,0)) := by
    unfold contribution4 decodedFlow4
    rw [transferN_decodes7]
    simp [prog]
  simp [sequenceSum17,realObservations7,realRoots7,wrap7,call7,transferCallN7,plainIx6,scopedReceipts16,
    deposits16,debits16,contribution,prog,
    ne 0 1 (by decide),ne 7 1 (by decide),ne 3 2 (by decide),ne 2 4 (by decide),ne 4 2 (by decide)]

set_option pp.fullNames true

#check @verifier_transfer_physical7
#print axioms verifier_transfer_physical7

#check @first_seven_injective7
#print axioms first_seven_injective7

#check @real_roots_physical7
#print axioms real_roots_physical7

#check @real_joint_premises7
#print axioms real_joint_premises7

#check @twelve_arrays_distinct7
#print axioms twelve_arrays_distinct7

#check @real_satisfier7
#print axioms real_satisfier7

#check @real_conclusion7
#print axioms real_conclusion7

#check @real_totals7
#print axioms real_totals7
end AspisRefine.BorrowFix7Real
end
