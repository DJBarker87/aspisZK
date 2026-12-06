import AspisVaultPhysicalSatisfier7
import AspisVaultPhysicalProof7

/-! Round 7 joint physical satisfier: AccountInfo slices are universally
quantified, never constructed. No premise reads their length or keys. -/
noncomputable section
namespace AspisRefine.BorrowFix7Fresh
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
open AspisRefine.BorrowFix6Corrected
open AspisRefine.BorrowFix7 AspisRefine.BorrowFix7Proof
attribute [local instance] Classical.propDecidable

def transferN7 (n : U8) (token src mint dst authority : solana_pubkey.Pubkey) : solana_instruction.Instruction :=
  {transferOne2 token src mint dst authority with data := ⟨Array.to_slice (Array.make 10#usize
    [12#u8,n,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8])⟩}

theorem transferN_decodes7 (n : U8) (token src mint dst authority : solana_pubkey.Pubkey)
    (anc : List solana_pubkey.Pubkey) :
    instructionOp3 (transferN7 n token src mint dst authority,anc) = some (.transfer src dst n.val) := by
  simp [instructionOp3,decodedFlow1,transferN7,transferOne2,metaKey1,Array.to_slice,Array.make,
    alloc.vec.Vec.val,littleEndian1]

def transferCallN7 (n : U8) (infos : Slice solana_account_info.AccountInfo)
    (token src mint dst authority : solana_pubkey.Pubkey) (b a : PhysicalAccountState) : Execution21 :=
  .call (transferN7 n token src mint dst authority) infos [authority] b a true (.atom b a)

theorem transferN_physical7 (n : U8) (pool token src mint dst authority key : solana_pubkey.Pubkey)
    (outer inner : Slice solana_account_info.AccountInfo)
    (different : pool ≠ token) (b a : PhysicalAccountState)
    (domain : NonNative3 token (b key))
    (width : (a key).copied_data.deref.val.length = 165)
    (effect : RawEffect3 (.transfer src dst n.val) key (b key) (a key)) :
    let root := wrap7 outer pool b a (transferCallN7 n inner token src mint dst authority b a)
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
    · simp [Endpoints4,wrap7,call7,transferCallN7,plainIx6,different,Execution21.pre,Execution21.post]
    · simp [Frames4,wrap7,call7,transferCallN7,plainIx6,transferN7,transferOne2,different]
    · simp [Nested4,wrap7,call7,transferCallN7,plainIx6,transferN7,transferOne2,different,Ne.symm different]
    · simp only [TokenEffects4,wrap7,call7,plainIx6,transferCallN7]
      refine ⟨?_,fun _ _ _ => ⟨fun _ _ => ⟨domain,width,_,decode _,effect⟩,fun _ h _ => False.elim (h rfl)⟩⟩
      intro h; exact False.elim (different h)
    · simp only [Scope4,wrap7,call7,plainIx6,transferCallN7]
      refine ⟨?_,fun _ _ _ => ⟨?_,fun _ h _ => False.elim (h rfl)⟩⟩
      · intro h; exact False.elim (different h)
      · intro _ _ op decoded
        have same := Option.some.inj ((decode _).symm.trans decoded)
        subst op
        exact ⟨fun _ => Or.inl ⟨src,dst,n.val,rfl⟩,fun h => False.elim (h (by simp))⟩
  · simp [committed6]
  · intro _ e he
    simp only [committed6,List.mem_singleton] at he
    subst e
    exact ⟨rfl,rfl,True.intro⟩

theorem byte_transferN7 (n : U8) (token src dst key : solana_pubkey.Pubkey) (distinct : src ≠ dst)
    (b a : U8) (eqn : a.val + (movement3 key (.transfer src dst n.val)).2 =
      b.val + (movement3 key (.transfer src dst n.val)).1)
    (moves : movement3 key (.transfer src dst n.val) ≠ (0,0)) :
    RawEffect3 (.transfer src dst n.val) key (account5 token b) (account5 token a) := by
  have bound (x : U8) : x.val < 2^64 := by
    have := x.hmax
    norm_num [U8.max,U8.numBits] at this ⊢
    omega
  exact ⟨b.val,amount5 token b,bound b,a.val,amount5 token a,bound a,eqn,
    fun h => False.elim (moves h)⟩

/-- Post-initialisation, deposit, shielded payment's outward transfer, withdrawal,
whole failed transaction charging its System-owned payer, then quiet foreign tx.
Distinct CPI occurrences have independently supplied AccountInfo slices. -/
def freshStates7 (ks : Fin 7 → solana_pubkey.Pubkey) (i : Fin 5) : PhysicalAccountState :=
  match i.val with
  | 0 => stage7 ks 0#u8 3#u8 0#u8 2#u64
  | 1 => stage7 ks 3#u8 0#u8 0#u8 2#u64
  | 2 => stage7 ks 2#u8 0#u8 1#u8 2#u64
  | 3 => stage7 ks 1#u8 0#u8 2#u8 2#u64
  | _ => stage7 ks 1#u8 0#u8 2#u8 1#u64

def freshRoots7 (ks : Fin 7 → solana_pubkey.Pubkey)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) (i : Fin 3) : Execution21 :=
  let src := if i.val = 0 then ks 3 else ks 2
  let dst := if i.val = 0 then ks 2 else ks 4
  wrap7 (infos ⟨2*i.val,by omega⟩) (ks 0) (freshStates7 ks ⟨i.val,by omega⟩)
    (freshStates7 ks ⟨i.val+1,by omega⟩)
    (transferCallN7 (if i.val = 0 then 3#u8 else 1#u8) (infos ⟨2*i.val+1,by omega⟩) (ks 1) src (ks 5) dst (ks 5)
      (freshStates7 ks ⟨i.val,by omega⟩) (freshStates7 ks ⟨i.val+1,by omega⟩))

def freshFailure7 (ks : Fin 7 → solana_pubkey.Pubkey)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) : ObservedTransaction13 :=
  let a := freshStates7 ks 4
  let nested := call7 (infos 7) (ks 0) a a (.atom a a) false
  let outer := call7 (infos 6) (ks 5) a a nested false
  (⟨[outer],freshStates7 ks 3,a,a,a,false⟩,[(outer,[])])

def freshQuiet7 (ks : Fin 7 → solana_pubkey.Pubkey)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) : Execution21 :=
  call7 (infos 8) (ks 5) (freshStates7 ks 4) (freshStates7 ks 4) (.atom (freshStates7 ks 4) (freshStates7 ks 4))

def freshTransactions7 (ks : Fin 7 → solana_pubkey.Pubkey)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) : List ObservedTransaction13 :=
  [committed6 (freshRoots7 ks infos 0),committed6 (freshRoots7 ks infos 1),
    committed6 (freshRoots7 ks infos 2),freshFailure7 ks infos,committed6 (freshQuiet7 ks infos)]

def freshObservations7 (ks : Fin 7 → solana_pubkey.Pubkey)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) : Observations1 :=
  [[scopedReceipts16 (ks 1) [] (freshRoots7 ks infos 0)],
   [scopedReceipts16 (ks 1) [] (freshRoots7 ks infos 1)],
   [scopedReceipts16 (ks 1) [] (freshRoots7 ks infos 2)],[],[[]]]

theorem freshRoots_physical7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) (i : Fin 3) :
    PhysicalTransaction (ks 0) (ks 1) (ks 2) (committed6 (freshRoots7 ks infos i))
      [scopedReceipts16 (ks 1) [] (freshRoots7 ks infos i)] := by
  have neq := named_distinct7 ks h
  have state (v s d : U8) (fee : U64) := stage_vault7 ks h v s d fee
  fin_cases i <;> unfold freshRoots7 <;> dsimp only
  all_goals apply transferN_physical7
  all_goals try exact neq 0 1 (by decide)
  all_goals try (dsimp only [freshStates7]; simp only [state]; exact (token_byte_amount3 _ _ _).1)
  all_goals try (dsimp only [freshStates7]; simp only [state]; exact (token_byte_amount3 _ _ _).1.2.1)
  all_goals dsimp only [freshStates7]; simp only [state]
  all_goals apply byte_transferN7
  all_goals try exact neq _ _ (by decide)
  all_goals simp [movement3,neq 3 2 (by decide),neq 2 3 (by decide),neq 2 4 (by decide),neq 4 2 (by decide)]

theorem fresh_joint_premises7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) :
    (freshStates7 ks 0 (ks 2)).copied_data.deref.val.length = 165 ∧
    Transactions13 (freshTransactions7 ks infos) (freshStates7 ks 0) (freshStates7 ks 4) ∧
    List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
      (freshTransactions7 ks infos) (freshObservations7 ks infos) ∧
    (∀ i : Fin 5, vaultAmount1 (freshStates7 ks i (ks 2)) =
      some ([0,3,2,1,1][i.val]'(by have := i.isLt; simp))) ∧
    (freshFailure7 ks infos).1.committed = false ∧
    ((freshFailure7 ks infos).1.rolledBack (ks 6)).copied_lamports.val + 1 =
      ((freshFailure7 ks infos).1.before (ks 6)).copied_lamports.val ∧
    (∀ k, k ≠ ks 6 → (freshFailure7 ks infos).1.rolledBack k = (freshFailure7 ks infos).1.before k) := by
  have state := stage_vault7 ks h
  have failed : PhysicalTransaction (ks 0) (ks 1) (ks 2) (freshFailure7 ks infos) [] := by
    have data : (freshStates7 ks 4 (ks 2)).copied_data = (freshStates7 ks 3 (ks 2)).copied_data := by
      change (stage7 ks 1#u8 0#u8 2#u8 1#u64 (ks 2)).copied_data =
        (stage7 ks 1#u8 0#u8 2#u8 2#u64 (ks 2)).copied_data
      rw [state,state]
    exact ⟨⟨data,rfl⟩,fun _ => data,by simp [freshFailure7]⟩
  refine ⟨?_,?_,?_,?_,rfl,?_,?_⟩
  · change (stage7 ks 0#u8 3#u8 0#u8 2#u64 (ks 2)).copied_data.deref.val.length = 165
    rw [state]; exact (token_byte_amount3 _ _ _).1.2.1
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact .cons (freshRoots_physical7 ks h infos 0) (.cons (freshRoots_physical7 ks h infos 1)
      (.cons (freshRoots_physical7 ks h infos 2) (.cons failed (.cons
        (quiet_physical7 _ _ _ _ _ (named_distinct7 ks h 5 0 (by decide))
          (named_distinct7 ks h 5 1 (by decide)) _) .nil))))
  · intro i; fin_cases i <;> simp only [freshStates7,state,amount5] <;> rfl
  · simp [freshFailure7,freshStates7,stage7]
  · intro k ne; simp [freshFailure7,freshStates7,stage7,ne]

theorem fresh_satisfier7 (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    ∃ ks : Fin 7 → solana_pubkey.Pubkey, Function.Injective ks ∧
      ∀ infos : Fin 9 → Slice solana_account_info.AccountInfo,
      (freshStates7 ks 0 (ks 2)).copied_data.deref.val.length = 165 ∧
      Transactions13 (freshTransactions7 ks infos) (freshStates7 ks 0) (freshStates7 ks 4) ∧
      List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
        (freshTransactions7 ks infos) (freshObservations7 ks infos) := by
  obtain ⟨ks,h⟩ := seven_keys6 sdk
  exact ⟨ks,h,fun infos => ⟨(fresh_joint_premises7 ks h infos).1,
    (fresh_joint_premises7 ks h infos).2.1,(fresh_joint_premises7 ks h infos).2.2.1⟩⟩

theorem fresh_conclusion7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) :
    SolvencyConclusion4 (ks 0) (ks 1) (ks 2) (freshObservations7 ks infos) (freshStates7 ks 0) (freshStates7 ks 4) := by
  have all := fresh_joint_premises7 ks h infos
  exact layer2_proved7 (ks 0) (ks 1) (ks 2) (freshStates7 ks 0 (ks 2))
    (freshTransactions7 ks infos) (freshObservations7 ks infos) (freshStates7 ks 0) (freshStates7 ks 4)
    all.1 rfl all.2.1 all.2.2.1

#print axioms fresh_joint_premises7
#print axioms fresh_satisfier7
#print axioms fresh_conclusion7
end AspisRefine.BorrowFix7Fresh
end
