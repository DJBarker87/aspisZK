import AspisVaultPhysicalWitnessTools6

/-! Round 7 joint physical satisfier: AccountInfo slices are universally
quantified, never constructed. No premise reads their length or keys. -/
noncomputable section
namespace AspisRefine.BorrowFix7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
open AspisRefine.BorrowFix6Corrected
attribute [local instance] Classical.propDecidable

def call7 (infos : Slice solana_account_info.AccountInfo)
    (program : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
    (body : Execution21) (success : Bool := true) : Execution21 :=
  .call (plainIx6 program) infos [] b a success body

def transfer7 (infos : Slice solana_account_info.AccountInfo)
    (token src mint dst authority : solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) : Execution21 :=
  .call (transferOne2 token src mint dst authority) infos [authority] b a true (.atom b a)

def wrap7 := call7

theorem transfer_physical7 (pool token src mint dst authority key : solana_pubkey.Pubkey)
    (outer inner : Slice solana_account_info.AccountInfo)
    (different : pool ≠ token) (b a : PhysicalAccountState)
    (domain : NonNative3 token (b key))
    (width : (a key).copied_data.deref.val.length = 165)
    (effect : RawEffect3 (.transfer src dst 1) key (b key) (a key)) :
    let root := wrap7 outer pool b a (transfer7 inner token src mint dst authority b a)
    PhysicalTransaction pool token key (committed6 root)
      [scopedReceipts16 token [] root] := by
  dsimp only
  have decode (anc : List solana_pubkey.Pubkey) :
      instructionOp3 (transferOne2 token src mint dst authority,anc) = some (.transfer src dst 1) :=
    transfer_one_decodes2 token src mint dst authority
  refine ⟨⟨rfl,rfl,?_,rfl,?_⟩,?_,?_⟩
  · exact .cons _ _ _ _ rfl (.nil _)
  · intro r hr
    simp only [committed6,List.mem_singleton] at hr
    subst r
    refine ⟨rfl,?_,?_,?_,?_,?_⟩
    · simp [Endpoints4,wrap7,call7,transfer7,plainIx6,different,Execution21.pre,Execution21.post]
    · simp [Frames4,wrap7,call7,transfer7,plainIx6,transferOne2,different]
    · simp [Nested4,wrap7,call7,transfer7,plainIx6,transferOne2,different,Ne.symm different]
    · simp only [TokenEffects4,wrap7,call7,plainIx6,transfer7]
      refine ⟨?_,fun _ _ _ => ⟨fun _ _ => ⟨domain,width,_,decode _,effect⟩,fun _ h _ => False.elim (h rfl)⟩⟩
      intro h; exact False.elim (different h)
    · simp only [Scope4,wrap7,call7,plainIx6,transfer7]
      refine ⟨?_,fun _ _ _ => ⟨?_,fun _ h _ => False.elim (h rfl)⟩⟩
      · intro h; exact False.elim (different h)
      · intro _ _ op decoded
        have same := Option.some.inj ((decode _).symm.trans decoded)
        subst op
        exact ⟨fun _ => Or.inl ⟨src,dst,1,rfl⟩,fun h => False.elim (h (by simp))⟩
  · simp [committed6]
  · intro _ e he
    simp only [committed6,List.mem_singleton] at he
    subst e
    exact ⟨rfl,rfl,True.intro⟩

theorem quiet_physical7 (pool token program key : solana_pubkey.Pubkey)
    (infos : Slice solana_account_info.AccountInfo)
    (np : program ≠ pool) (nt : program ≠ token) (s : PhysicalAccountState) :
    let root := wrap7 infos program s s (.atom s s)
    PhysicalTransaction pool token key (committed6 root) [[]] := by
  dsimp only
  refine ⟨⟨rfl,rfl,.cons _ _ _ _ rfl (.nil _),?_,?_⟩,?_,?_⟩
  · simp [committed6,wrap7,call7,scopedReceipts16,plainIx6,nt]
  · intro r hr
    simp only [committed6,List.mem_singleton] at hr
    subst r
    simp [wrap7,call7,plainIx6,Execution21.RootSuccess,Endpoints4,Frames4,Nested4,
      TokenEffects4,Scope4,nt,np,Execution21.pre,Execution21.post]
  · simp [committed6]
  · intro _ e he
    simp only [committed6,List.mem_singleton] at he
    subst e
    exact ⟨rfl,True.intro⟩


/-- Seven distinct named keys, with no external-function premise. -/
def stage7 (ks : Fin 7 → solana_pubkey.Pubkey) (v s d : U8) (fee : U64) : PhysicalAccountState :=
  fun k => if k = ks 6 then ⟨ks 5,fee,⟨Slice.from [] (by simp)⟩⟩ else
    account5 (ks 1) (if k = ks 2 then v else if k = ks 3 then s else if k = ks 4 then d else 0#u8)

/-- Post-initialisation, deposit, shielded payment's outward transfer, withdrawal,
whole failed transaction charging its System-owned payer, then quiet foreign tx.
Distinct CPI occurrences have independently supplied AccountInfo slices. -/
def states7 (ks : Fin 7 → solana_pubkey.Pubkey) (i : Fin 5) : PhysicalAccountState :=
  match i.val with
  | 0 => stage7 ks 1#u8 3#u8 0#u8 2#u64
  | 1 => stage7 ks 2#u8 2#u8 0#u8 2#u64
  | 2 => stage7 ks 1#u8 2#u8 1#u8 2#u64
  | 3 => stage7 ks 0#u8 2#u8 2#u8 2#u64
  | _ => stage7 ks 0#u8 2#u8 2#u8 1#u64

def roots7 (ks : Fin 7 → solana_pubkey.Pubkey)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) (i : Fin 3) : Execution21 :=
  let src := if i.val = 0 then ks 3 else ks 2
  let dst := if i.val = 0 then ks 2 else ks 4
  wrap7 (infos ⟨2*i.val,by omega⟩) (ks 0) (states7 ks ⟨i.val,by omega⟩)
    (states7 ks ⟨i.val+1,by omega⟩)
    (transfer7 (infos ⟨2*i.val+1,by omega⟩) (ks 1) src (ks 5) dst (ks 5)
      (states7 ks ⟨i.val,by omega⟩) (states7 ks ⟨i.val+1,by omega⟩))

def failure7 (ks : Fin 7 → solana_pubkey.Pubkey)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) : ObservedTransaction13 :=
  let a := states7 ks 4
  let nested := call7 (infos 7) (ks 0) a a (.atom a a) false
  let outer := call7 (infos 6) (ks 5) a a nested false
  (⟨[outer],states7 ks 3,a,a,a,false⟩,[(outer,[])])

def quiet7 (ks : Fin 7 → solana_pubkey.Pubkey)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) : Execution21 :=
  call7 (infos 8) (ks 5) (states7 ks 4) (states7 ks 4) (.atom (states7 ks 4) (states7 ks 4))

def transactions7 (ks : Fin 7 → solana_pubkey.Pubkey)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) : List ObservedTransaction13 :=
  [committed6 (roots7 ks infos 0),committed6 (roots7 ks infos 1),
    committed6 (roots7 ks infos 2),failure7 ks infos,committed6 (quiet7 ks infos)]

def observations7 (ks : Fin 7 → solana_pubkey.Pubkey)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) : Observations1 :=
  [[scopedReceipts16 (ks 1) [] (roots7 ks infos 0)],
   [scopedReceipts16 (ks 1) [] (roots7 ks infos 1)],
   [scopedReceipts16 (ks 1) [] (roots7 ks infos 2)],[],[[]]]

theorem named_distinct7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (i j : Fin 7) (different : i ≠ j) : ks i ≠ ks j := fun eq => different (h eq)

theorem stage_vault7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (v s d : U8) (fee : U64) : stage7 ks v s d fee (ks 2) = account5 (ks 1) v := by
  simp [stage7,named_distinct7 ks h 2 6 (by decide)]

theorem roots_physical7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) (i : Fin 3) :
    PhysicalTransaction (ks 0) (ks 1) (ks 2) (committed6 (roots7 ks infos i))
      [scopedReceipts16 (ks 1) [] (roots7 ks infos i)] := by
  have neq := named_distinct7 ks h
  have state (v s d : U8) (fee : U64) := stage_vault7 ks h v s d fee
  fin_cases i <;> unfold roots7 <;> dsimp only
  all_goals apply transfer_physical7
  all_goals try exact neq 0 1 (by decide)
  all_goals try (dsimp only [states7]; simp only [state]; exact (token_byte_amount3 _ _ _).1)
  all_goals try (dsimp only [states7]; simp only [state]; exact (token_byte_amount3 _ _ _).1.2.1)
  all_goals dsimp only [states7]; simp only [state]
  all_goals apply byte_transfer6
  all_goals try exact neq _ _ (by decide)
  all_goals simp [movement3,neq 3 2 (by decide),neq 2 3 (by decide),neq 2 4 (by decide),neq 4 2 (by decide)]

theorem joint_premises7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) :
    (states7 ks 0 (ks 2)).copied_data.deref.val.length = 165 ∧
    Transactions13 (transactions7 ks infos) (states7 ks 0) (states7 ks 4) ∧
    List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
      (transactions7 ks infos) (observations7 ks infos) ∧
    (∀ i : Fin 5, vaultAmount1 (states7 ks i (ks 2)) =
      some ([1,2,1,0,0][i.val]'(by have := i.isLt; simp))) ∧
    (failure7 ks infos).1.committed = false ∧
    ((failure7 ks infos).1.rolledBack (ks 6)).copied_lamports.val + 1 =
      ((failure7 ks infos).1.before (ks 6)).copied_lamports.val ∧
    (∀ k, k ≠ ks 6 → (failure7 ks infos).1.rolledBack k = (failure7 ks infos).1.before k) := by
  have state := stage_vault7 ks h
  have failed : PhysicalTransaction (ks 0) (ks 1) (ks 2) (failure7 ks infos) [] := by
    have data : (states7 ks 4 (ks 2)).copied_data = (states7 ks 3 (ks 2)).copied_data := by
      change (stage7 ks 0#u8 2#u8 2#u8 1#u64 (ks 2)).copied_data =
        (stage7 ks 0#u8 2#u8 2#u8 2#u64 (ks 2)).copied_data
      rw [state,state]
    exact ⟨⟨data,rfl⟩,fun _ => data,by simp [failure7]⟩
  refine ⟨?_,?_,?_,?_,rfl,?_,?_⟩
  · change (stage7 ks 1#u8 3#u8 0#u8 2#u64 (ks 2)).copied_data.deref.val.length = 165
    rw [state]; exact (token_byte_amount3 _ _ _).1.2.1
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact .cons (roots_physical7 ks h infos 0) (.cons (roots_physical7 ks h infos 1)
      (.cons (roots_physical7 ks h infos 2) (.cons failed (.cons
        (quiet_physical7 _ _ _ _ _ (named_distinct7 ks h 5 0 (by decide))
          (named_distinct7 ks h 5 1 (by decide)) _) .nil))))
  · intro i; fin_cases i <;> simp only [states7,state,amount5] <;> rfl
  · simp [failure7,states7,stage7]
  · intro k ne; simp [failure7,states7,stage7,ne]

/-- The only Prop hypothesis about externals is the adopted key carrier row.
Every supplied slice is accepted without length/key/borrow hypotheses. -/
theorem joint_satisfier7 (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    ∃ ks : Fin 7 → solana_pubkey.Pubkey, Function.Injective ks ∧
      ∀ infos : Fin 9 → Slice solana_account_info.AccountInfo,
      (states7 ks 0 (ks 2)).copied_data.deref.val.length = 165 ∧
      Transactions13 (transactions7 ks infos) (states7 ks 0) (states7 ks 4) ∧
      List.Forall₂ (PhysicalTransaction (ks 0) (ks 1) (ks 2))
        (transactions7 ks infos) (observations7 ks infos) := by
  obtain ⟨ks,h⟩ := seven_keys6 sdk
  exact ⟨ks,h,fun infos => ⟨(joint_premises7 ks h infos).1,
    (joint_premises7 ks h infos).2.1,(joint_premises7 ks h infos).2.2.1⟩⟩

#print axioms joint_premises7
#print axioms joint_satisfier7
end AspisRefine.BorrowFix7
end
