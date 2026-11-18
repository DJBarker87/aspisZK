import AspisVaultPhysicalCorrected6
import AspisVaultPhysicalRollbackStop5
import contracts.SdkTypeModels_poolPubkeyBytes

noncomputable section
namespace AspisRefine.BorrowFix6Corrected
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
attribute [local instance] Classical.propDecidable

theorem rollback_excludes_round5 (pool token key : solana_pubkey.Pubkey) :
    ¬ PhysicalTransaction pool token key (failed5 token) [] := by
  intro h
  have amounts := congrArg (fun data => vaultAmount1 {account5 token 0#u8 with copied_data := data}) (h.2.1 rfl)
  change vaultAmount1 (account5 token 0#u8) = vaultAmount1 (account5 token 1#u8) at amounts
  rw [amount5 token (0#u8),amount5 token (1#u8)] at amounts
  cases amounts

/-- Distinct arrays give distinct keys by the successful to_bytes observations.
This contract is used only in this carrier bridge and the satisfier. -/
theorem keys_of_arrays6 {n : Nat} (bytes : Fin n → Array U8 32#usize)
    (distinct : Function.Injective bytes)
    (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    ∃ keys : Fin n → solana_pubkey.Pubkey, Function.Injective keys ∧
      ∀ i, solana_pubkey.Pubkey.to_bytes (keys i) = .ok (bytes i) := by
  choose keys constructed observed using fun i => sdk.2 (bytes i)
  refine ⟨keys,?_,observed⟩
  intro i j equal
  apply distinct
  have same := (observed i).symm.trans ((congrArg solana_pubkey.Pubkey.to_bytes equal).trans (observed j))
  exact Result.ok_injective same

def keyArrays6 (i : Fin 7) : Array U8 32#usize :=
  Array.make 32#usize (List.replicate 32 (U8.ofNatCore i.val (by have := i.isLt; change i.val < 256; omega)))

theorem key_arrays_distinct6 : Function.Injective keyArrays6 := by
  intro i j h
  have lists := congrArg (fun a : Array U8 32#usize => a.val) h
  have heads := congrArg List.head? lists
  simp only [keyArrays6,Array.make,Array.from_val,List.head?_replicate, Nat.reduceEqDiff,ite_false,
    Option.some.injEq] at heads
  have vals := congrArg (fun x : U8 => x.val) heads
  exact Fin.ext vals

/-- Only physical state images and wire instructions are constructed here.
The irrelevant AccountInfo slices are empty; source/validator realization is
not asserted by this shape witness. -/
def emptyInfos6 : Slice solana_account_info.AccountInfo := Slice.from [] (by simp)
def plainIx6 (program : solana_pubkey.Pubkey) : solana_instruction.Instruction :=
  ⟨program,⟨Slice.from [] (by simp)⟩,⟨Slice.from [] (by simp)⟩⟩
def call6 (program : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
    (body : Execution21) (success : Bool := true) : Execution21 :=
  .call (plainIx6 program) emptyInfos6 [] b a success body

def transfer6 (token src mint dst authority : solana_pubkey.Pubkey)
    (b a : PhysicalAccountState) : Execution21 :=
  .call (transferOne2 token src mint dst authority) emptyInfos6 [authority] b a true (.atom b a)

def wrap6 (program : solana_pubkey.Pubkey) (b a : PhysicalAccountState)
    (body : Execution21) : Execution21 := call6 program b a body

def committed6 (root : Execution21) : ObservedTransaction13 :=
  (⟨[root],root.pre,root.pre,root.post,root.pre,true⟩,[(root,[])])

def failed6 (pool foreign : solana_pubkey.Pubkey) (s : PhysicalAccountState) : ObservedTransaction13 :=
  let nested := call6 pool s s (.atom s s) false
  let outer := call6 foreign s s nested false
  (⟨[outer],s,s,s,s,false⟩,[(outer,[])])

/-- Generic one-unit transfer selected-key fact, discharged using actual byte
images. The two balances are constants in the final witness, not hypotheses. -/
theorem byte_transfer6 (token src dst key : solana_pubkey.Pubkey) (distinct : src ≠ dst)
    (b a : U8) (eqn : a.val + (movement3 key (.transfer src dst 1)).2 =
      b.val + (movement3 key (.transfer src dst 1)).1)
    (moves : movement3 key (.transfer src dst 1) ≠ (0,0)) :
    RawEffect3 (.transfer src dst 1) key (account5 token b) (account5 token a) := by
  have bound (x : U8) : x.val < 2^64 := by
    have := x.hmax
    norm_num [U8.max,U8.numBits] at this ⊢
    omega
  exact ⟨b.val,amount5 token b,bound b,a.val,amount5 token a,bound a,eqn,
    fun h => False.elim (moves h)⟩

theorem transfer_physical6 (pool token src mint dst authority key : solana_pubkey.Pubkey)
    (different : pool ≠ token) (b a : PhysicalAccountState)
    (domain : NonNative3 token (b key))
    (width : (a key).copied_data.deref.val.length = 165)
    (effect : RawEffect3 (.transfer src dst 1) key (b key) (a key)) :
    let root := wrap6 pool b a (transfer6 token src mint dst authority b a)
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
    · simp [Endpoints4,wrap6,call6,transfer6,plainIx6,different,Execution21.pre,Execution21.post]
    · simp [Frames4,wrap6,call6,transfer6,plainIx6,transferOne2,different]
    · simp [Nested4,wrap6,call6,transfer6,plainIx6,transferOne2,different,Ne.symm different]
    · simp only [TokenEffects4,wrap6,call6,plainIx6,transfer6]
      refine ⟨?_,fun _ _ _ => ⟨fun _ _ => ⟨domain,width,_,decode _,effect⟩,fun _ h _ => False.elim (h rfl)⟩⟩
      intro h; exact False.elim (different h)
    · simp only [Scope4,wrap6,call6,plainIx6,transfer6]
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

theorem quiet_physical6 (pool token program key : solana_pubkey.Pubkey)
    (np : program ≠ pool) (nt : program ≠ token) (s : PhysicalAccountState) :
    let root := wrap6 program s s (.atom s s)
    PhysicalTransaction pool token key (committed6 root) [[]] := by
  dsimp only
  refine ⟨⟨rfl,rfl,.cons _ _ _ _ rfl (.nil _),?_,?_⟩,?_,?_⟩
  · simp [committed6,wrap6,call6,scopedReceipts16,plainIx6,nt]
  · intro r hr
    simp only [committed6,List.mem_singleton] at hr
    subst r
    simp [wrap6,call6,plainIx6,Execution21.RootSuccess,Endpoints4,Frames4,Nested4,
      TokenEffects4,Scope4,nt,np,Execution21.pre,Execution21.post]
  · simp [committed6]
  · intro _ e he
    simp only [committed6,List.mem_singleton] at he
    subst e
    exact ⟨rfl,True.intro⟩

theorem failed_physical6 (pool token foreign key : solana_pubkey.Pubkey)
    (s : PhysicalAccountState) : PhysicalTransaction pool token key (failed6 pool foreign s) [] :=
  ⟨⟨rfl,rfl⟩,fun _ => rfl,by simp [failed6]⟩

/-- Necessary carrier subcase of a five-AccountInfo TransferChecked call.
No SDK outcome or arithmetic fact is included in this shape predicate. -/
def FiveInfos6 : Prop :=
  ∃ infos : Slice solana_account_info.AccountInfo, infos.val.length = 5

theorem five_infos_require_cells6 (shape : FiveInfos6) :
    Nonempty (alloc.rc.Rc (core.cell.RefCell U64)) ∧
      Nonempty (alloc.rc.Rc (core.cell.RefCell (Slice U8))) := by
  obtain ⟨infos,width⟩ := shape
  have nonempty : infos.val ≠ [] := by
    intro empty
    rw [empty] at width
    contradiction
  cases h : infos.val with
  | nil => exact False.elim (nonempty h)
  | cons a rest => exact ⟨⟨a.lamports⟩,⟨a.data⟩⟩

/-- Diagnostic empty-type interpretation, NOT a claim about real SDK cells.
The Pubkey bytes contract contains no cell-type or inhabitation clause. -/
theorem empty_cells_stop6
    (empty : ∀ x : alloc.rc.Rc (core.cell.RefCell U64), False) :
    ¬ FiveInfos6 := by
  intro shape
  obtain ⟨⟨cell⟩,_⟩ := five_infos_require_cells6 shape
  exact empty cell

/-- Carrier result only: no account cells, source successes, or effects assumed. -/
theorem seven_keys6 (sdk : AspisContracts.SdkTypeModels.poolPubkeyBytes) :
    ∃ keys : Fin 7 → solana_pubkey.Pubkey, Function.Injective keys := by
  obtain ⟨keys,distinct,_⟩ := keys_of_arrays6 keyArrays6 key_arrays_distinct6 sdk
  exact ⟨keys,distinct⟩

/-- Fee payer is System-owned; only its lamports differ between these states. -/
def feeState6 (token system payer : solana_pubkey.Pubkey) (feeBalance : U64) :
    PhysicalAccountState := fun k =>
  if k = payer then ⟨system,feeBalance,⟨Slice.from [] (by simp)⟩⟩ else account5 token 1#u8

def feeFailure6 (pool token system foreign payer : solana_pubkey.Pubkey) : ObservedTransaction13 :=
  let b := feeState6 token system payer 2#u64
  let a := feeState6 token system payer 1#u64
  let nested := call6 pool a a (.atom a a) false
  let outer := call6 foreign a a nested false
  (⟨[outer],b,a,a,a,false⟩,[(outer,[])])

/-- Corrected rollback accepts fee charging; whole-state equality rejects it.
This is the rollback subcase, not the complete B satisfier. -/
theorem fee_failure_satisfies6 (pool token system foreign key payer : solana_pubkey.Pubkey)
    (different : key ≠ payer) :
    let t := feeFailure6 pool token system foreign payer
    PhysicalTransaction pool token key t [] ∧
    (t.1.before payer).copied_owner = system ∧
    (t.1.rolledBack payer).copied_lamports.val + 1 = (t.1.before payer).copied_lamports.val ∧
    (∀ k, k ≠ payer → t.1.rolledBack k = t.1.before k) ∧
    t.1.rolledBack ≠ t.1.before := by
  dsimp only
  have data (k : solana_pubkey.Pubkey) :
      (feeState6 token system payer 1#u64 k).copied_data =
      (feeState6 token system payer 2#u64 k).copied_data := by
    by_cases h : k = payer <;> simp [feeState6,h]
  refine ⟨⟨⟨data key,rfl⟩,fun _ => data key,by simp [feeFailure6]⟩,?_,?_,?_,?_⟩
  · simp [feeFailure6,feeState6]
  · simp [feeFailure6,feeState6]
  · intro k h; simp [feeFailure6,feeState6,h]
  · intro equal
    have impossible := congrArg (fun state => (state payer).copied_lamports.val) equal
    simp [feeFailure6,feeState6] at impossible

#print axioms seven_keys6
#print axioms fee_failure_satisfies6
#print axioms FiveInfos6
#print axioms five_infos_require_cells6
#print axioms empty_cells_stop6
#print axioms rollback_excludes_round5
#print axioms keys_of_arrays6
#print axioms key_arrays_distinct6
#print axioms byte_transfer6
#print axioms transfer_physical6
#print axioms quiet_physical6
#print axioms failed_physical6
end AspisRefine.BorrowFix6Corrected
end
