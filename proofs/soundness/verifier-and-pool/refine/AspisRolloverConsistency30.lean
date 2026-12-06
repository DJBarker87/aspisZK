import AspisRolloverPda30
import AspisDepositObsConsistent14

/-! Round 30. The finite consistency check of the eleven-account rollover
observation list. No observation equation about an opaque external occurs in
it: each list gives argument tuples and their specified results, and the check
is that equal arguments get equal results (round 13/14 discipline). Key tables
and the address tables are round 14's, extended to four FIND and six CREATE
entries; the borrow, metadata, write, clone, constant and Rent tables are
eleven-account, with the System leg's externals (Rent.get, minimum balance,
create_account, the signed copy invocation, the three clones). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash30
attribute [local instance] Classical.propDecidable

/-- Independent own-cell interpretation of every supplied data handle. -/
def Cells30 (a : Nat → solana_account_info.AccountInfo) (images : Fin 11 → Slice U8) : PoolCellBytes :=
  fun cell => if h : ∃ i : Fin 11, (a i.val).data = cell then images (Classical.choose h) else Slice.from [] (by simp)

theorem cells_at30 (a : Nat → solana_account_info.AccountInfo) (images : Fin 11 → Slice U8)
    (separate : Function.Injective (fun i : Fin 11 => (a i.val).data)) (i : Fin 11) :
    Cells30 a images (a i.val).data = images i := by
  unfold Cells30
  split
  next h => rw [separate (Classical.choose_spec h)]
  next h => exact False.elim (h ⟨i,rfl⟩)

/-- The borrow and dereference sites of the rollover handler: master once (load),
lane twice (load, write length), the current page once (validation), then mint,
source and vault once each (plan). The next page is never borrowed. -/
def BorrowSites30 : List (Fin 11) := [0,1,1,2,4,5,7]

def BorrowAssignments30 (a : Nat → solana_account_info.AccountInfo)
    (images : Fin 11 → Slice U8) (g : Fin 11 → Guard14) (r : Fin 11 → Release14) : Prop :=
  Functional13 (Assignments14 BorrowSites30 (fun i : Fin 11 => a i.val) (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 BorrowSites30 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 BorrowSites30 (fun i : Fin 11 => (a i.val).data) images) ∧
  (∀ i ∈ BorrowSites30, images i = Cells30 a images (a i.val).data)

theorem borrow_assignments30 (a : Nat → solana_account_info.AccountInfo)
    (images : Fin 11 → Slice U8) (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (keys : Function.Injective (fun i : Fin 11 => (a i.val).key))
    (guards : Function.Injective g) (cells : Function.Injective (fun i : Fin 11 => (a i.val).data)) :
    BorrowAssignments30 a images g r := by
  have infos : Function.Injective (fun i : Fin 11 => a i.val) :=
    fun _ _ h => keys (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ cells,fun i _ => (cells_at30 a images cells i).symm⟩

/-- The remaining externals with complete argument tuples. -/
def OtherAssignments30 (token loader system nativeLoader pool : solana_pubkey.Pubkey)
    (rent rentS : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo) (images : Fin 11 → Slice U8)
    (lamports : PoolCellLamports) (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) (m required lam : U64)
    (ix : solana_instruction.Instruction) (copy : account_write.AccountCopyV1)
    (seeds : Slice (Slice U8)) : Prop :=
  Functional13 (Assignments14 ([5,4,7,6,8,9,3,10] : List (Fin 11)) (fun i => a i.val)
    (fun i => Result.ok (a i.val,back i))) ∧
  Functional13 [(((Plan14 token V).instruction,SettlementSlice10 V,0#usize,2#usize),
    Result.ok (core.result.Result.Ok (sourceCopy,vaultCopy) :
      core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError))] ∧
  Functional13 (Assignments14 ([0,1] : List (Fin 2))
    (fun i => if i = 0 then (a 1,0#usize,768#usize,Array.to_slice inputs.next_lane_image)
      else (a 3,0#usize,96#usize,Array.to_slice prefixBytes))
    (fun _ => Result.ok (core.result.Result.Ok () : core.result.Result Unit solana_program_error.ProgramError))) ∧
  Functional13 (Assignments14 ([0,1,2,3,4,5,6,7,8,9,10] : List (Fin 11)) (fun i => a i.val)
    (fun i => Result.ok (Slice.len (images i)))) ∧
  Functional13 (Assignments14 ([0,1,2,3,4,5,6,7,8,9,10] : List (Fin 11)) (fun i => a i.val)
    (fun i => Result.ok (decide ((images i).val = [])))) ∧
  Functional13 (Assignments14 ([0,1,2,3,4,5,6,7,8,9,10] : List (Fin 11)) (fun i => a i.val)
    (fun i => Result.ok (lamports (a i.val).lamports))) ∧
  Functional13 [((),Result.ok token)] ∧
  Functional13 [((),Result.ok loader)] ∧
  Functional13 [((),Result.ok system)] ∧
  Functional13 [((),Result.ok nativeLoader)] ∧
  Functional13 [((),Result.ok (1#usize))] ∧
  Functional13 [((),Result.ok (1#usize))] ∧
  Functional13 [((),Result.ok (core.result.Result.Ok rentS :
    core.result.Result solana_rent.Rent solana_program_error.ProgramError))] ∧
  Functional13 [((rentS,8256#usize),Result.ok m)] ∧
  Functional13 [(((a 9).key,(a 3).key,required,8256#u64,pool),Result.ok ix)] ∧
  Functional13 [((ix,SysSlice30 a,SignerSeeds30 seeds,1#usize),
    Result.ok (core.result.Result.Ok copy :
      core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError))] ∧
  Functional13 [((rent,lam,8256#usize),Result.ok true)] ∧
  (∀ i ∈ ([5,4,7,6,8,9,3,10] : List (Fin 11)), (a i.val,back i).1 = a i.val)

theorem other_assignments30 (token loader system nativeLoader pool : solana_pubkey.Pubkey)
    (rent rentS : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo) (images : Fin 11 → Slice U8)
    (lamports : PoolCellLamports) (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) (m required lam : U64)
    (ix : solana_instruction.Instruction) (copy : account_write.AccountCopyV1)
    (seeds : Slice (Slice U8))
    (unique : Function.Injective (fun i : Fin 11 => (a i.val).key)) :
    OtherAssignments30 token loader system nativeLoader pool rent rentS a V images lamports back inputs prefixBytes
      sourceCopy vaultCopy m required lam ix copy seeds := by
  have infos : Function.Injective (fun i : Fin 11 => a i.val) :=
    fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨assignments_functional14 _ _ _ infos,functional_singleton14 _ _,
    assignments_of_implication14 _ _ _ (fun _ _ _ => rfl),
    assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos,
    assignments_functional14 _ _ _ infos,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,fun _ _ => rfl⟩

/-- Final finite check of the eleven-account rollover observation list. -/
def ObsConsistent30 (pool token loader system nativeLoader authority zero : solana_pubkey.Pubkey)
    (rent rentS : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo) (bytes : Fin 7 → Array U8 32#usize)
    (images : Fin 11 → Slice U8) (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (lamports : PoolCellLamports) (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) (p v ab q : U8)
    (m required lam : U64) (ix : solana_instruction.Instruction) (copy : account_write.AccountCopyV1)
    (seeds : Slice (Slice U8)) : Prop :=
  BorrowAssignments30 a images g r ∧
  KeyAssignments14 (KeyRoles14 token authority zero V) bytes ∧
  PdaAssignments30 pool authority V a inputs.master.identity.asset_mint inputs.lane.master (bytes 0) (bytes 1)
    inputs.lane.lane_id inputs.master.bump inputs.lane.bump p v ab q ∧
  OtherAssignments30 token loader system nativeLoader pool rent rentS a V images lamports back inputs prefixBytes
    sourceCopy vaultCopy m required lam ix copy seeds

theorem obs_consistent30 (pool token loader system nativeLoader authority : solana_pubkey.Pubkey)
    (V : Fin 8 → solana_account_info.AccountInfo) (a : Nat → solana_account_info.AccountInfo)
    (fixed : Fixed10) (total : PubkeyBytesTotality14) :
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize),
      solana_pubkey.Pubkey.new_from_array (Array.repeat 32#usize (0#u8)) = .ok zero ∧
      bytes 6 = Array.repeat 32#usize (0#u8) ∧
      (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token authority zero V i) = .ok (bytes i)) ∧
      ∀ (rent rentS : solana_rent.Rent) (images : Fin 11 → Slice U8) (g : Fin 11 → Guard14)
        (r : Fin 11 → Release14)
        (lamports : PoolCellLamports) (back : Fin 11 → solana_account_info.AccountInfo → Unit)
        (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
        (sourceCopy vaultCopy : account_write.AccountCopyV1) (p v ab q : U8)
        (m required lam : U64) (ix : solana_instruction.Instruction) (copy : account_write.AccountCopyV1)
        (seeds : Slice (Slice U8)),
      Function.Injective (fun i : Fin 11 => (a i.val).key) → Function.Injective g →
      Function.Injective (fun i : Fin 11 => (a i.val).data) →
      ObsConsistent30 pool token loader system nativeLoader authority zero rent rentS a V bytes images g r lamports
        back inputs prefixBytes sourceCopy vaultCopy p v ab q m required lam ix copy seeds := by
  obtain ⟨zero,zeroCtor,zeroBytes⟩ := fixed.2.1.2 (Array.repeat 32#usize (0#u8))
  obtain ⟨bytes,returned,checked⟩ := key_assignments_from_totality14 fixed.2.1 total
    (KeyRoles14 token authority zero V)
  have last : bytes 6 = Array.repeat 32#usize (0#u8) := by
    have h := returned 6
    simp only [KeyRoles14] at h
    exact Result.ok_injective (h.symm.trans zeroBytes)
  refine ⟨zero,bytes,zeroCtor,last,returned,?_⟩
  intro rent rentS images g r lamports back inputs prefixBytes sourceCopy vaultCopy p v ab q m required lam ix copy
    seeds unique guards cells
  exact ⟨borrow_assignments30 a images g r unique guards cells,checked,
    pda_assignments30 pool authority V a inputs.master.identity.asset_mint inputs.lane.master (bytes 0) (bytes 1)
      inputs.lane.lane_id inputs.master.bump inputs.lane.bump p v ab q,
    other_assignments30 token loader system nativeLoader pool rent rentS a V images lamports back inputs prefixBytes
      sourceCopy vaultCopy m required lam ix copy seeds unique⟩

#print axioms cells_at30
#print axioms borrow_assignments30
#print axioms other_assignments30
#print axioms obs_consistent30
end AspisRefine.BorrowFix30
end
