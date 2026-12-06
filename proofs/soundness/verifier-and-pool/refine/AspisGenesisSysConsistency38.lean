import AspisGenesisSysSatisfier38
import AspisDepositObsConsistent14

/-! Round 38. The finite consistency check of the ten-account genesis observation list with
a System-created page. No observation equation about an opaque external occurs in it: each
list gives argument tuples and their specified results, and the check is that equal
arguments get equal results (round 13/14 discipline). The key tables and the address tables
are the round 14 ones on the eight-account view `V38`; the borrow, metadata, write, clone,
constant and Rent tables are ten-account, with the System leg's externals (Rent.get,
minimum balance, create_account, the signed copy invocation, the three clones). The page is
not borrowed in this mode. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.BorrowFix31
attribute [local instance] Classical.propDecidable

/-- The borrow and dereference sites of the genesis handler with a created page: master once
(load), lane twice (load, write length), then mint, source and vault once each (plan). The
page is never borrowed. -/
def BorrowSites38 : List (Fin 10) := [0,1,1,3,4,6]

def BorrowAssignments38 (a : Nat → solana_account_info.AccountInfo)
    (images : Fin 10 → Slice U8) (g : Fin 10 → Guard14) (r : Fin 10 → Release14) : Prop :=
  Functional13 (Assignments14 BorrowSites38 (fun i : Fin 10 => a i.val) (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 BorrowSites38 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 BorrowSites38 (fun i : Fin 10 => (a i.val).data) images) ∧
  (∀ i ∈ BorrowSites38, images i = Cells28 a images (a i.val).data)

theorem borrow_assignments38 (a : Nat → solana_account_info.AccountInfo)
    (images : Fin 10 → Slice U8) (g : Fin 10 → Guard14) (r : Fin 10 → Release14)
    (keys : Function.Injective (fun i : Fin 10 => (a i.val).key))
    (guards : Function.Injective g) (cells : Function.Injective (fun i : Fin 10 => (a i.val).data)) :
    BorrowAssignments38 a images g r := by
  have infos : Function.Injective (fun i : Fin 10 => a i.val) :=
    fun _ _ h => keys (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ cells,fun i _ => (cells_at28 a images cells i).symm⟩

/-- The remaining externals with complete argument tuples. -/
def OtherAssignments38 (token loader system nativeLoader pool : solana_pubkey.Pubkey)
    (rent rentS : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo) (images : Fin 10 → Slice U8)
    (lamports : PoolCellLamports) (back : Fin 10 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 128#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) (m required lam : U64)
    (ix : solana_instruction.Instruction) (copy : account_write.AccountCopyV1)
    (seeds : Slice (Slice U8)) : Prop :=
  Functional13 (Assignments14 ([4,3,6,5,7,8,2,9] : List (Fin 10)) (fun i => a i.val)
    (fun i => Result.ok (a i.val,back i))) ∧
  Functional13 [(((Plan14 token V).instruction,SettlementSlice10 V,0#usize,2#usize),
    Result.ok (core.result.Result.Ok (sourceCopy,vaultCopy) :
      core.result.Result (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError))] ∧
  Functional13 (Assignments14 ([0,1] : List (Fin 2))
    (fun i => if i = 0 then (a 1,0#usize,768#usize,Array.to_slice inputs.next_lane_image)
      else (a 2,0#usize,128#usize,Array.to_slice prefixBytes))
    (fun _ => Result.ok (core.result.Result.Ok () : core.result.Result Unit solana_program_error.ProgramError))) ∧
  Functional13 (Assignments14 ([0,1,2,3,4,5,6,7,8,9] : List (Fin 10)) (fun i => a i.val)
    (fun i => Result.ok (Slice.len (images i)))) ∧
  Functional13 (Assignments14 ([0,1,2,3,4,5,6,7,8,9] : List (Fin 10)) (fun i => a i.val)
    (fun i => Result.ok (decide ((images i).val = [])))) ∧
  Functional13 (Assignments14 ([0,1,2,3,4,5,6,7,8,9] : List (Fin 10)) (fun i => a i.val)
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
  Functional13 [(((a 8).key,(a 2).key,required,8256#u64,pool),Result.ok ix)] ∧
  Functional13 [((ix,SysSlice31 (a 8) (a 2) (a 9),SignerSeeds30 seeds,1#usize),
    Result.ok (core.result.Result.Ok copy :
      core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError))] ∧
  Functional13 [((rent,lam,8256#usize),Result.ok true)] ∧
  (∀ i ∈ ([4,3,6,5,7,8,2,9] : List (Fin 10)), (a i.val,back i).1 = a i.val)

theorem other_assignments38 (token loader system nativeLoader pool : solana_pubkey.Pubkey)
    (rent rentS : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo) (images : Fin 10 → Slice U8)
    (lamports : PoolCellLamports) (back : Fin 10 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 128#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) (m required lam : U64)
    (ix : solana_instruction.Instruction) (copy : account_write.AccountCopyV1)
    (seeds : Slice (Slice U8))
    (unique : Function.Injective (fun i : Fin 10 => (a i.val).key)) :
    OtherAssignments38 token loader system nativeLoader pool rent rentS a V images lamports back inputs prefixBytes
      sourceCopy vaultCopy m required lam ix copy seeds := by
  have infos : Function.Injective (fun i : Fin 10 => a i.val) :=
    fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨assignments_functional14 _ _ _ infos,functional_singleton14 _ _,
    assignments_of_implication14 _ _ _ (fun _ _ _ => rfl),
    assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos,
    assignments_functional14 _ _ _ infos,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,fun _ _ => rfl⟩

/-- Final finite check of the ten-account genesis observation list with a created page. -/
def ObsConsistent38 (pool token loader system nativeLoader authority zero : solana_pubkey.Pubkey)
    (rent rentS : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo) (bytes : Fin 7 → Array U8 32#usize)
    (images : Fin 10 → Slice U8) (g : Fin 10 → Guard14) (r : Fin 10 → Release14)
    (lamports : PoolCellLamports) (back : Fin 10 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 128#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) (p v ab : U8)
    (m required lam : U64) (ix : solana_instruction.Instruction) (copy : account_write.AccountCopyV1)
    (seeds : Slice (Slice U8)) : Prop :=
  BorrowAssignments38 a images g r ∧
  KeyAssignments14 (KeyRoles14 token authority zero V) bytes ∧
  PdaAssignments14 pool authority V inputs.master.identity.asset_mint inputs.lane.master (bytes 0) (bytes 1)
    inputs.lane.lane_id inputs.master.bump inputs.lane.bump p v ab ∧
  OtherAssignments38 token loader system nativeLoader pool rent rentS a V images lamports back inputs prefixBytes
    sourceCopy vaultCopy m required lam ix copy seeds

theorem obs_consistent38 (pool token loader system nativeLoader authority : solana_pubkey.Pubkey)
    (V : Fin 8 → solana_account_info.AccountInfo) (a : Nat → solana_account_info.AccountInfo)
    (fixed : Fixed10) (total : PubkeyBytesTotality14) :
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize),
      solana_pubkey.Pubkey.new_from_array (Array.repeat 32#usize (0#u8)) = .ok zero ∧
      bytes 6 = Array.repeat 32#usize (0#u8) ∧
      (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token authority zero V i) = .ok (bytes i)) ∧
      ∀ (rent rentS : solana_rent.Rent) (images : Fin 10 → Slice U8) (g : Fin 10 → Guard14)
        (r : Fin 10 → Release14)
        (lamports : PoolCellLamports) (back : Fin 10 → solana_account_info.AccountInfo → Unit)
        (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 128#usize)
        (sourceCopy vaultCopy : account_write.AccountCopyV1) (p v ab : U8)
        (m required lam : U64) (ix : solana_instruction.Instruction) (copy : account_write.AccountCopyV1)
        (seeds : Slice (Slice U8)),
      Function.Injective (fun i : Fin 10 => (a i.val).key) → Function.Injective g →
      Function.Injective (fun i : Fin 10 => (a i.val).data) →
      ObsConsistent38 pool token loader system nativeLoader authority zero rent rentS a V bytes images g r lamports
        back inputs prefixBytes sourceCopy vaultCopy p v ab m required lam ix copy seeds := by
  obtain ⟨zero,zeroCtor,zeroBytes⟩ := fixed.2.1.2 (Array.repeat 32#usize (0#u8))
  obtain ⟨bytes,returned,checked⟩ := key_assignments_from_totality14 fixed.2.1 total
    (KeyRoles14 token authority zero V)
  have last : bytes 6 = Array.repeat 32#usize (0#u8) := by
    have h := returned 6
    simp only [KeyRoles14] at h
    exact Result.ok_injective (h.symm.trans zeroBytes)
  refine ⟨zero,bytes,zeroCtor,last,returned,?_⟩
  intro rent rentS images g r lamports back inputs prefixBytes sourceCopy vaultCopy p v ab m required lam ix copy
    seeds unique guards cells
  exact ⟨borrow_assignments38 a images g r unique guards cells,checked,
    pda_assignments14 pool authority V inputs.master.identity.asset_mint inputs.lane.master (bytes 0) (bytes 1)
      inputs.lane.lane_id inputs.master.bump inputs.lane.bump p v ab,
    other_assignments38 token loader system nativeLoader pool rent rentS a V images lamports back inputs prefixBytes
      sourceCopy vaultCopy m required lam ix copy seeds unique⟩

#print axioms borrow_assignments38
#print axioms other_assignments38
#print axioms obs_consistent38
end AspisRefine.BorrowFix38
end
