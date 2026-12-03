import AspisRolloverOwnedWrite34
import AspisRolloverConsistency30
import AspisRolloverPda30
import AspisRolloverWorld30

/-! Round 34. The physical world of the rollover execution with the program-owned
next page: entry state from the eleven supplied accounts (`EntryWorld30`), the Token
settlement post-state taken on the entry state itself (no System call precedes it),
the lane write and the page-prefix write. The execution tree has no System child:
the entry body is the Token call followed by the two writes. Also the cell images of
the eleven accounts (index 3 is 8256 zero bytes), the complete list `Obs34` of
primitive observations, and the finite consistency check of that list. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix34
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- State after the Token settlement: the two token copies, on the entry state. -/
def c34 (c : Ctx30) : PhysicalAccountState :=
  CopiesPost10 c.V (b30 c) (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead)
    (VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)

def w1_34 (c : Ctx30) : PhysicalAccountState :=
  Splice10 (c.a 1) 0#usize 768#usize (Array.to_slice c.next) (c34 c)

def w2_34 (c : Ctx30) : PhysicalAccountState :=
  Splice10 (c.a 3) 0#usize 96#usize (Array.to_slice c.prefixBytes) (w1_34 c)

def tokenCall34 (c : Ctx30) : Execution21 :=
  .call (Plan14 c.token c.V).instruction (Settle26 (layout26 .rollover) c.a) [(c.a 6).key] (b30 c) (c34 c) true
    (.atom (b30 c) (c34 c))

/-- The execution tree of the rollover deposit with the program-owned next page: the
Token call, the lane write, the page-prefix write. (The fields `lam`, `required` and
`ix` of `Ctx30`, which describe a System call, are not used.) -/
def OwnedRoot34 (c : Ctx30) : Execution21 :=
  .call (EntryInstruction30 c.pool c.a) (Entry26 (layout26 .rollover) c.a) [] (b30 c) (w2_34 c) true
    (Body26 [] (tokenCall34 c) (.seq (.atom (c34 c) (w1_34 c)) (.atom (w1_34 c) (w2_34 c))))

/-- Data cell images of the eleven accounts: master, lane (the index-255 lane image),
the full current page, the zeroed next page (8256 zero bytes), mint, source and vault
token accounts, and empty data. -/
def EntryImages34 (token : solana_pubkey.Pubkey) (base : account_write.AccountCopyV1)
    (bytes : Fin 7 → Array U8 32#usize) (masterImage : Array U8 384#usize)
    (laneImage : Array U8 768#usize) (pageImage : Array U8 8256#usize) (i : Fin 11) : Slice U8 :=
  if i = 3 then Array.to_slice (zeroBytes3 8256#usize)
  else EntryImages30 token base bytes masterImage laneImage pageImage i

/-- The borrow and dereference sites of the handler: master once (load), lane twice
(load, write length), the current page once (validation), the next page three times
(selection, preparation, write length), then mint, source and vault once each. -/
def BorrowSites34 : List (Fin 11) := [0,1,1,2,3,3,3,4,5,7]

def BorrowAssignments34 (a : Nat → solana_account_info.AccountInfo)
    (images : Fin 11 → Slice U8) (g : Fin 11 → Guard14) (r : Fin 11 → Release14) : Prop :=
  Functional13 (Assignments14 BorrowSites34 (fun i : Fin 11 => a i.val) (fun i => Result.ok
    ((core.result.Result.Ok (g i) : core.result.Result Guard14 solana_program_error.ProgramError),r i))) ∧
  Functional13 (Assignments14 BorrowSites34 g (fun i => Result.ok (images i))) ∧
  Functional13 (Assignments14 BorrowSites34 (fun i : Fin 11 => (a i.val).data) images) ∧
  (∀ i ∈ BorrowSites34, images i = Cells30 a images (a i.val).data)

theorem borrow_assignments34 (a : Nat → solana_account_info.AccountInfo)
    (images : Fin 11 → Slice U8) (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (keys : Function.Injective (fun i : Fin 11 => (a i.val).key))
    (guards : Function.Injective g) (cells : Function.Injective (fun i : Fin 11 => (a i.val).data)) :
    BorrowAssignments34 a images g r := by
  have infos : Function.Injective (fun i : Fin 11 => a i.val) :=
    fun _ _ h => keys (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ guards,
    assignments_functional14 _ _ _ cells,fun i _ => (cells_at30 a images cells i).symm⟩

/-- The remaining externals with complete argument tuples: no System call, no
`create_account`, no Rent sysvar read; the exemption check is at the next page's own
balance. -/
def OtherAssignments34 (token loader system nativeLoader : solana_pubkey.Pubkey)
    (rent : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo) (images : Fin 11 → Slice U8)
    (lamports : PoolCellLamports) (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) : Prop :=
  Functional13 (Assignments14 ([5,4,7,6,8] : List (Fin 11)) (fun i => a i.val)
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
  Functional13 [((rent,lamports (a 3).lamports,8256#usize),Result.ok true)] ∧
  (∀ i ∈ ([5,4,7,6,8] : List (Fin 11)), (a i.val,back i).1 = a i.val)

theorem other_assignments34 (token loader system nativeLoader : solana_pubkey.Pubkey)
    (rent : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo) (images : Fin 11 → Slice U8)
    (lamports : PoolCellLamports) (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1)
    (unique : Function.Injective (fun i : Fin 11 => (a i.val).key)) :
    OtherAssignments34 token loader system nativeLoader rent a V images lamports back inputs prefixBytes
      sourceCopy vaultCopy := by
  have infos : Function.Injective (fun i : Fin 11 => a i.val) :=
    fun _ _ h => unique (congrArg solana_account_info.AccountInfo.key h)
  exact ⟨assignments_functional14 _ _ _ infos,functional_singleton14 _ _,
    assignments_of_implication14 _ _ _ (fun _ _ _ => rfl),
    assignments_functional14 _ _ _ infos,assignments_functional14 _ _ _ infos,
    assignments_functional14 _ _ _ infos,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,functional_singleton14 _ _,
    functional_singleton14 _ _,functional_singleton14 _ _,fun _ _ => rfl⟩

/-- Final finite check of the eleven-account observation list of the program-owned
rollover. -/
def ObsConsistent34 (pool token loader system nativeLoader authority zero : solana_pubkey.Pubkey)
    (rent : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo) (bytes : Fin 7 → Array U8 32#usize)
    (images : Fin 11 → Slice U8) (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (lamports : PoolCellLamports) (back : Fin 11 → solana_account_info.AccountInfo → Unit)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
    (sourceCopy vaultCopy : account_write.AccountCopyV1) (p v ab q : U8) : Prop :=
  BorrowAssignments34 a images g r ∧
  KeyAssignments14 (KeyRoles14 token authority zero V) bytes ∧
  PdaAssignments30 pool authority V a inputs.master.identity.asset_mint inputs.lane.master (bytes 0) (bytes 1)
    inputs.lane.lane_id inputs.master.bump inputs.lane.bump p v ab q ∧
  OtherAssignments34 token loader system nativeLoader rent a V images lamports back inputs prefixBytes
    sourceCopy vaultCopy

theorem obs_consistent34 (pool token loader system nativeLoader authority : solana_pubkey.Pubkey)
    (V : Fin 8 → solana_account_info.AccountInfo) (a : Nat → solana_account_info.AccountInfo)
    (fixed : Fixed10) (total : PubkeyBytesTotality14) :
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize),
      solana_pubkey.Pubkey.new_from_array (Array.repeat 32#usize (0#u8)) = .ok zero ∧
      bytes 6 = Array.repeat 32#usize (0#u8) ∧
      (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token authority zero V i) = .ok (bytes i)) ∧
      ∀ (rent : solana_rent.Rent) (images : Fin 11 → Slice U8) (g : Fin 11 → Guard14)
        (r : Fin 11 → Release14)
        (lamports : PoolCellLamports) (back : Fin 11 → solana_account_info.AccountInfo → Unit)
        (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
        (sourceCopy vaultCopy : account_write.AccountCopyV1) (p v ab q : U8),
      Function.Injective (fun i : Fin 11 => (a i.val).key) → Function.Injective g →
      Function.Injective (fun i : Fin 11 => (a i.val).data) →
      ObsConsistent34 pool token loader system nativeLoader authority zero rent a V bytes images g r lamports
        back inputs prefixBytes sourceCopy vaultCopy p v ab q := by
  obtain ⟨zero,zeroCtor,zeroBytes⟩ := fixed.2.1.2 (Array.repeat 32#usize (0#u8))
  obtain ⟨bytes,returned,checked⟩ := key_assignments_from_totality14 fixed.2.1 total
    (KeyRoles14 token authority zero V)
  have last : bytes 6 = Array.repeat 32#usize (0#u8) := by
    have h := returned 6
    simp only [KeyRoles14] at h
    exact Result.ok_injective (h.symm.trans zeroBytes)
  refine ⟨zero,bytes,zeroCtor,last,returned,?_⟩
  intro rent images g r lamports back inputs prefixBytes sourceCopy vaultCopy p v ab q unique guards cells
  exact ⟨borrow_assignments34 a images g r unique guards cells,checked,
    pda_assignments30 pool authority V a inputs.master.identity.asset_mint inputs.lane.master (bytes 0) (bytes 1)
      inputs.lane.lane_id inputs.master.bump inputs.lane.bump p v ab q,
    other_assignments34 token loader system nativeLoader rent a V images lamports back inputs prefixBytes
      sourceCopy vaultCopy unique⟩

/-- Writes of the handler: the lane borrow and the two primitive write observations
(the next page's borrow is the one of the preparation). -/
def ObsWrite34 (a : Nat → solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1)
    (prefixBytes : Array U8 96#usize) (laneImage : Array U8 768#usize)
    (gL : core.cell.Ref (Slice U8))
    (rL : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok gL,rL) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref gL = .ok (Array.to_slice laneImage) ∧
  account_write.write_account_data_v1 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) =
    .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 3) 0#usize 96#usize (Array.to_slice prefixBytes) = .ok (.Ok ())

/-- The complete list of primitive observations of the program-owned rollover handler,
grouped by source stage. -/
def Obs34 (pool token loader system nativeLoader vaultAuthority : solana_pubkey.Pubkey)
    (rent : solana_rent.Rent) (a : Nat → solana_account_info.AccountInfo)
    (V : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes laneBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (pageBump0 pageBump vaultBump authorityBump : U8)
    (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
    (inputs : pair_forest.DepositInputsV1) (prefixBytes : Array U8 96#usize)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1)
    (g : Fin 11 → Guard14) (r : Fin 11 → Release14)
    (back : Fin 11 → solana_account_info.AccountInfo → Unit) : Prop :=
  ObsLoad28 pool a inputs.master inputs.lane masterImage laneImage (g 0) (g 1) (r 0) (r 1) ∧
  ObsSelect34 pool a laneBytes ZeroDigest11 inputs.lane.tree.root pageBump0 pageBump (g 2) (g 3) (r 2) (r 3) ∧
  ObsPlan14 pool token loader vaultAuthority V poolBytes mint tokenBytes sourceAuthorityBytes
    vaultAuthorityBytes vaultBump authorityBump base (fun i => g (TokenIndex30 i)) (fun i => r (TokenIndex30 i)) ∧
  ObsSettle14 token V cells lamports base (Head14 mint sourceAuthorityBytes)
    (Head14 mint vaultAuthorityBytes) (fun i : Fin 8 => back (BackMap30 i)) ∧
  ObsPrepare34 rent a (g 3) (r 3) (lamports (a 3).lamports) ∧
  ObsWrite34 a inputs prefixBytes laneImage (g 1) (r 1) ∧
  (∀ j, j < 11 → solana_account_info.AccountInfo.data_len (a j) = .ok (Slice.len (cells (a j).data))) ∧
  (∀ j, j < 11 → solana_account_info.AccountInfo.data_is_empty (a j) = .ok (decide ((cells (a j).data).val = []))) ∧
  (∀ j, j < 11 → solana_account_info.AccountInfo.impl.lamports (a j) = .ok (lamports (a j).lamports)) ∧
  processor.runtime_stack_height_v1 = .ok (1#usize) ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok (1#usize) ∧
  solana_sdk_ids.system_program.id = .ok system ∧
  solana_sdk_ids.native_loader.id = .ok nativeLoader ∧
  vault.is_native_sol_identity_v1 inputs.master.identity = .ok false

def HandlerSuccess34 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) : Prop :=
  pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry30 a) OneData10 rent runtime =
    .ok (.Ok (),runtimeOut)

#print axioms borrow_assignments34
#print axioms other_assignments34
#print axioms obs_consistent34
end AspisRefine.BorrowFix34
end
