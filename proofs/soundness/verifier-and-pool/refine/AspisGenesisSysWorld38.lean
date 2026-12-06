import AspisGenesisSysWrite38

/-! Round 38. The physical world of the genesis execution with a System-created page:
the entry state from the ten supplied infos (`EntryWorld28`), the state after the one
System `create_account` call (the page created, the payer debited), the Token settlement
post-state, the lane write and the page-prefix write, the execution tree, and the handler
composition for the created-page preparation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix38
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The data of one genesis execution tree: supplied accounts, the plan/settlement view
`V`, the cell tables, the background bank, the created page and amounts, and the images and
instruction. -/
structure Ctx38 where
  pool : solana_pubkey.Pubkey
  token : solana_pubkey.Pubkey
  a : Nat → solana_account_info.AccountInfo
  V : Fin 8 → solana_account_info.AccountInfo
  cells : PoolCellBytes
  lamports : PoolCellLamports
  base : account_write.AccountCopyV1
  rest : PhysicalAccountState
  lam : U64
  required : U64
  sourceHead : Array U8 64#usize
  vaultHead : Array U8 64#usize
  next : Array U8 768#usize
  prefixBytes : Array U8 128#usize
  ix : solana_instruction.Instruction

/-- The view window is the Token window of the entry table. -/
def Window38 (a : Nat → solana_account_info.AccountInfo) (V : Fin 8 → solana_account_info.AccountInfo) : Prop :=
  V 3 = a 3 ∧ V 4 = a 4 ∧ V 5 = a 5 ∧ V 6 = a 6 ∧ V 7 = a 7

def b38 (c : Ctx38) : PhysicalAccountState := EntryWorld28 c.a c.cells c.lamports c.rest

/-- State after the System call: the page created, the payer debited. -/
def b'38 (c : Ctx38) : PhysicalAccountState := fun key =>
  if key = (c.a 2).key then CreatedPage30 c.pool c.lam
  else if key = (c.a 8).key then
    {b38 c key with copied_lamports := U64.wrapping_sub (b38 c key).copied_lamports c.required}
  else b38 c key

def c38 (c : Ctx38) : PhysicalAccountState :=
  CopiesPost10 c.V (b'38 c) (SourceCopy10 c.token c.V c.cells c.lamports c.base c.sourceHead)
    (VaultCopy10 c.token c.V c.cells c.lamports c.base c.vaultHead)

def w1_38 (c : Ctx38) : PhysicalAccountState :=
  Splice10 (c.a 1) 0#usize 768#usize (Array.to_slice c.next) (c38 c)

def w2_38 (c : Ctx38) : PhysicalAccountState :=
  Splice10 (c.a 2) 0#usize 128#usize (Array.to_slice c.prefixBytes) (w1_38 c)

def sysCall38 (c : Ctx38) : Execution21 :=
  .call c.ix (SystemInfos26 (layout26 .genesis) c.a) [(c.a 8).key,(c.a 2).key] (b38 c) (b'38 c) true
    (.atom (b38 c) (b'38 c))

def tokenCall38 (c : Ctx38) : Execution21 :=
  .call (Plan14 c.token c.V).instruction (Settle26 (layout26 .genesis) c.a) [(c.a 5).key] (b'38 c) (c38 c) true
    (.atom (b'38 c) (c38 c))

/-- The execution tree of the genesis deposit with a System-created page: System create
call, Token call, the lane write, the page-prefix write. -/
def GenesisSysRoot38 (c : Ctx38) : Execution21 :=
  .call (EntryInstruction28 c.pool c.a) (Entry26 (layout26 .genesis) c.a) [] (b38 c) (w2_38 c) true
    (Body26 [sysCall38 c] (tokenCall38 c) (.seq (.atom (c38 c) (w1_38 c)) (.atom (w1_38 c) (w2_38 c))))

theorem handler_genesis_system38 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtime1 runtimeOut : R)
    (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
    (created : Usize)
    (load : pair_forest.load_deposit_inputs_v1 pool (Entry28 a) data = .ok (.Ok inputs))
    (notNative : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false)
    (select : pair_forest.select_deposit_page_mode_v1 pool (Entry28 a) (a 1) (a 2)
      inputs.lane inputs.append.root_sequence false =
      .ok (.Ok (.FreshGenesis .CreateOrAllocateSystemOwned bump,3#usize,10#usize)))
    (planOk : pair_forest.plan_deposit_transfer_v1 pool (Entry28 a) inputs 3#usize 10#usize false rent = .ok (.Ok (.Spl plan)))
    (prepare : pair_forest.prepare_deposit_writable_page_v1 inst pool (Entry28 a) (a 1) (a 2)
      (.FreshGenesis .CreateOrAllocateSystemOwned bump) false 3#usize rent runtime =
      .ok (.Ok (2#usize,some created,none),runtime1))
    (settle : pair_forest.settle_deposit_transfer_v1 inst pool runtime1 (Entry28 a) 3#usize (.Spl plan) =
      .ok (.Ok (),runtimeOut))
    (writes : pair_forest.write_deposit_accounts_v1 (Entry28 a) 2#usize (some created)
      (.FreshGenesis .CreateOrAllocateSystemOwned bump) inputs = .ok (.Ok ())) :
    pair_forest.process_pair_forest_deposit_with_runtime_v1 inst pool (Entry28 a) data rent runtime =
      .ok (.Ok (),runtimeOut) := by
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1
  simp only [load,bind_ok]
  simp only [entry28_lane,entry28_page,notNative,bind_ok,select]
  simp only [uncurry_apply_pair,bind_tc_eq,bind_ok]
  rw [planOk]
  simp only [bind_ok]
  rw [prepare]
  simp only [bind_ok,pair_forest.adjust_deposit_transfer_plan_v1]
  simp only [uncurry_apply_pair,bind_tc_eq,bind_ok]
  rw [settle]
  simp only [bind_ok]
  simp only [uncurry_apply_pair,bind_tc_eq,bind_ok]
  rw [writes]
  simp only [bind_ok]

#print axioms handler_genesis_system38
end AspisRefine.BorrowFix38
end
