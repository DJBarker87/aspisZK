import AspisGenesisWrite29

/-! Round 29. The antecedent of the genesis clauses, the source stages derived
from it, the transfer plan facts on the eight-account view, and the shape of
the execution tree. The antecedent is `Antecedent26 .genesis` unchanged, with
one added conjunct that restricts the preparation to the program-owned page:
the page's entry owner is the pool. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix29
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The page is owned by the pool at the entry state (the right disjunct of
`PageFresh26`; the left disjunct, a system-owned empty page, is the
System-call preparation and is outside this round). -/
def PageProgramOwned29 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  (root.pre (a 2).key).copied_owner = pool

/-- `Antecedent26 .genesis` with the program-owned page restriction. -/
def Antecedent29
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) : Prop :=
  Antecedent26 .genesis pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top ∧
  PageProgramOwned29 pool a root

theorem entry_index29 (a : Nat → solana_account_info.AccountInfo) (i : Nat) (h : i < 10) :
    Slice.index_usize (Entry26 (layout26 .genesis) a) (Usize.ofNatCore i (by scalar_tac)) = .ok (a i) := by
  rw [entry26_defeq28]
  exact entry28_index a i h

/-- Length read at the emitted helper is linked to this invocation's entry. -/
theorem entry_length29 (accounts : Slice solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (root : Execution21) (info : solana_account_info.AccountInfo) (index len : Usize)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells accounts root)
    (member : Slice.index_usize accounts index = .ok info)
    (read : pair_forest.account_data_len_v1 info = .ok (.Ok len)) :
    len.val = (root.pre info.key).copied_data.deref.val.length := by
  unfold pair_forest.account_data_len_v1 at read
  accepted_steps read
  all_goals
    have same := carried info _ _ _ (by assumption) (by assumption)
    have physical := entry _ _ member
    have equal := core.result.Result.Ok.inj (Result.ok_injective read)
    subst len
    rw [Slice.len_val,same,physical]

/-- The source stages and write facts, all from the one handler success. -/
theorem stages29
    (pool token system : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize)
    (h : Antecedent29 pool token system a data rent runtime runtimeOut cells lamports root entryIx depth top) :
    ∃ (inputs : pair_forest.DepositInputsV1) (bump : U8) (plan : vault.LegacyDepositTransferPlanV1)
      (prefixBytes : Array U8 128#usize) (laneLen pageLen : Usize),
      pair_forest.load_deposit_inputs_v1 pool (Entry28 a) data = .ok (.Ok inputs) ∧
      pair_forest.select_deposit_page_mode_v1 pool (Entry28 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false =
        .ok (.Ok (.FreshGenesis .ProgramOwnedZeroed bump,3#usize,10#usize)) ∧
      (∃ r, pair_forest.plan_deposit_transfer_v1 pool (Entry28 a) inputs 3#usize 10#usize false r = .ok (.Ok (.Spl plan))) ∧
      history.new_root_page_prefix_two_v1 (a 1).key 0#u64 0#u64 inputs.lane.tree.root
        inputs.append.root = .ok prefixBytes ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 2) = .ok (.Ok pageLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (128#usize).val ∧
        (128#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (128#usize).val ≤ pageLen.val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 2) 0#usize 128#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) := by
  obtain ⟨h26,pageOwned⟩ := h
  rcases h26 with ⟨fixed,dataEq,different,systemId,distinct,modeEntry,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have handler' : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool (Entry28 a) data rent runtime =
      .ok (.Ok (),runtimeOut) := handler
  have ownerInfo : (a 2).owner = pool := by
    have member := entry_index29 a 2 (by decide)
    have := entryOwner _ _ member
    rw [← this]
    exact pageOwned
  obtain ⟨inputs,is_native,mode,start,count,plan,idx,len,upd,runtime1,loaded,hnat,selected,planned,prepared,written⟩ :=
    handler_decompose29 pool a data rent runtime runtimeOut handler'
  have countEq := plan_count29 pool a inputs start count is_native rent plan planned
  subst count
  obtain ⟨bump,hm,hs,hn⟩ := select_ten29 fixed.1 pool (Entry28 a) (a 1) (a 2) ownerInfo inputs.lane
    inputs.append.root_sequence is_native mode start selected
  subst hm hs hn
  obtain ⟨p,rfl⟩ := plan_spl29 pool a inputs rent plan planned
  obtain ⟨hi,hl⟩ := prepare_zeroed_inv29 solana pool (Entry28 a) (a 1) (a 2) bump false 3#usize rent runtime runtime1 idx len upd prepared
  subst hi hl
  obtain ⟨prefixBytes,laneLen,pageLen,prefixOk,laneRead,pageRead,laneFit,pageFit,laneWrite,pageWrite⟩ :=
    write_genesis_inv29 a inputs bump written
  exact ⟨inputs,bump,p,prefixBytes,laneLen,pageLen,loaded,selected,⟨rent,planned⟩,prefixOk,laneRead,pageRead,
    laneFit,pageFit,laneWrite,pageWrite⟩

/-- The transfer plan of the ten-account slice is the plan of the eight-account view. -/
theorem plan_identity29 (pool : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (fixed : Fixed10) (distinct : Distinct28 a)
    (inputs : pair_forest.DepositInputsV1) (plan : vault.LegacyDepositTransferPlanV1)
    (success : ∃ r, pair_forest.plan_deposit_transfer_v1 pool (Entry28 a) inputs 3#usize 10#usize false r = .ok (.Ok (.Spl plan))) :
    vault.plan_legacy_deposit_transfer_from_identity_v1 pool (a 0).key inputs.master.identity
      (TokenSlice10 (View8 a)) inputs.amount = .ok (.Ok plan) := by
  obtain ⟨r, success⟩ := success
  have scan := unique_ten28 a distinct fixed.1 fixed.2.1
  have scan8 := AspisRefine.BorrowFix14.unique_eight14 (View8 a) (distinct28_view8 a distinct) fixed.1 fixed.2.1
  rw [plan_reduce28 pool a inputs r scan scan8] at success
  exact plan_identity16 pool (View8 a) inputs plan ⟨r, success⟩

/-- Plan fields and complete TransferChecked instruction, and the vault PDA. -/
theorem plan_facts29 (pool token : solana_pubkey.Pubkey) (a : Nat → solana_account_info.AccountInfo)
    (fixed : Fixed10) (distinct : Distinct28 a)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (inputs : pair_forest.DepositInputsV1) (plan : vault.LegacyDepositTransferPlanV1)
    (success : ∃ r, pair_forest.plan_deposit_transfer_v1 pool (Entry28 a) inputs 3#usize 10#usize false r = .ok (.Ok (.Spl plan))) :
    plan.instruction.program_id = token ∧
    plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧ plan.vault = (a 6).key ∧
    plan.authority = (a 5).key ∧ (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
    TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key plan.amount plan.decimals = .ok plan.instruction ∧
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump) := by
  have inner := plan_identity29 pool a fixed distinct inputs plan success
  have view := distinct28_view8 a distinct
  obtain ⟨program,src,mint,dst,auth,amount,wire⟩ :=
    identity_token16 pool token (View8 a) inputs.master.identity inputs.amount plan view fixed tokenId inner
  exact ⟨program,src,mint,dst,auth,amount,wire,
    identity_vault16 pool (View8 a) inputs.master.identity inputs.amount plan view fixed.1 inner⟩

#print axioms entry_index29
#print axioms entry_length29
#print axioms stages29
#print axioms plan_identity29
#print axioms plan_facts29
end AspisRefine.BorrowFix29
end
