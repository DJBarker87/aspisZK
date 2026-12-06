import AspisWithdrawMarkerValue21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The already allocated zero marker rechecks the same account and only
observes its lamports and Rent exemption. No allocation CPI is selected. -/
theorem marker_ready21 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (image : Array U8 208#usize)
    (seed : Array U8 32#usize) (masterSeeds : Slice (Slice U8))
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : U64) (g : Guard14) (r : Release14)
    (owner : (a 4).owner = pool) (signer : (a 4).is_signer = false)
    (writable : (a 4).is_writable = true) (executable : (a 4).executable = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok g,r))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice (zeroBytes3 (208#usize))))
    (balance : solana_account_info.AccountInfo.impl.lamports (a 4) = .ok lamports)
    (exempt : solana_rent.Rent.is_exempt rent lamports 208#usize = .ok true) :
    processor.create_pair_forest_nullifier_marker_if_needed_v1 solana runtime pool (a 0) masterSeeds
      (a 4) (a 5) (a 6) ⟨.PopulateProgramOwnedZeroed,seed,image⟩ rent =
      .ok (.Ok (⟨.PopulateProgramOwnedZeroed,seed,image⟩,none),runtime) := by
  have zero := marker_zero20 fixed pool (a 4) g r owner signer writable executable borrow read
  simp [processor.create_pair_forest_nullifier_marker_if_needed_v1,
    nullifier.PlannedPairForestNullifierMarkerV1.impl.preparation,
    nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1.eq,
    nullifier.NullifierMarkerPreparationV1.read_discriminant,
    nullifier.recheck_pair_forest_nullifier_marker_v1,zero,
    core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    balance,exempt,aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

/-- Source-order prepare adapter. Its local stage premises are discharged
by the relative joint witness; they are excluded from Closed and Obs. -/
theorem prepare_from_plan21 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (pub : WithdrawalPublic18) (header : history.RootPageHeaderV1)
    (image : Array U8 208#usize) (seed : Array U8 32#usize)
    (plan : vault.LegacyWithdrawalTransferPlanV1)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (masterBytes : Array U8 32#usize)
    (request : inputs.request.public = .Withdrawal pub)
    (bytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes)
    (notNative : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false)
    (layout : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.has_fee false inputs.hints =
      .ok (.Ok (Layout18 header)))
    (payer : processor.require_payer_and_system_program (a 5) (a 6) = .ok (.Ok ()))
    (marker : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool (a 4)
      (MarkerValue20 masterBytes inputs pub) = .ok (.Ok ⟨.PopulateProgramOwnedZeroed,seed,image⟩))
    (planned : pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
      11#usize inputs.hints false rent = .ok (.Ok (some (.Spl plan))))
    (g : Guard14) (r : Release14) (lamports : U64)
    (owner : (a 4).owner = pool) (signer : (a 4).is_signer = false)
    (writable : (a 4).is_writable = true) (executable : (a 4).executable = false)
    (borrow : solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok g,r))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref g = .ok (Array.to_slice (zeroBytes3 (208#usize))))
    (balance : solana_account_info.AccountInfo.impl.lamports (a 4) = .ok lamports)
    (exempt : solana_rent.Rent.is_exempt rent lamports 208#usize = .ok true)
    (hasFee : inputs.has_fee = false)
    (carrier : pair_forest.require_delivery_carrier_v1 pool (a 17) inputs.request = .ok (.Ok ())) :
    pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (Layout18 header,⟨.PopulateProgramOwnedZeroed,seed,image⟩,some (.Spl plan),none,none),runtime) := by
  have ready := marker_ready21 fixed pool a image seed
    (MasterSeeds12 inputs.master.identity.asset_mint inputs.master.bump) rent runtime lamports g r
    owner signer writable executable borrow read balance exempt
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at4 : Slice.index_usize (Entry18 a) 4#usize = .ok (a 4) := by simp [Entry18,Slice.index_usize]
  have at5 : Slice.index_usize (Entry18 a) 5#usize = .ok (a 5) := by simp [Entry18,Slice.index_usize]
  have at6 : Slice.index_usize (Entry18 a) 6#usize = .ok (a 6) := by simp [Entry18,Slice.index_usize]
  have at17 : Slice.index_usize (Entry18 a) 17#usize = .ok (a 17) := by simp [Entry18,Slice.index_usize]
  simp only [MasterSeeds12] at ready
  simp only [MarkerValue20] at marker
  rw [hasFee] at layout
  simp [pair_forest.prepare_terminal_marker_v1,pair_forest.plan_terminal_fee_after_withdrawal_v1,
    at0,notNative,layout,Layout18,at4,at5,at6,at17,carrier,hasFee,payer,request,bytes,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.transition_kind,
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier,
    marker,planned,ready,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms marker_ready21
#print axioms prepare_from_plan21
end AspisRefine.BorrowFix21
end
