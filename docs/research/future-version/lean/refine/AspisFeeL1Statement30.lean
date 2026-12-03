import AspisFeeL1Physical30
import AspisWithdrawLayer1Statement25


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.FeeL1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open AspisRefine.BorrowFix25

/-- Layer 1 of the fee withdrawal. The first Token call is the withdrawal transfer (vault 12 to
destination 13, amount = request amount x unit); the second is the fee transfer (vault 12 to
fee payout 16, amount = fee x unit). The effective receipts of the root are exactly those two
Pool-signed Token instructions, in that order. -/
def FeeLayer1Conclusion30 (pool token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) (root : Execution21) (depth : Usize) : Prop :=
  LocalPhysical10 pool token (a 12).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan fplan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (masterBytes : Array U8 32#usize) (raw : vault.LegacyWithdrawalTransferPlanV1)
    (fee : U32) (payoutBytes : Array U8 32#usize),
    SourceSites19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append ∧
    inputs.request.public = .Withdrawal pub ∧
    plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧ plan.mint = (a 11).key ∧
    plan.destination = (a 13).key ∧ plan.authority = (a 14).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = pub.amount.val * unit.val) ∧ 0 < plan.amount.val ∧
    TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key plan.amount plan.decimals = .ok plan.instruction ∧
    instructionOp3 (plan.instruction,[pool]) = some (.transfer (a 12).key (a 13).key plan.amount.val) ∧
    pair_forest.terminal_fee_v1 inputs.request = .ok (fee,payoutBytes) ∧ 0 < fee.val ∧
    pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) inputs.master inputs.request 11#usize inputs.hints true false rent =
      .ok (.Ok (.Spl raw)) ∧ FeeAdjusted27 (some plan) raw (some fplan) ∧
    fplan.instruction.program_id = token ∧ fplan.vault = (a 12).key ∧ fplan.mint = (a 11).key ∧
    fplan.destination = (a 16).key ∧ fplan.authority = (a 14).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals fplan.decimals = .ok (.Ok unit) ∧ fplan.amount.val = fee.val * unit.val) ∧ 0 < fplan.amount.val ∧
    TransferChecked10 token (a 12).key (a 11).key (a 16).key (a 14).key fplan.amount fplan.decimals = .ok fplan.instruction ∧
    instructionOp3 (fplan.instruction,[pool]) = some (.transfer (a 12).key (a 16).key fplan.amount.val) ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool]),(fplan.instruction,[pool])] ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
    solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
    solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes fplan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
    solana_pubkey.Pubkey.create_program_address
      (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
    ∃ (reported : solana_pubkey.Pubkey) (returnedBytes : alloc.vec.Vec U8) (program : Array U8 32#usize),
      RegisteredProgram25 inputs.master.verifier_policy (V19 a) program ∧
      VerifierConclusion25 (V19 a) dispatch reported returnedBytes program ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok verified.authenticated.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 returnedBytes.deref =
        .ok (.Ok verified.authenticated.value)

def FeeStatement30 : Prop :=
  AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24 →
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  FeeAntecedent19 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n →
  FeeLayer1Conclusion30 pool token a data slot rent runtime runtimeOut root depth

theorem withdraw_fee_layer1_30 : FeeStatement30 := by
  intro thenRow pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n h
  have physical := physical19 h thenRow
  have one := depth19 h
  obtain ⟨inputs,header,marker,plan,fplan,verified,dispatch,append,pub,masterBytes,raw,fee,payout,source,publicEq,values,feeEq,feeValues,plannedF,adj,keyBytes,authorityCreate,fauthorityCreate,vaultCreate⟩ := source_values19 h thenRow
  rcases values with ⟨program,vaultEq,mint,destination,authority,amount,positive,built,operation⟩
  rcases feeValues with ⟨feePositive,fprogram,fvaultEq,fmint,fdestination,fauthority,famount,fpositive,fbuilt,foperation⟩
  rcases h with ⟨fixed,dataEq,tag,different,verifierPool,verifierToken,unique,laneOwner,pageOwner,markerOwner,
    samePage,markerZero,nonnative,carried,entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,
    reached,height,topSdk,accepted,topOne,allSuccess,handler⟩
  obtain ⟨b,v,c,d,w1,w2,w3,w4,tokenBody,feeBody,ix,masterBytes',entryProgram,keyBytes',shape,readOnly,tokenRows,feeRows,wl,wr,wf,wm⟩ :=
    sites inputs header marker plan fplan verified dispatch append source
  have invoked := invoke_at_source19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append source
  obtain ⟨reported,returnedBytes,selected,reportedEq,callOk,allocated,decoded⟩ :=
    verifier_return24 (V19 a) dispatch verified.authenticated fixed clones invoked
  obtain ⟨vp,keyOf,registered⟩ := dispatch_registered25 fixed.2.2.2.2.2.2.1 pool (V19 a) inputs slot dispatch source.2.2.2.1
  have receipts : scopedReceipts16 token [] root = [(plan.instruction,[pool]),(fplan.instruction,[pool])] := by
    rw [shape]
    simp [scopedReceipts16,Body19,entryProgram,program,fprogram,VerifierInstruction18,selected,different,verifierToken]
  exact ⟨physical,one,inputs,header,marker,plan,fplan,verified,dispatch,append,pub,masterBytes,raw,fee,payout,
    source,publicEq,program,vaultEq,mint,destination,authority,amount,positive,built,
    transfer_operation24 _ _ _ _ _ _ _ _ [pool] built,feeEq,feePositive,plannedF,adj,
    fprogram,fvaultEq,fmint,fdestination,fauthority,famount,fpositive,fbuilt,
    transfer_operation24 _ _ _ _ _ _ _ _ [pool] fbuilt,receipts,keyBytes,authorityCreate,fauthorityCreate,vaultCreate,
    reported,returnedBytes,vp,registered,⟨selected,keyOf,reportedEq,callOk,rfl,rfl,rfl⟩,allocated,decoded⟩

#print axioms withdraw_fee_layer1_30

end AspisRefine.FeeL1
end
