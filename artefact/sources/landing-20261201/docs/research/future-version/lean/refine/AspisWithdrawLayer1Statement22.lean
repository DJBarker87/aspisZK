import AspisWithdrawRelativeWitness22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment AspisRefine.Pool.VaultCons
open AspisRefine.Pool.VaultCons.Hybrid16
def WithdrawLayer1Statement22 : Prop :=
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  WithdrawAntecedent18 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n →
  LocalPhysical10 pool token (a 12).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (masterBytes : Array U8 32#usize),
    SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
    inputs.request.public = .Withdrawal pub ∧
    plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧ plan.mint = (a 11).key ∧
    plan.destination = (a 13).key ∧ plan.authority = (a 14).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = pub.amount.val * unit.val) ∧ 0 < plan.amount.val ∧
    TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    instructionOp3 (plan.instruction,[pool]) = some (.transfer (a 12).key (a 13).key plan.amount.val) ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
    solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
    solana_pubkey.Pubkey.create_program_address
      (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
    ∃ (reported : solana_pubkey.Pubkey) (returnedBytes : alloc.vec.Vec U8)
      (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      VerifierConclusion22 a dispatch reported returnedBytes entry ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok verified.authenticated.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 returnedBytes.deref =
        .ok (.Ok verified.authenticated.value)

abbrev Statement22 := WithdrawLayer1Statement22

/-- The new conclusion exposes the registered callee, exact instruction,
reported setter, outcome and decoded bytes for the same call. It preserves
the old antecedent and every old conclusion clause. Neither Layer 1
proposition is asserted proved by this statement-level projection. -/
theorem statement22_to18 (layer1 : Statement22) : Statement18 := by
  intro pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n antecedent
  obtain ⟨physical,depthOne,inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,program,vaultEq,mint,destination,authority,amount,positive,built,operation,
    receipts,keyBytes,authorityCreate,vaultCreate,_⟩ :=
      layer1 pool token a data slot rent runtime runtimeOut cells lamports root entryIx depth top n antecedent
  exact ⟨physical,depthOne,inputs,header,marker,plan,verified,dispatch,append,pub,masterBytes,
    source,publicEq,program,vaultEq,mint,destination,authority,amount,positive,built,operation,
    receipts,keyBytes,authorityCreate,vaultCreate⟩

/-- Every meta sent at the selected verifier call is read-only. -/
theorem verifier_metas_readonly22 (a : Fin 18 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) :
    ∀ accountMeta ∈ (VerifierInstruction18 a dispatch).accounts.val, accountMeta.is_writable = false := by
  intro accountMeta member
  simp only [VerifierInstruction18,alloc.vec.Vec.val,Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

#print axioms WithdrawLayer1Statement22
#print axioms statement22_to18
#print axioms verifier_metas_readonly22

end AspisRefine.BorrowFix22
end
