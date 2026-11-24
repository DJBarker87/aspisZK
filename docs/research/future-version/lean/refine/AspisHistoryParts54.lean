import AspisHistoryThread54
import AspisWorldAgreement54
import AspisDepositClass54
import AspisWithdrawV1Class54
import AspisLaneDigest53

/-! Round 54, part 3b. The two roots' receipts and the vault records at the four states.

`receipts_dep54`: the effective receipts of the deposit root `WitnessRoot10 ..` are the one Token call of the chosen instruction under the Pool call. `receipts_wd54`: those of the withdrawal root
`WitnessRoot22 ..` are the one Token call of the plan's instruction (the selected verifier's call, a program other than Token, has an empty body and no receipt). `contribution_dep54` /
`contribution_wd54`: with the decoded one-unit transfer `src -> dst`, the contribution to a vault `key` of a Pool-ancestry Token call is `(1,0,0)` when `key = dst ≠ src` and `(0,1,0)` when
`key = src ≠ dst` (the definition of `contribution4`; nothing is evaluated). `vault_amount_put54`: the amount of a record whose data is the image `TokenImage10 .. n`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix54
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix44
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultCons.Sequence17
open AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix22
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix51
attribute [local instance] Classical.propDecidable

theorem receipts_dep54 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (headS headV : Array U8 64#usize) (lane : Array U8 768#usize) (rootBytes : Array U8 32#usize)
    (different : pool ≠ token) (prog : (Chosen10 pool token a lane rootBytes).1.program_id = token) :
    scopedReceipts16 token [] (WitnessRoot10 pool token a cells lamports base rest headS headV lane rootBytes) =
      [((Chosen10 pool token a lane rootBytes).1,[pool])] := by
  have notToken : (EntryInstruction10 pool a).program_id ≠ token := by
    intro h; exact different h
  simp [WitnessRoot10,Body10,scopedReceipts16,EntryInstruction10,different,prog]

theorem receipts_wd54 (pool token : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (wire : Slice U8) (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1) (v d : account_write.AccountCopyV1)
    (different : pool ≠ token) (verifierToken : dispatch.selected_verifier ≠ token)
    (prog : plan.instruction.program_id = token) :
    scopedReceipts16 token [] (WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v d) =
      [(plan.instruction,[pool])] := by
  simp [WitnessRoot22,Body18,scopedReceipts16,EntryInstruction22,VerifierInstruction18,different,prog,verifierToken]

theorem contribution_dep54 (pool token src dst : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (prog : ix.program_id = token) (op : instructionOp3 (ix,[]) = some (AmountOp3.transfer src dst 1)) (ne : src ≠ dst) :
    contribution4 pool token dst (ix,[pool]) = (1,0,0) := by
  have h0 : instructionOp3 (ix,[pool]) = instructionOp3 (ix,[]) := rfl
  have flow : decodedFlow4 (ix,[pool]) = some (false,some src,dst,1) := by simp [decodedFlow4,h0,op]
  simp [contribution4,flow,prog,ne]

theorem contribution_wd54 (pool token src dst : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (prog : ix.program_id = token) (op : instructionOp3 (ix,[]) = some (AmountOp3.transfer src dst 1)) (ne : src ≠ dst) :
    contribution4 pool token src (ix,[pool]) = (0,1,0) := by
  have h0 : instructionOp3 (ix,[pool]) = instructionOp3 (ix,[]) := rfl
  have flow : decodedFlow4 (ix,[pool]) = some (false,some src,dst,1) := by simp [decodedFlow4,h0,op]
  simp [contribution4,flow,prog,ne,Ne.symm ne]

theorem vault_amount_put54 (base : account_write.AccountCopyV1) (token : solana_pubkey.Pubkey)
    (headBytes : Array U8 64#usize) (n : U8) (x : account_write.AccountCopyV1)
    (same : x.copied_data.deref = (TokenImage10 base token headBytes n).copied_data.deref) :
    vaultAmount1 x = some n.val := amount_from_data10 x base token headBytes n same

#print axioms receipts_dep54
#print axioms receipts_wd54
#print axioms contribution_dep54
#print axioms contribution_wd54
#print axioms vault_amount_put54
end AspisRefine.BorrowFix54
end
