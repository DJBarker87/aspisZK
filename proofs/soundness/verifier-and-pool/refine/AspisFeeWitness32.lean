import AspisFeeRoot32

/-! Round 10, step 4 (part). The root execution of a fee withdrawal and its site rows.

`WitnessRoot32` is the `Body19` tree: the readonly verifier call (state unchanged), the withdrawal
Token call from the entry world `b` to `c` (vault 2 to 1, destination 0 to 1), the fee Token call
from `c` to `e` (vault 1 to 0, payout 0 to 1), then the four direct writes, as `WitnessRoot22` does for
one call. `witness_sites32` proves `AtSuccessfulSites19` for it from the one actual source tuple and
the two signed-copy observations; `witness_runtime32` gives the stack-height and success rows. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix6Corrected AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.FeeL1
attribute [local instance] Classical.propDecidable

def WitnessRoot32 (pool : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (wire : Slice U8) (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (plan fplan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1) (v1 d1 v2 p2 : account_write.AccountCopyV1) : Execution21 :=
  let b := EntryWorld32 a cells lamports rest
  let c := Post32 (a 12).key (a 13).key b v1 d1
  let e := Post32 (a 12).key (a 16).key c v2 p2
  let w1 := Splice10 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) e
  let w2 := Splice10 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1
  let w3 := Splice10 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2
  let w4 := Splice10 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3
  .call (EntryInstruction32 pool a wire) (Entry19 a) [] b w4 true
    (Body19 (VerifierInstruction18 (V19 a) dispatch) plan.instruction fplan.instruction a [(a 14).key]
      b b c e w1 w2 w3 w4 (.atom b c) (.atom c e))

theorem witness_runtime32 (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (wire : Slice U8)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (plan fplan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1) (v1 d1 v2 p2 : account_write.AccountCopyV1)
    (height : processor.runtime_stack_height_v1 = .ok 1#usize) :
    let root := WitnessRoot32 pool a wire cells lamports rest dispatch plan fplan verified marker append v1 d1 v2 p2
    ReachedInvocation [root] 0 (EntryInstruction32 pool a wire) (Entry19 a) root ∧
    AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
      [root] 0 (EntryInstruction32 pool a wire) (Entry19 a) root 1#usize ∧ AllCallsSucceeded root := by
  dsimp only
  refine ⟨⟨rfl,[],_,_,true,_,rfl⟩,fun _ => height,?_⟩
  simp [WitnessRoot32,Body19,AllCallsSucceeded]

theorem witness_sites32 (pool token : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (rest : PhysicalAccountState) (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan fplan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1) (v1 d1 v2 p2 : account_write.AccountCopyV1) (master : Array U8 32#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (source : SourceSites19 pool a wire slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append)
    (bytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (planEq : plan = WPlan32 token a inputs.hints.vault_authority)
    (fplanEq : fplan = FPlan32 token a inputs.hints.vault_authority)
    (sdkW : account_write.invoke_signed_copy_two_v1 plan.instruction (Settlement18 (V19 a))
      (SignedSeeds18 master plan.authority_bump) 0#usize 2#usize = .ok (.Ok (v1,d1)))
    (sdkF : account_write.invoke_signed_copy_two_v1 fplan.instruction (FeeSettlement19 a)
      (SignedSeeds18 master fplan.authority_bump) 0#usize 2#usize = .ok (.Ok (v2,p2)))
    (preV : vaultAmount1 (EntryWorld32 a cells lamports rest (a 12).key) = some 2)
    (preD : vaultAmount1 (EntryWorld32 a cells lamports rest (a 13).key) = some 0)
    (preP : vaultAmount1 (EntryWorld32 a cells lamports rest (a 16).key) = some 0)
    (post1V : vaultAmount1 v1 = some 1) (post1D : vaultAmount1 d1 = some 1)
    (post2V : vaultAmount1 v2 = some 0) (post2P : vaultAmount1 p2 = some 1)
    (n1 : NonNative3 token v1) (n2 : NonNative3 token d1) (n3 : NonNative3 token v2) (n4 : NonNative3 token p2) :
    AtSuccessfulSites19 pool token a wire slot rent runtime runtimeOut
      (WitnessRoot32 pool a wire cells lamports rest dispatch plan fplan verified marker append v1 d1 v2 p2) := by
  intro i h m p f z ds ap sites
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := source_sites_unique32 pool a wire slot rent runtime runtimeOut
    inputs i header h marker m plan p fplan f verified z dispatch ds append ap source sites
  have d1213 : (a 12).key ≠ (a 13).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have d1216 : (a 12).key ≠ (a 16).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have d1316 : (a 13).key ≠ (a 16).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  let b := EntryWorld32 a cells lamports rest
  let c := Post32 (a 12).key (a 13).key b v1 d1
  let e := Post32 (a 12).key (a 16).key c v2 p2
  have cV : c (a 12).key = v1 := by simp [c,Post32]
  have cP : c (a 16).key = b (a 16).key := by
    simp [c,Post32,Ne.symm d1216,Ne.symm d1316]
  have hixW : plan.instruction = AspisRefine.BorrowFix2.transferOne2 token (a 12).key (a 11).key (a 13).key (a 14).key := by
    rw [planEq]; rfl
  have hixF : fplan.instruction = AspisRefine.BorrowFix2.transferOne2 token (a 12).key (a 11).key (a 16).key (a 14).key := by
    rw [fplanEq]; rfl
  have s0 : Slice.index_usize (Settlement18 (V19 a)) 0#usize = .ok (a 12) := by
    simp [Settlement18,Slice.index_usize,V19]
  have s2 : Slice.index_usize (Settlement18 (V19 a)) 2#usize = .ok (a 13) := by
    simp [Settlement18,Slice.index_usize,V19]
  have f0 : Slice.index_usize (FeeSettlement19 a) 0#usize = .ok (a 12) := by
    simp [FeeSettlement19,Slice.index_usize]
  have f2 : Slice.index_usize (FeeSettlement19 a) 2#usize = .ok (a 16) := by
    simp [FeeSettlement19,Slice.index_usize]
  have tokenChild := child32 token (Settlement18 (V19 a)) (a 12) (a 13) s0 s2 (a 11).key (a 14).key plan.instruction
    hixW d1213 [(a 14).key] b v1 d1 (SignedSeeds18 master plan.authority_bump) sdkW 1 0 (by norm_num) (by norm_num)
    preV preD post1V post1D n1 n2
  have feeChild := child32 token (FeeSettlement19 a) (a 12) (a 16) f0 f2 (a 11).key (a 14).key fplan.instruction
    hixF d1216 [(a 14).key] c v2 p2 (SignedSeeds18 master fplan.authority_bump) sdkF 0 0 (by norm_num) (by norm_num)
    (by rw [cV]; exact post1V) (by rw [cP]; exact preP) post2V post2P n3 n4
  refine ⟨b,b,c,e,_,_,_,_,.atom b c,.atom c e,EntryInstruction32 pool a wire,master,rfl,bytes,rfl,?_,?_,?_,
    write_joint10 _ _ _ _ _,write_joint10 _ _ _ _ _,write_joint10 _ _ _ _ _,write_joint10 _ _ _ _ _⟩
  · dsimp only
    intro _ _ _; rfl
  · exact tokenChild
  · exact ⟨feeChild.1,feeChild.2.1,feeChild.2.2.1⟩

#print axioms witness_sites32

#print axioms witness_runtime32
end AspisRefine.Fee32
end
