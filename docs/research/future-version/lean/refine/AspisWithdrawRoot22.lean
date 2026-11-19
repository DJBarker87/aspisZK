import AspisWithdrawPhysical22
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

open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix6Corrected AspisRefine.Payment
open AspisRefine.Pool.VaultCons
def WitnessRoot22 (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (wire : Slice U8) (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1) (v d : account_write.AccountCopyV1) : Execution21 :=
  let b := EntryWorld22 a cells lamports rest
  let c := TokenPost21 a b v d
  let w1 := Splice10 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) c
  let w2 := Splice10 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1
  let w3 := Splice10 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2
  let w4 := Splice10 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3
  .call (EntryInstruction22 pool a wire) (Entry18 a) [] b w4 true
    (Body18 (VerifierInstruction18 a dispatch) plan.instruction a [(a 14).key]
      b b c w1 w2 w3 w4 (.atom b c))

/-- One signed copy, with the actual emitted function, selected indices and
constructed post. No source success or physical equality is assumed here. -/
theorem signed_copy_row22 (a : Fin 17 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (ix : solana_instruction.Instruction) (seeds : Slice (Slice (Slice U8)))
    (b : PhysicalAccountState) (v d : account_write.AccountCopyV1)
    (sdk : account_write.invoke_signed_copy_two_v1 ix (Settlement18 a) seeds 0#usize 2#usize = .ok (.Ok (v,d))) :
    let c := TokenPost21 a b v d
    let child := Execution21.call ix (Settlement18 a) [(a 14).key] b c true (.atom b c)
    AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt
      (fun _ ix infos seeds i j => account_write.invoke_signed_copy_two_v1 ix infos seeds i j)
      [child] 0 ix (Settlement18 a) seeds 0#usize 2#usize child := by
  dsimp only
  intro reached v' d' src dst observed srcAt dstAt
  have copies := core.result.Result.Ok.inj (Result.ok_injective (sdk.symm.trans observed))
  have vEq : v = v' := congrArg Prod.fst copies
  have dEq : d = d' := congrArg Prod.snd copies
  subst v'; subst d'
  have srcEq : src = a 12 := by simpa [Settlement18,Slice.index_usize] using (Result.ok_injective srcAt).symm
  have dstEq : dst = a 13 := by simpa [Settlement18,Slice.index_usize] using (Result.ok_injective dstAt).symm
  subst src; subst dst
  have different : (a 13).key ≠ (a 12).key := by intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  change v.copied_data.deref = (TokenPost21 a b v d (a 12).key).copied_data.deref ∧
    d.copied_data.deref = (TokenPost21 a b v d (a 13).key).copied_data.deref
  simp [TokenPost21,different]

/-- All once-only site rows on this actual successful source tuple. -/
theorem witness_sites22 (pool token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (rest : PhysicalAccountState) (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1) (v d : account_write.AccountCopyV1) (master : Array U8 32#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (source : SourceSites18 pool a wire slot rent runtime runtime inputs header marker plan verified dispatch append)
    (bytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (planEq : plan = Plan21 token a inputs.hints.vault_authority)
    (sdk : account_write.invoke_signed_copy_two_v1 plan.instruction (Settlement18 a)
      (SignedSeeds18 master plan.authority_bump) 0#usize 2#usize = .ok (.Ok (v,d)))
    (preV : vaultAmount1 (EntryWorld22 a cells lamports rest (a 12).key) = some 1)
    (preD : vaultAmount1 (EntryWorld22 a cells lamports rest (a 13).key) = some 0)
    (postV : vaultAmount1 v = some 0) (postD : vaultAmount1 d = some 1) :
    AtSuccessfulSites18 pool token a wire slot rent runtime runtime
      (WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v d) := by
  intro i h m p z ds ap sites
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := source_sites_unique22 pool a wire slot rent runtime
    inputs i header h marker m plan p verified z dispatch ds append ap source sites
  let b := EntryWorld22 a cells lamports rest
  let c := TokenPost21 a b v d
  refine ⟨b,b,c,_,_,_,_,.atom b c,EntryInstruction22 pool a wire,master,rfl,bytes,rfl,?_,?_,
    write_joint10 _ _ _ _ _,write_joint10 _ _ _ _ _,write_joint10 _ _ _ _ _,write_joint10 _ _ _ _ _⟩
  · dsimp only
    intro _ _ _; rfl
  · refine ⟨?_,signed_copy_row22 a unique _ _ b v d sdk,?_⟩
    · rw [planEq]
      exact withdrawal_token_frame21 token a inputs.hints.vault_authority b v d
    · intro _ _ key domain
      have distinct : (a 12).key ≠ (a 13).key := by intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
      have transfer : instructionOp3 (plan.instruction,[]) = some (.transfer (a 12).key (a 13).key 1) := by
        rw [planEq]
        exact AspisRefine.BorrowFix2.transfer_one_decodes2 token (a 12).key (a 11).key (a 13).key (a 14).key
      refine ⟨_,transfer,?_⟩
      apply transfer_one_observations10 token (a 12).key (a 13).key distinct b c preV preD
      · simp [c,TokenPost21,postV]
      · simp [c,TokenPost21,Ne.symm distinct,postD]
      · intro k kv kd; simp [c,TokenPost21,kv,kd]
      · exact domain

theorem witness_runtime22 (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (wire : Slice U8)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1) (v d : account_write.AccountCopyV1)
    (height : processor.runtime_stack_height_v1 = .ok 1#usize) :
    let root := WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v d
    ReachedInvocation [root] 0 (EntryInstruction22 pool a wire) (Entry18 a) root ∧
    AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
      [root] 0 (EntryInstruction22 pool a wire) (Entry18 a) root 1#usize ∧ AllCallsSucceeded root := by
  dsimp only
  refine ⟨⟨rfl,[],_,_,true,_,rfl⟩,fun _ => height,?_⟩
  simp [WitnessRoot22,Body18,AllCallsSucceeded]

#print axioms signed_copy_row22
#print axioms witness_sites22
#print axioms witness_runtime22
end AspisRefine.BorrowFix22
end
