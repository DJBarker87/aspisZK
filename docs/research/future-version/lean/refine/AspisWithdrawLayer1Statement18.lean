import AspisDepositLayer1Statement17m
import AspisDepositLayer2Plug11
import contracts.RuntimeCpi_readonlyAccountsAt18

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix18
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1


/-- SamePage withdrawal with the split verifier checkpoint installed in X21. -/
def Entry18 (a : Fin 18 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from (List.ofFn a) (by simp; scalar_tac)
def Token18 (a : Fin 18 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 11,a 12,a 13,a 14,a 15] (by scalar_tac)
def Settlement18 (a : Fin 18 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 12,a 11,a 13,a 14,a 15] (by scalar_tac)
def Registry18 (a : Fin 18 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 7,a 8] (by scalar_tac)
def VerifierCheckpoint18 (a : Fin 18 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 16] (by scalar_tac)
def VerifierInfos18 (a : Fin 18 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 10,a 0,a 1,a 2,a 7,a 8,a 16,a 9] (by scalar_tac)
def VerifierInstruction18 (a : Fin 18 → solana_account_info.AccountInfo)
    (p : pair_forest_dispatch.PlannedPairForestDispatchV1) : solana_instruction.Instruction :=
  {program_id := p.selected_verifier, data := p.request_bytes,
   accounts := ⟨Slice.from [⟨(a 10).key,false,false⟩,⟨(a 0).key,false,false⟩,
     ⟨(a 1).key,false,false⟩,⟨(a 2).key,false,false⟩,⟨(a 7).key,false,false⟩,
     ⟨(a 8).key,false,false⟩,⟨(a 16).key,false,false⟩] (by scalar_tac)⟩}

def Layout18 (header : history.RootPageHeaderV1) : pair_forest.PairForestSpendLayoutV1 :=
  ⟨.SamePage header,4#usize,5#usize,6#usize,7#usize,9#usize,10#usize,some (16#usize),17#usize,11#usize⟩

/-- These are the actual ordered invoke_signed seeds, including its bump. -/
def AuthoritySeeds18 (masterBytes : Array U8 32#usize) (bump : U8) : Slice (Slice U8) :=
  Slice.from [vault.POOL_V1_VAULT_AUTHORITY_SEED,Array.to_slice masterBytes,
    Array.to_slice (Array.make 1#usize [bump])] (by scalar_tac)
def SignedSeeds18 (masterBytes : Array U8 32#usize) (bump : U8) : Slice (Slice (Slice U8)) :=
  Slice.from [AuthoritySeeds18 masterBytes bump] (by scalar_tac)
def VaultSeeds18 (masterBytes : Array U8 32#usize) (bump : U8) : Slice (Slice U8) :=
  Slice.from [vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,Array.to_slice masterBytes,
    Array.to_slice (Array.make 1#usize [bump])] (by scalar_tac)

/-- Stage snapshots guard the source/runtime identification, as in SourceSites10.
None is a hypothesis asserting that a stage succeeds. -/
def SourceSites18 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1) : Prop :=
  pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs) ∧
  pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
    .ok (.Ok (Layout18 header,marker,some (.Spl plan),none,none),runtime) ∧
  marker.preparation = .PopulateProgramOwnedZeroed ∧
  pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
    inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a)
    inputs.request slot = .ok (.Ok dispatch) ∧
  pair_forest.verify_terminal_v1
    pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
    pool (Entry18 a) inputs (Layout18 header) slot () = .ok (.Ok verified,()) ∧
  pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize (some (.Spl plan)) =
    .ok (.Ok (),runtimeOut) ∧
  history.root_page_append_one_v1 header verified.authenticated.value.verified_afterstate.next_root = .ok append

/-- Four direct writes follow the readonly verifier and the one Token call.
The selected verifier invocation has no descendant CPI; Token is summarized. -/
def Body18 (verifyIx tokenIx : solana_instruction.Instruction)
    (a : Fin 18 → solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (b v c w1 w2 w3 w4 : PhysicalAccountState) (tokenBody : Execution21) : Execution21 :=
  .seq (.call verifyIx (VerifierInfos18 a) [] b v true (.atom b v))
    (.seq (.call tokenIx (Settlement18 a) signers v c true tokenBody)
      (.seq (.atom c w1) (.seq (.atom w1 w2) (.seq (.atom w2 w3) (.atom w3 w4)))))

/-- Once-only adopted occurrence rows on the actual identified nodes.
No physical clause or numerical guard is contained in this identification. -/
def AtSuccessfulSites18 (pool token : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (root : Execution21) : Prop :=
  ∀ inputs header marker plan verified dispatch append,
  SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append →
  ∃ (b v c w1 w2 w3 w4 : PhysicalAccountState) (tokenBody : Execution21)
    (entryIx : solana_instruction.Instruction) (masterBytes : Array U8 32#usize),
    entryIx.program_id = pool ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
    root = .call entryIx (Entry18 a) [] b w4 true
      (Body18 (VerifierInstruction18 a dispatch) plan.instruction a [(a 14).key]
        b v c w1 w2 w3 w4 tokenBody) ∧
    (let verifier := Execution21.call (VerifierInstruction18 a dispatch) (VerifierInfos18 a)
        [] b v true (.atom b v)
     AspisContracts.RuntimeCpi.readonlyAccountsAt18 [verifier] 0
       (VerifierInstruction18 a dispatch) (VerifierInfos18 a) verifier) ∧
    (let child := Execution21.call plan.instruction (Settlement18 a) [(a 14).key] v c true tokenBody
     AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0 plan.instruction (Settlement18 a) child ∧
     AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt
       (fun _ ix infos seeds i j => account_write.invoke_signed_copy_two_v1 ix infos seeds i j)
       [child] 0 plan.instruction (Settlement18 a) (SignedSeeds18 masterBytes plan.authority_bump)
       0#usize 2#usize child ∧
     AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0 plan.instruction (Settlement18 a) child) ∧
    WriteAt10 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) c w1 ∧
    WriteAt10 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 w2 ∧
    WriteAt10 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 w3 ∧
    WriteAt10 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3 w4

/-- Branch, entry, runtime and source-success antecedent. The wire's tag 2
selects Withdrawal; its four trailing bump hints are consumed by the source.
Round 7: the antecedent states the tag byte only. That a successful load then has
`withdrawal = true` is proved (`AspisRefine.TagFlag26.load_tag_withdrawal26`), not assumed. -/
def WithdrawAntecedent18 (pool token : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat) : Prop :=
  Fixed10 ∧ entryIx.data.slice = data ∧ data.val[5]? = some (2#u8) ∧
  pool ≠ token ∧ (a 9).key ≠ pool ∧ (a 9).key ≠ token ∧
  Function.Injective (fun i => (a i).key) ∧
  (a 2).owner = pool ∧ (a 3).owner = pool ∧ (a 4).owner = pool ∧
  SamePageEntry10 root.pre (a 2).key n ∧
  (root.pre (a 4).key).copied_data.deref.val = List.replicate 208 (0#u8) ∧
  NonNative3 token (root.pre (a 12).key) ∧
  AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells ∧
  AspisContracts.EntryData cells (Entry18 a) root ∧
  AspisContracts.EntryLamports lamports (Entry18 a) root ∧
  AspisContracts.EntryOwner (Entry18 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (Entry18 a) ∧
  AtSuccessfulSites18 pool token a data slot rent runtime runtimeOut root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry18 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
    [root] 0 entryIx (Entry18 a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) data slot rent runtime =
    .ok (.Ok (),runtimeOut)

/-- Statement only. Clause proofs belong to the next round. -/
def WithdrawLayer1Statement18 : Prop :=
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
      (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key)

abbrev Statement18 := WithdrawLayer1Statement18

#print axioms WithdrawLayer1Statement18
end AspisRefine.BorrowFix18
end
