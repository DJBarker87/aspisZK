import AspisWithdrawLayer1Statement25
import AspisWithdrawFeeSettle28

/-! Round 8, task 2. The Layer-1 statement of a fee withdrawal on 19 accounts: definitions.

Index map (Layout19): 0 master, 1 lane, 2 page, 3 root page... as in the 18-account layout up to
index 15; 16 fee payout, 17 verifier checkpoint, 18 delivery sysvar. `V19 a` is the 18-entry view
that drops the fee payout (entry 16 of the view is account 17, entry 17 is account 18), so every
18-account definition that only reads accounts below 16 and the checkpoint (`Registry18`,
`VerifierInfos18`, `VerifierInstruction18`, `Settlement18`, `Token18`, the seed builders) applies
to `V19 a` and denotes the 19-account objects. `v19_checkpoint` records that entry 16 is account 17.

The tree has two Token occurrences after the readonly verifier call: the withdrawal transfer
(vault 12 to destination 13) and the fee transfer (vault 12 to fee payout 16), then the four
direct writes. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.FeeL1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The 18-entry view of the 19 accounts: drop the fee payout (16). -/
def V19 (a : Fin 19 → solana_account_info.AccountInfo) : Fin 18 → solana_account_info.AccountInfo :=
  fun i => a (if i.val < 16 then i.castSucc else i.succ)

theorem v19_checkpoint (a : Fin 19 → solana_account_info.AccountInfo) : V19 a 16 = a 17 := rfl
theorem v19_below (a : Fin 19 → solana_account_info.AccountInfo) (i : Fin 18) (h : i.val < 16) :
    V19 a i = a ⟨i.val, by omega⟩ := by
  simp only [V19,h,if_true]; rfl

/-- NEW NAMED ROW (round 8, TRANSFER-KEEPS-DOMAIN). A successful Token transfer leaves every
account that was an initialized non-native token account (owner the token program, 165 bytes,
state byte 1, is_native tag None) in that same domain. Source: spl-token `processor.rs`
`process_transfer` / `process_transfer_checked`: the legacy processor writes `amount` (and
`delegated_amount` when a delegate spends) of the source and destination, and for a non-native
account nothing else; owner, length, state, is_native and close_authority are not written.
Needed because the fee withdrawal makes two successive Token calls on the vault, and
`TokenEffects4` states `NonNative3` at the second call's `before`. It is a clause of the adopted
occurrence rows on the identified node, not a theorem; a satisfier must supply it. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.domainKeptAt30
    (token : solana_pubkey.Pubkey) (calls : List Execution21) (n : Nat)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (root : Execution21) : Prop :=
  ReachedCall calls n ix infos root → ix.program_id = token →
  ∀ (src dst : solana_pubkey.Pubkey) (amount : Nat),
    instructionOp3 (ix,[]) = some (.transfer src dst amount) →
    ∀ key, NonNative3 token (root.pre key) → NonNative3 token (root.post key)

/-- The fee transfer's infos in the order the Token CPI takes them:
vault 12, mint 11, fee payout 16, authority 14, token program 15. -/
def FeeSettlement19 (a : Fin 19 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Slice.from [a 12,a 11,a 16,a 14,a 15] (by scalar_tac)

def SourceSites19 (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan fplan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1) : Prop :=
  pair_forest.load_terminal_inputs_v1 pool (Entry19 a) data = .ok (.Ok inputs) ∧
  pair_forest.prepare_terminal_marker_v1 solana pool (Entry19 a) inputs rent runtime =
    .ok (.Ok (Layout19 header,marker,some (.Spl plan),some (.Spl fplan),none),runtime) ∧
  marker.preparation = .PopulateProgramOwnedZeroed ∧
  pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
    inputs.master.verifier_policy (Registry18 (V19 a)) (a 9) (a 10) (VerifierCheckpoint18 (V19 a))
    inputs.request slot = .ok (.Ok dispatch) ∧
  pair_forest.verify_terminal_v1
    pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
    pool (Entry19 a) inputs (Layout19 header) slot () = .ok (.Ok verified,()) ∧
  pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry19 a) (a 0) 11#usize (some (.Spl plan)) =
    .ok (.Ok (),runtime) ∧
  pair_forest.settle_terminal_fee_v1 solana runtime (Entry19 a) (a 0) 11#usize true (.Spl fplan) =
    .ok (.Ok (),runtimeOut) ∧
  history.root_page_append_one_v1 header verified.authenticated.value.verified_afterstate.next_root = .ok append

/-- Readonly verifier call, the withdrawal Token call, the fee Token call, then four direct writes. -/
def Body19 (verifyIx tokenIx feeIx : solana_instruction.Instruction)
    (a : Fin 19 → solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (b v c d w1 w2 w3 w4 : PhysicalAccountState) (tokenBody feeBody : Execution21) : Execution21 :=
  .seq (.call verifyIx (VerifierInfos18 (V19 a)) [] b v true (.atom b v))
    (.seq (.call tokenIx (Settlement18 (V19 a)) signers v c true tokenBody)
      (.seq (.call feeIx (FeeSettlement19 a) signers c d true feeBody)
        (.seq (.atom d w1) (.seq (.atom w1 w2) (.seq (.atom w2 w3) (.atom w3 w4))))))

def AtSuccessfulSites19 (pool token : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (root : Execution21) : Prop :=
  ∀ inputs header marker plan fplan verified dispatch append,
  SourceSites19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append →
  ∃ (b v c d w1 w2 w3 w4 : PhysicalAccountState) (tokenBody feeBody : Execution21)
    (entryIx : solana_instruction.Instruction) (masterBytes : Array U8 32#usize),
    entryIx.program_id = pool ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
    root = .call entryIx (Entry19 a) [] b w4 true
      (Body19 (VerifierInstruction18 (V19 a) dispatch) plan.instruction fplan.instruction a [(a 14).key]
        b v c d w1 w2 w3 w4 tokenBody feeBody) ∧
    (let verifier := Execution21.call (VerifierInstruction18 (V19 a) dispatch) (VerifierInfos18 (V19 a))
        [] b v true (.atom b v)
     AspisContracts.RuntimeCpi.readonlyAccountsAt18 [verifier] 0
       (VerifierInstruction18 (V19 a) dispatch) (VerifierInfos18 (V19 a)) verifier) ∧
    (let child := Execution21.call plan.instruction (Settlement18 (V19 a)) [(a 14).key] v c true tokenBody
     AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0 plan.instruction (Settlement18 (V19 a)) child ∧
     AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt
       (fun _ ix infos seeds i j => account_write.invoke_signed_copy_two_v1 ix infos seeds i j)
       [child] 0 plan.instruction (Settlement18 (V19 a)) (SignedSeeds18 masterBytes plan.authority_bump)
       0#usize 2#usize child ∧
     AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0 plan.instruction (Settlement18 (V19 a)) child ∧
     AspisContracts.SPL_LEGACY_EXEC21.domainKeptAt30 token [child] 0 plan.instruction (Settlement18 (V19 a)) child) ∧
    (let child := Execution21.call fplan.instruction (FeeSettlement19 a) [(a 14).key] c d true feeBody
     AspisContracts.RuntimeCpi.unpassedAccountsAt18 [child] 0 fplan.instruction (FeeSettlement19 a) child ∧
     AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoDataAt
       (fun _ ix infos seeds i j => account_write.invoke_signed_copy_two_v1 ix infos seeds i j)
       [child] 0 fplan.instruction (FeeSettlement19 a) (SignedSeeds18 masterBytes fplan.authority_bump)
       0#usize 2#usize child ∧
     AspisContracts.SPL_LEGACY_EXEC21.amountEffectAt token [child] 0 fplan.instruction (FeeSettlement19 a) child) ∧
    WriteAt10 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) d w1 ∧
    WriteAt10 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) w1 w2 ∧
    WriteAt10 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) w2 w3 ∧
    WriteAt10 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) w3 w4

/-- The fee withdrawal's antecedent: the 18-account antecedent's components on 19 accounts. -/
def FeeAntecedent19 (pool token : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (data : Slice U8)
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
  AspisContracts.EntryData cells (Entry19 a) root ∧
  AspisContracts.EntryLamports lamports (Entry19 a) root ∧
  AspisContracts.EntryOwner (Entry19 a) root ∧
  AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone ∧
  ReadMetadata10 cells lamports (Entry19 a) ∧
  AtSuccessfulSites19 pool token a data slot rent runtime runtimeOut root ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧
  AspisRefine.BorrowFix3.ReachedInvocation [root] 0 entryIx (Entry19 a) root ∧
  AspisContracts.RuntimeStackHeight.stackHeightAt (fun _ => processor.runtime_stack_height_v1)
    [root] 0 entryIx (Entry19 a) root depth ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ depth = top ∧ top = 1#usize ∧
  AllCallsSucceeded root ∧
  pair_forest.process_pair_forest_terminal_v1 solana pool (Entry19 a) data slot rent runtime =
    .ok (.Ok (),runtimeOut)

#print axioms v19_checkpoint
end AspisRefine.FeeL1
end
