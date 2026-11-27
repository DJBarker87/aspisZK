import AspisVaultTerminalConfig8
import AspisVaultPoolHandlers12
import AspisVaultFreezeAuthority11

/-! Round 13: operational root evidence, with no preservation field.
EntryOwner remains named and pending. Conservation and deployment observation
are out of scope. The mint observation list must include all matching-mint
authority updates, including those in Pool roots, not only vault writes. -/
noncomputable section
namespace AspisRefine.Pool.VaultConfig.Sequence13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open Logged28 Combined30 Faithful31 Primitive3 Split11 Handlers12 NonPool11
open AspisRefine.State.Log5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The three constructors contain only source equations, runtime contracts,
metadata identity and trace threading. They do not contain byte invariants. -/
inductive Root13 (pool token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (root : Execution21) (events : List Step11) : Prop where
  | terminal
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (invoke : InvocationSemantics) (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (systemRow : AspisContracts.RuntimeCpi.poolSystem unsigned signed)
    (tokenRow : AspisContracts.RuntimeCpi.poolTokenTransferChecked unsigned signed)
    (copySuccess : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.signedCopySuccess)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (root.pre key).copied_data.deref))
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (entryOwner : Primitive3.EntryOwner accounts root)
    (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
    (runtimeFaithful31 : AspisContracts.RuntimeFaithful31 solana pool accounts data slot rent
      runtime unsigned signed verifier writePost root)
    (h : run solana pool accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) : Root13 pool token mint pda key initial root events
  | handler
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.poolAmount12 u s)
    (foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (builders : SystemBuilders12)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (system : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (poolDistinct : pool ≠ token) (systemDistinct : system ≠ token)
    (entryOwner : EntryOwner accounts root)
    (runtimeFaithfulPool6 : AspisContracts.RuntimeFaithfulPool6 pool accounts data u s v w root)
    (kind : Write6.HandlerKind) (otherHandlers : kind ≠ .terminal)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (computed : processTrace5 pool accounts data [] = .ok (.Ok (),out))
    (source : Write6.SourceLog solana pool accounts kind out) : Root13 pool token mint pda key initial root events
  | nonPool
    (program : solana_pubkey.Pubkey)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.custodySplit11 token mint pda initial events)
    (runtime : AspisContracts.RUNTIME_CUSTODY21.custodySplit11 token pool pda events)
    (origins : AspisContracts.RUNTIME_CUSTODY21.nonPoolOrigins11 program pool pda events)
    (different : program ≠ pool)
    (ordinary : ∀ e ∈ events, e.ordinaryVaultAuthority = true)
    (thread : Thread11 events (root.pre key) (root.post key)) :
    Root13 pool token mint pda key initial root events

/-- A live state byte forces the legacy prefix to exist. -/
theorem live_size13 (a : account_write.AccountCopyV1) (live : Live11 a) :
    109 ≤ a.copied_data.deref.val.length := by
  by_contra h
  have empty : a.copied_data.deref.val.drop 108 = [] := List.drop_eq_nil_iff.mpr (by omega)
  rcases live with h | h <;> simp [stateByte11,empty] at h

/-- Round 8's stronger projection implies both later projections, without
assuming the post-state's length. Its length follows from equality. -/
theorem terminal_split13 (before after : account_write.AccountCopyV1)
    (live : Live11 before) (same : configurationBytes after = configurationBytes before) :
    custodyConfigurationBytes after = custodyConfigurationBytes before ∧
    stateByte11 after = stateByte11 before := by
  have bs := live_size13 before live
  have len := congrArg (fun c => c.2.length) same
  simp only [configurationBytes,List.length_append,List.length_take,List.length_drop] at len
  have az : 72 ≤ after.copied_data.deref.val.length := by omega
  exact configuration_split12 before after (by omega) az same

theorem root_split13 (pool token mint pda key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (initialization : Initial11 token mint pda initial)
    (canonical : Canonical11 pool pda) (root : Execution21) (events : List Step11)
    (source : Root13 pool token mint pda key initial root events)
    (success : root.RootSuccess)
    (entry : custodyConfigurationBytes (root.pre key) = custodyConfigurationBytes initial)
    (live : Live11 (root.pre key)) :
    custodyConfigurationBytes (root.post key) = custodyConfigurationBytes initial ∧
    Live11 (root.post key) ∧
    (stateByte11 (root.post key) = stateByte11 (root.pre key) ∨
      ∃ e ∈ events, FreezeInstruction11 token mint e) := by
  have owner : (root.pre key).copied_owner = token := (congrArg Prod.fst entry).trans initialization.1
  cases source with
  | terminal =>
    have same : configurationBytes (root.post key) = configurationBytes (root.pre key) := by
      apply Prefix8.terminal_configuration8 (program := pool) (token := token) (vaultKey := key)
      all_goals assumption
    have split := terminal_split13 _ _ live same
    exact ⟨split.1.trans entry,by unfold Live11; rw [split.2]; exact live,Or.inl split.2⟩
  | handler =>
    have split : custodyConfigurationBytes (root.post key) = custodyConfigurationBytes (root.pre key) ∧
        stateByte11 (root.post key) = stateByte11 (root.pre key) := by
      apply handler_custody_freeze12 (program := pool) (token := token) (mint := mint)
        (pda := pda) (initial := initial)
      all_goals assumption
    exact ⟨split.1.trans entry,by unfold Live11; rw [split.2]; exact live,Or.inl split.2⟩
  | nonPool program spl runtime origins different ordinary thread =>
    exact nonPool_root_split11 program token mint pool pda initial events spl runtime origins
      initialization canonical different ordinary _ _ thread entry live

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @root_split13
#print axioms live_size13
#print axioms terminal_split13
#print axioms root_split13
end AspisRefine.Pool.VaultConfig.Sequence13
end
