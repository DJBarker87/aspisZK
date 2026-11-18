import AspisStateRawTargetInitialize7
import AspisStateRawTargetDeposit7
import AspisStateRawTargetTerminal7

/-! F4 only: source-derived WRITE target exclusion on the same complete raw
frame as F3. This does not assert preservation by CPIs or compose F5. -/
noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem all_source_targets7 {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool system : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (inst : processor.PoolCpiRuntimeV1 R) (kind : HandlerKind) (log : List (Entry R))
    (source : SourceLog inst pool accounts kind log) :
    ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ log → Safe7 pool before a := by
  cases source with
  | «initialize» data rent r s log h =>
    exact initialize_targets7 eqRow before borrow pool system accounts owners systemId inst data rent r s log h
  | checkpoint data rent r s log h =>
    exact checkpoint_targets7 eqRow before borrow pool system accounts owners systemId inst data rent r s log h
  | deposit data rent r s log h =>
    exact deposit_targets7 eqRow before borrow pool accounts owners inst data rent r s log h
  | terminal data slot rent r s log h =>
    exact terminal_targets7 eqRow before borrow pool accounts owners inst data slot rent r s log h

theorem f4_same_frame7
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (builders : AspisContracts.SdkInstructionBuilders.unseededWritable6)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transfer : AspisContracts.SdkInstructionBuilders.transferWritable)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (ownerFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s)
    (ownerVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s)
    (unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute s)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (tokenExecute : SignedCopyTwoSemantics)
    (tokenBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo tokenExecute)
    (tokenFrame : AspisContracts.RuntimeCpi.poolFrame tokenExecute s)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (writes : Writes6) (exec : Exec6)
    (ix : solana_instruction.Instruction) (program : ix.program_id = pool)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (after : PhysicalAccountState) (body : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (.call ix accounts signers before after true body) (.call ix accounts signers before after true body))
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (faithful : AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
      (.call ix accounts signers before after true body))
    (system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body)) :
    exec ix before = some after ∧
    ∃ kind log, processTrace5 pool accounts ix.data.slice [] = .ok (.Ok (),log) ∧
      SourceLog solana pool accounts kind log ∧
      after = fold u s v w before log ∧ AllWriteBounds9 u s v w before log ∧
      ∀ prior tail account start stop bytes answer,
        log = prior ++ .WRITE account start stop bytes answer :: tail →
        ∀ marker, Fold8.ExistingMarker8 pool before marker →
        account.key ≠ marker ∧
        w account start stop bytes (fold u s v w before prior) marker =
          fold u s v w before prior marker ∧
        after = fold u s v w
          (w account start stop bytes (fold u s v w before prior)) tail := by
  obtain ⟨raw,kind,log,computed,source,endpoint,bounds,suffix⟩ :=
    RawBounds6.f3_same_frame6 eqRow clone builders metas createMeta allocateMeta assignMeta transfer
      createExecute createBoundary u s v w ur sr ownerFrame ownerVisible unsignedCopy createFrame createVisible
      invoke verifierBoundary verifierFrame tokenExecute tokenBoundary tokenFrame writeBoundary before borrow
      pool writes exec ix program accounts signers after body complete outcome faithful
  have owners : Fold8.EntryOwner8 accounts before := Initialize11.entry_owner_compat11 accounts
    (.call ix accounts signers before after true body) entryOwner
  have targets := all_source_targets7 eqRow before borrow pool system accounts owners systemId solana kind log source
  refine ⟨raw,kind,log,computed,source,endpoint,bounds,?_⟩
  intro prior tail account start stop bytes answer split marker old
  have member : .WRITE account start stop bytes answer ∈ log := by
    rw [split]
    exact List.mem_append_right _ (List.mem_cons_self)
  have different : account.key ≠ marker := by
    intro same
    apply targets account start stop bytes answer member
    rwa [same]
  obtain ⟨_,startBound,sizeBound,stopBound,success⟩ := bounds prior tail account start stop bytes answer split
  have frame := (writeBoundary account start stop bytes (fold u s v w before prior)
    startBound sizeBound stopBound success).2.2.2 marker (Ne.symm different)
  exact ⟨different,frame,suffix prior tail account start stop bytes answer split⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @all_source_targets7
#check @f4_same_frame7
#print axioms all_source_targets7
#print axioms f4_same_frame7
end AspisRefine.State.RawTargets7
end
