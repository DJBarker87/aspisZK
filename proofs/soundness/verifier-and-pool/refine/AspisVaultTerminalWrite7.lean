import AspisVaultEveryWrite6
import AspisStateTerminalBounds9
import AspisStateRuntime6

/-! Round 7 working component. This is a source-derived terminal WRITE-suffix
result, not the requested successful-root configuration theorem. In particular,
it makes no assertion that the preceding CPI priorWrite preserves configuration.
No WRITE bounds or preservation callback is a top-level premise. -/
noncomputable section
namespace AspisRefine.Pool.VaultConfig.Fold7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool Logged28 Combined30 Faithful31
open AspisRefine.State.Fold9
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Induction on a checked WRITE suffix. The key exclusion is an intermediate
source fact, discharged by every_write_ne_vault at the source-facing theorem.
All boundary bounds refer to the recursively advanced physical predecessor. -/
theorem checked_suffix_vault7 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (before : PhysicalAccountState) (log : List (Entry R)) (key : solana_pubkey.Pubkey)
    (checked : CheckedWrites9 post before log)
    (excluded : ∀ a start stop bytes answer,
      Entry.WRITE a start stop bytes answer ∈ log → a.key ≠ key) :
    fold u s v post before log key = before key := by
  induction log generalizing before with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | pool _ => exact False.elim checked
    | verifier _ => exact False.elim checked
    | WRITE a start stop bytes answer =>
      obtain ⟨_,ordered,size,bounds,success,tail⟩ := checked
      have frame := (boundary a start stop bytes before ordered size bounds success).2.2.2
      have different := excluded a start stop bytes answer (List.mem_cons_self)
      have unchanged := frame key (Ne.symm different)
      exact (ih (post a start stop bytes before) tail (by
        intro b lo hi data result member
        exact excluded b lo hi data result (List.mem_cons_of_mem _ member))).trans unchanged

theorem terminal_write_suffix7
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
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (root : Execution21)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (root.pre key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (system token vaultKey : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (entryOwner : Primitive3.EntryOwner accounts root)
    (vaultOwner : (root.pre vaultKey).copied_owner = token)
    (poolDistinct : program ≠ token) (systemDistinct : system ≠ token)
    (runtimeFaithful31 : AspisContracts.RuntimeFaithful31 solana program accounts data slot rent
      runtime unsigned signed verifier writePost root)
    (rootSuccess : root.RootSuccess)
    (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) :
    ∃ prior suffix : List (Entry processor.SolanaPoolCpiRuntimeV1),
      out = prior ++ suffix ∧ prior.all (fun e => !e.isWrite) = true ∧
      fold unsigned signed verifier writePost root.pre out vaultKey =
        fold unsigned signed verifier writePost root.pre prior vaultKey ∧
      root.post vaultKey = fold unsigned signed verifier writePost root.pre prior vaultKey ∧
      (∀ priorWrite tail a start stop bytes answer,
        out = priorWrite ++ .WRITE a start stop bytes answer :: tail →
        let predecessor := fold unsigned signed verifier writePost root.pre priorWrite
        start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧
        stop.val ≤ (predecessor a.key).copied_data.deref.val.length ∧
        (∀ key, (writePost a start stop bytes predecessor key).copied_owner =
          (predecessor key).copied_owner ∧
          (writePost a start stop bytes predecessor key).copied_data.deref.val.length =
          (predecessor key).copied_data.deref.val.length) ∧
        writePost a start stop bytes predecessor vaultKey = predecessor vaultKey) := by
  obtain ⟨inputs,layout,verified,image,created,prior,suffix,_,logEq,noWrite,checked,bounds⟩ :=
    terminal_computed_write_bounds9 eqRow clone metas createExecute createBoundary unsigned signed
      createVisible createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame
      invoke verifier verifierBoundary verifierFrame execute boundary frame writePost writeBoundary
      root.pre borrow program accounts data slot rent runtime after out h
  have excluded a start stop bytes answer
      (member : Entry.WRITE a start stop bytes answer ∈ out) : a.key ≠ vaultKey :=
    Write6.every_write_ne_vault eqRow solana program system token vaultKey accounts .terminal out
      systemId (.terminal data slot rent runtime after out h) root entryOwner vaultOwner
      poolDistinct systemDistinct a start stop bytes answer member
  have suffixUnchanged : fold unsigned signed verifier writePost root.pre out vaultKey =
      fold unsigned signed verifier writePost root.pre prior vaultKey := by
    rw [logEq,AspisRefine.State.MarkerFold33.fold_append]
    exact checked_suffix_vault7 unsigned signed verifier writePost writeBoundary _ suffix vaultKey
      checked (by
        intro a start stop bytes answer member
        apply excluded a start stop bytes answer
        rw [logEq]
        exact List.mem_append_right _ member)
  refine ⟨prior,suffix,logEq,noWrite,suffixUnchanged,?_,?_⟩
  · exact (congrFun (runtimeFaithful31 rootSuccess after out h) vaultKey).trans suffixUnchanged
  · intro priorWrite tail a start stop bytes answer occurrence
    obtain ⟨_,ordered,size,bound,success⟩ := bounds priorWrite tail a start stop bytes answer occurrence
    have member : Entry.WRITE a start stop bytes answer ∈ out := by
      rw [occurrence]
      exact List.mem_append_right _ List.mem_cons_self
    have different := excluded a start stop bytes answer member
    have fields := AspisRefine.State.MarkerSize32.write_fields writePost writeBoundary
      a start stop bytes (fold unsigned signed verifier writePost root.pre priorWrite)
      ordered size bound success
    exact ⟨ordered,size,bound,fields,
      (writeBoundary a start stop bytes _ ordered size bound success).2.2.2 vaultKey (Ne.symm different)⟩

/-- The named pending rollback clause implies literal configuration-byte
identity for failed transactions. It is not treated as an adopted clause. -/
theorem failed_configuration_bytes7 (transaction : Transaction21)
    (runtimeAtomic6 : AspisContracts.RuntimeAtomic6 transaction)
    (failed : transaction.committed = false) (vaultKey : solana_pubkey.Pubkey) :
    Primitive3.configurationBytes (transaction.after vaultKey) =
      Primitive3.configurationBytes (transaction.before vaultKey) := by
  rw [runtimeAtomic6 failed]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @checked_suffix_vault7
#check @terminal_write_suffix7
#check @failed_configuration_bytes7
#print axioms checked_suffix_vault7
#print axioms terminal_write_suffix7
#print axioms failed_configuration_bytes7
end AspisRefine.Pool.VaultConfig.Fold7
end
