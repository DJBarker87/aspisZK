import AspisStateRawPoolScope8
import AspisStateRawWithdrawal9
import AspisStateRawForeign10

/-! F8. The only evidence packages below contain primitive adopted rows and
source/runtime interpretations on the SAME raw root. Preservation, admission,
new records and positional uniqueness are derived outputs. No second carrier.
RR, privacy and deployment observation are outside this result. -/
noncomputable section
namespace AspisRefine.State.RawSequence11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open Logged28 Combined30 Faithful31 VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1
attribute [local instance] Classical.propDecidable

/-- Existential packaging of exactly F5's primitive interpretations/rows,
plus F6's SDK bytes row; no requested result is a field. -/
def PoolRows11 (pool system : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (body : Execution21) : Prop :=
  ∃ (_eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq),
  ∃ (_bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes),
  ∃ (_clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone),
  ∃ (_builders : AspisContracts.SdkInstructionBuilders.unseededWritable6),
  ∃ (_metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta),
  ∃ (_createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable),
  ∃ (_allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable),
  ∃ (_assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable),
  ∃ (_transfer : AspisContracts.SdkInstructionBuilders.transferWritable),
  ∃ (createExecute : SignedCopyOneSemantics),
  ∃ (_createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute),
  ∃ (u : InvocationPostState),
  ∃ (s : SignedInvocationPostState),
  ∃ (v : InvocationPostState),
  ∃ (w : WriteDataPostState),
  ∃ (_ur : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u),
  ∃ (_sr : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s),
  ∃ (_ownerFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s),
  ∃ (_ownerVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s),
  ∃ (_unsignedCopy : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u),
  ∃ (_createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s),
  ∃ (_createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute s),
  ∃ (VerifierAccepts : VerifierAcceptance),
  ∃ (response : InvocationSemantics),
  ∃ (_verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData (verifierInvocation VerifierAccepts response)),
  ∃ (_verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame (verifierInvocation VerifierAccepts response) v),
  ∃ (tokenExecute : SignedCopyTwoSemantics),
  ∃ (_tokenBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo tokenExecute),
  ∃ (_tokenFrame : AspisContracts.RuntimeCpi.poolFrame tokenExecute s),
  ∃ (_writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData w),
  ∃ (_borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref)),
  ∃ (_outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body)),
  ∃ (_faithful : AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
      (.call ix accounts signers before after true body)),
  ∃ (_sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq),
  ∃ (_sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe),
  ∃ (_systemBuilders : AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12),
  ∃ (_foreign : AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s),
  ∃ (_unsignedReadonly : AspisContracts.RuntimeCpi.readonly16 u),
  ∃ (_signedReadonly : ∀ seeds, AspisContracts.RuntimeCpi.readonly16 (fun ix infos => s ix infos seeds)),
  ∃ (_verifierReadonly : AspisContracts.RuntimeCpi.readonly16 v),
  ∃ (_systemId : solana_sdk_ids.system_program.id = .ok system),
  ∃ (_entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body)),
  True

/-- Successful top-level roots use F5; all other reached scopes use F7.
No marker or endpoint property occurs in this definition. -/
def RootRows11 (pool system : solana_pubkey.Pubkey) : Execution21 → Prop
  | root@(.call ix accounts signers b a true body) =>
      if ix.program_id = pool then PoolRows11 pool system ix accounts signers b a body
      else RawForeign10.Rules10 pool ix.program_id root
  | _ => True

/-- F5 and F6 are applied, not assumed as root summaries. -/
theorem root_step11 (writes : Writes6) (exec : Exec6)
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (root : Execution21) (success : root.RootSuccess)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root)
    (rows : RootRows11 pool system root) :
    (∀ key nf, Recorded1 pool root.pre key nf → Recorded1 pool root.post key nf) ∧
    (∀ key nf, Withdrawal1 pool root key nf →
      ¬ Occupied pool root.pre key ∧ Recorded1 pool root.post key nf) := by
  cases root with
  | atom b a => exact False.elim success
  | seq a b => exact False.elim success
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases success
    | true =>
      by_cases program : ix.program_id = pool
      · simp only [RootRows11,ite_eq_left program] at rows
        obtain ⟨eqRow,bytesRow,clone,builders,metas,createMeta,allocateMeta,assignMeta,transfer,createExecute,createBoundary,u,s,v,w,ur,sr,ownerFrame,ownerVisible,unsignedCopy,createFrame,createVisible,VerifierAccepts,response,verifierBoundary,verifierFrame,tokenExecute,tokenBoundary,tokenFrame,writeBoundary,borrow,outcome,faithful,sliceEq,sliceNe,systemBuilders,foreign,unsignedReadonly,signedReadonly,verifierReadonly,systemId,entryOwner,_⟩ := rows
        have scope := RawPool8.f5_same_frame8 eqRow clone builders metas createMeta allocateMeta assignMeta transfer createExecute createBoundary u s v w ur sr ownerFrame ownerVisible unsignedCopy createFrame createVisible VerifierAccepts response verifierBoundary verifierFrame tokenExecute tokenBoundary tokenFrame writeBoundary before borrow pool writes exec ix program accounts signers after body complete outcome faithful sliceEq sliceNe systemBuilders foreign unsignedReadonly signedReadonly verifierReadonly system distinct systemId entryOwner
        refine ⟨scope.2.1,?_⟩
        intro key nf withdrawal
        have admitted := RawAdmission9.withdrawal_selection9 eqRow bytesRow sliceEq pool ix accounts
          signers before after body outcome entryOwner borrow key nf withdrawal
        obtain ⟨_,tag,inputs,pub,layout,account,load,request,nfeq,plan,index,keyeq⟩ := withdrawal
        have nullifier : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
            inputs.request.public = .ok nf := by
          rw [request]
          simpa only [aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier]
            using congrArg Result.ok nfeq
        have recorded := (scope.2.2 tag).2 inputs layout account nf load plan index nullifier
        rw [keyeq] at recorded
        exact ⟨admitted.1,recorded⟩
      · simp only [RootRows11,ite_eq_right program] at rows
        refine ⟨RawForeign10.f7_same_trace10 writes exec pool ix.program_id _ complete program rows,?_⟩
        intro key nf withdrawal
        exact False.elim (program withdrawal.1)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @root_step11
#print axioms root_step11
end AspisRefine.State.RawSequence11
end
