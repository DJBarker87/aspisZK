import AspisStateRawSpendSelection13

/-! Every ASQ8 terminal variant: emitted `.PrivateTransfer` (brief: Transfer)
and `.Withdrawal`. The enum has exactly these two constructors. Classification
completeness from raw success is reserved for round 14. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1
open RawSequence11 Logged28 Combined30 Faithful31 VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
/-- F5 and F6 are applied, not assumed as root summaries. -/
theorem root_step13 (writes : Writes6) (exec : Exec6)
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (root : Execution21) (success : root.RootSuccess)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root)
    (rows : RootRows11 pool system root) :
    (∀ key nf, Recorded1 pool root.pre key nf → Recorded1 pool root.post key nf) ∧
    (∀ key nf, Spend1 pool root key nf →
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
        have admitted := spend_selection13 eqRow bytesRow sliceEq pool ix accounts
          signers before after body outcome entryOwner borrow key nf withdrawal
        obtain ⟨_,tag,inputs,layout,account,load,nullifier,plan,index,keyeq⟩ := withdrawal
        have recorded := (scope.2.2 tag).2 inputs layout account nf load plan index nullifier
        rw [keyeq] at recorded
        exact ⟨admitted.1,recorded⟩
      · simp only [RootRows11,ite_eq_right program] at rows
        refine ⟨RawForeign10.f7_same_trace10 writes exec pool ix.program_id _ complete program rows,?_⟩
        intro key nf withdrawal
        exact False.elim (program withdrawal.1)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @root_step13
#print axioms root_step13
end AspisRefine.State.RawSpend13
end
