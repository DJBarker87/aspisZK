import AspisStateRawSpendFinal13

/-! F6's admission/address/physical-record conjunction for any Spend1 tuple.
The complete trace and RootRows11 are unchanged; no endpoint fact is assumed. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6
open RawDesign1 RawSequence11

theorem f6_spend13 (writes : Writes6) (exec : Exec6)
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState) (body : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (.call ix accounts signers before after true body) (.call ix accounts signers before after true body))
    (rows : RootRows11 pool system (.call ix accounts signers before after true body))
    (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (spend : Spend1 pool (.call ix accounts signers before after true body) key nf) :
    ¬ Occupied pool before key ∧ Recorded1 pool after key nf ∧
    ∃ master, Slice.index_usize accounts 0#usize = .ok master ∧
      RawAdmission9.Address9 pool master.key nf key := by
  have step := root_step13 writes exec pool system distinct
    (.call ix accounts signers before after true body) (by trivial) complete rows
  obtain ⟨eqRow,bytesRow,sliceEq,borrow,outcome,owners,_⟩ :=
    primitives13 pool system _ rows key nf spend
  have address := spend_selection13 eqRow bytesRow sliceEq pool ix accounts signers before after body
    outcome owners borrow key nf spend
  exact ⟨(step.2 key nf spend).1,(step.2 key nf spend).2,address.2⟩

#check @f6_spend13
#print axioms f6_spend13
end AspisRefine.State.RawSpend13
end
