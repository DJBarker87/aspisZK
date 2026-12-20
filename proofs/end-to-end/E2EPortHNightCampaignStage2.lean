import E2EPortHNightSharedFeedback

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std Aeneas.Std.Result AspisRefine AspisRefine.Stage2
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisBlitzRustConvW5 AspisE2E.NativeJoin
open AspisE2E.PortH.Night.QueryForm

abbrev Stage2Outcome :=
  Result (core.result.Result Observation AspisX1.solana_program_error.ProgramError)

def stage2Reads (c : EntryContext) : Program Bytes State Stage2Outcome :=
  memoProgram (Classical.choose (QueryForm.X1.observed_program c))

theorem stage2Reads_spec (H : Oracle) (c : EntryContext) :
    (eval H (stage2Reads c)).2 = observed (dig H) c ∧
    (eval H (stage2Reads c)).1.length ≤ 1585 := by
  unfold stage2Reads
  rw [memoProgram_eval, hcHistory_length]
  exact ⟨(Classical.choose_spec (QueryForm.X1.observed_program c)).1 H,
    (Classical.choose_spec (QueryForm.X1.observed_program c)).2 H⟩

/-- This is the campaign observation of Stage2. Retain the full outcome for
the CPI adapter and issue only the bit to the next adversary segment. -/
def stage2Bit (r : Stage2Outcome) : Bool :=
  match r.match with
  | .ok (.Ok _) => true
  | _ => false

theorem stage2Reads_bit (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H : Oracle) (c : EntryContext) :
    stage2Bit (eval H (stage2Reads c)).2 = rustVerdict H c := by
  classical
  rw [(stage2Reads_spec H c).1]
  have accepted : rustVerdict H c = true ↔
      ∃ o, observed (dig H) c = .ok (.Ok o) := by
    constructor
    · intro h
      unfold rustVerdict at h
      obtain ⟨_, o, ho, _⟩ := of_decide_eq_true h
      exact ⟨o, ho⟩
    · intro h
      obtain ⟨bytes, stage⟩ := (observed_acceptance_iff (dig H) c).mp h
      exact (stage2_entry_ok_rustVerdict_true D d ContractAny H c bytes stage).1
  cases tr : stage2Bit (observed (dig H) c) <;> cases verdict : rustVerdict H c
  · rfl
  · obtain ⟨o, ho⟩ := accepted.mp verdict
    rw [ho] at tr
    cases tr
  · exfalso
    apply Bool.noConfusion (verdict.symm.trans (accepted.mpr ?_))
    rcases AspisE2E.PoolCostF.result_trichotomy (observed (dig H) c) with
      ⟨out, ho⟩ | ⟨err, ho⟩ | ho
    · cases out with
      | Ok o => exact ⟨o, ho⟩
      | Err e => rw [ho] at tr; cases tr
    · rw [ho] at tr
      cases tr
    · rw [ho] at tr
      cases tr
  · rfl

theorem stage2Reads_invocation (dc : AspisRefine.Payment.DataCells)
    (lc : AspisRefine.Payment.LamportCells) (H : Oracle)
    (ix : AspisX2.solana_instruction.Instruction)
    (infos : Slice AspisX2.solana_account_info.AccountInfo)
    (c : EntryContext)
    (snapshot : AspisRefine.Payment.paymentOwnedEntry
      (AspisRefine.Payment.paymentCpiEntry dc lc infos) = .ok (c.accounts, c.current_slot))
    (pid : c.program_id = ix.program_id) (data : c.data = ix.data.slice) :
    observedReply c.program_id (eval H (stage2Reads c)).2 =
      (oracleSpec dc lc H).vr.invoke_for_return_data_v1 () ix infos := by
  rw [(stage2Reads_spec H c).1, verifier_reply_observed, snapshot, bind_ok]
  cases c
  dsimp only at pid data
  subst_vars
  rfl

#print axioms stage2Reads_spec
#print axioms stage2Reads_bit
#print axioms stage2Reads_invocation

end AspisE2E.PortH.Night.Sha
