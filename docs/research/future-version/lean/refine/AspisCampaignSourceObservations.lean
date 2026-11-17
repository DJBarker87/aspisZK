import AspisStage2Observed
import AspisAdapterReturn
import AspisCampaignObservedExecution

/-! Round 9. Exact emitted rejection equations and explicit OPEN replay rows.
No replay row below is assumed by a theorem. Aeneas Result does not carry
machine traces, runtime logs, return-data state, or a compute meter. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SourceObservations
open Aeneas Aeneas.Std AspisX1
open AspisRefine AspisRefine.Stage2 AspisRefine.Join
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw

/-- Application log argument, before the runtime logging boundary. -/
def errorText : aspis_r1_cost_probe.verifier.Error → Str
  | .Parse => toStr "r1:error:Parse"
  | .Semantic => toStr "r1:error:Semantic"
  | .Transcript => toStr "r1:error:Transcript"
  | .Relation => toStr "r1:error:Relation"
  | .Merkle => toStr "r1:error:Merkle"
  | .Query => toStr "r1:error:Query"
  | .Checkpoint => toStr "r1:error:Checkpoint"
  | .Allocation => toStr "r1:error:Allocation"

/-- All eight emitted cases; not an identification with the model verdict. -/
theorem error_log_exact (e : aspis_r1_cost_probe.verifier.Error) :
    error_log e = .ok (errorText e) := by cases e <;> rfl

/-- Preserves the logging boundary's failure/abort behavior as well as success.
No contract saying that logging succeeds is silently inserted. -/
theorem error_exact (e : aspis_r1_cost_probe.verifier.Error) :
    error e = (do
      solana_msg.sol_log (errorText e)
      Result.ok solana_program_error.ProgramError.InvalidInstructionData) := by
  unfold error
  rw [error_log_exact]
  simp only [bind_tc_eq, bind_ok]

/-- Rejected inner verification never reaches emit_result in this suffix.
The remaining effect is precisely the emitted error/log boundary. -/
theorem finish_rejected (inst : aspis_core.digest.Digest32 Unit)
    (s : Statement) (pub : Public) (proof : Slice U8)
    (e : aspis_r1_cost_probe.verifier.Error)
    (h : aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
      inst pub proof () = .ok (.Err e)) :
    finish inst s pub proof = (do
      let pe ← error e
      Result.ok (core.result.Result.Err pe)) := by
  unfold finish
  rw [h]
  simp only [bind_ok, core.result.Result.map_err,
    P.Insts.CoreOpsFunctionFnOnceTupleErrorProgramError.call_once,
    bind_tc_eq, Aeneas.Std.bind_assoc]
  congr 1
  funext pe
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  simp only [bind_tc_eq, bind_ok]

/-- Whole outer route guard, before account inspection. -/
theorem instruction_not_admitted (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (h : pool_route.admitted data = .ok false) :
    process_r1_cost_probe_instruction program accounts data =
      .ok (.Err solana_program_error.ProgramError.InvalidInstructionData) := by
  simp only [process_r1_cost_probe_instruction, h, bind_ok, Bool.false_eq_true, ite_false]

/-- Every clean adapter ProgramError propagates, with no return-data call in
this suffix. This is not restricted to the eight verifier errors. -/
theorem instruction_adapter_rejected (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (e : solana_program_error.ProgramError)
    (ha : pool_route.admitted data = .ok true)
    (hp : r1_pool_adapter.process program accounts data = .ok (.Err e)) :
    process_r1_cost_probe_instruction program accounts data = .ok (.Err e) := by
  unfold process_r1_cost_probe_instruction
  rw [ha]
  simp only [bind_ok, ite_true, hp, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  simp only [bind_tc_eq, bind_ok]

/-- Fixed submission's complete MODEL run, with the round-8 carrier. -/
def modelRun (D : AspisR1.LiteralByteProtocol.Decoder)
    (input : AspisR1.OraclePortStoredExperimentC4.Input) (H : Bytes → State) :
    AspisCampaign.Observed.VerifierRun :=
  eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)

/-- OPEN R9-ERR-REPLAY. Unlike accepted-run refinement, this quantifies over
all H and retains every clean verifier error and every Aeneas failure.
InputImage only relates public/proof bytes; it asserts no acceptance. -/
def VerifierResultFactorisation (D : AspisR1.LiteralByteProtocol.Decoder) : Prop :=
  ∀ pub proof input, InputImage pub proof input →
    ∃ observe : AspisCampaign.Observed.VerifierRun →
        Result (core.result.Result Unit aspis_r1_cost_probe.verifier.Error),
      ∀ H : Bytes → State,
        aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
          (dig H) pub proof () = observe (modelRun D input H)

/-- OPEN R9-WRAPPER-RESULT. Fixed owned context and fixed model submission;
the observation closure may capture both. Covers early rejection and result
encoding failure too. No assertion that every context has an InputImage. -/
def EntryResultFactorisation (D : AspisR1.LiteralByteProtocol.Decoder)
    (c : EntryContext) (input : AspisR1.OraclePortStoredExperimentC4.Input) : Prop :=
  ∃ observe : AspisCampaign.Observed.VerifierRun →
      Result (core.result.Result ResultBytes solana_program_error.ProgramError),
    ∀ H : Bytes → State,
      entry (finish (dig H)) c.program_id c.accounts c.data c.current_slot =
        observe (modelRun D input H)

set_option pp.fullNames true
#check @error_log_exact
#print axioms error_log_exact
#check @error_exact
#print axioms error_exact
#check @finish_rejected
#print axioms finish_rejected
#check @instruction_not_admitted
#print axioms instruction_not_admitted
#check @instruction_adapter_rejected
#print axioms instruction_adapter_rejected
#print VerifierResultFactorisation
#print EntryResultFactorisation
end AspisCampaign.SourceObservations
end
