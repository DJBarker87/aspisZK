import E2EPortHNightCampaignStage2
import AspisBlitzRustConvW9Emit

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.ReplyBit

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX1
open AspisRefine AspisRefine.Stage2 AspisBlitzRustConvW5
open AspisE2E.PortH.Night AspisE2E.PortH.Night.Sha
open AspisR1 OraclePortStoredExperimentC4
open aspis_statement.pool_v1.pair_forest_terminal

abbrev StageReturned (A : Type) := Result (core.result.Result A solana_program_error.ProgramError)

def afterInputs {A : Type} (next : Statement → Join.Public → Slice U8 → StageReturned A)
    (input : StageReturned CallerInputs) : StageReturned A := do
  let preflight ← input
  match preflight with
  | .Err err => .ok (.Err err)
  | .Ok (s, pub, proof) => next s pub proof

private theorem afterInputs_bind {A X : Type}
    (next : Statement → Join.Public → Slice U8 → StageReturned A)
    (r : Result X) (k : X → StageReturned CallerInputs) :
    afterInputs next (Aeneas.Std.bind r k) =
    Aeneas.Std.bind r (fun a => afterInputs next (k a)) := by
  unfold afterInputs
  rw [Aeneas.Std.bind_assoc]

/-- The oracle-free preflight is the complete prefix, including every
returned program error, outer failure and divergence. -/
theorem entry_afterInputs {A : Type}
    (next : Statement → Join.Public → Slice U8 → StageReturned A) (c : EntryContext) :
    entry next c.program_id c.accounts c.data c.current_slot = afterInputs next (callerInputs c) := by
  unfold callerInputs entry
  dsimp only
  repeat' first
    | rw [afterInputs_bind]; congr 1; funext
    | solve | simp only [afterInputs, bind_ok]
    | split
  all_goals
    rename_i residual
    cases residual with
    | Ok impossible => cases impossible
    | Err error =>
      simp only [afterInputs,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bind_tc_eq, bind_ok]

theorem finish_control (inst : aspis_core.digest.Digest32 Unit)
    (s : Statement) (pub : Join.Public) (proof : Slice U8) :
    finish inst s pub proof = (do
      let outcome ← aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved inst pub proof ()
      match outcome with
      | .Ok _ => r1_pool_adapter.emit_result s
      | .Err err =>
        let code ← AspisX1.error err
        .ok (.Err code)) := by
  unfold finish
  congr 1
  funext outcome
  cases outcome <;>
    simp only [core.result.Result.map_err,
      AspisX1.P.Insts.CoreOpsFunctionFnOnceTupleErrorProgramError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_tc_eq, bind_ok, Aeneas.Std.bind_assoc] <;> rfl

theorem mapped_error_code (err : aspis_r1_cost_probe.verifier.Error)
    (code : solana_program_error.ProgramError)
    (logged : AspisX1.error err = .ok code) :
    code = .InvalidInstructionData := by
  unfold AspisX1.error at logged
  rw [AspisRefine.Parser.bind_eq_ok_iff] at logged
  obtain ⟨_, _, sends⟩ := logged
  rw [AspisRefine.Parser.bind_eq_ok_iff] at sends
  obtain ⟨_, _, done⟩ := sends
  exact (Result.ok_injective done).symm

private theorem caller_validates (c : EntryContext) (s : Statement)
    (pub : Join.Public) (proof : Slice U8)
    (input : callerInputs c = .ok (.Ok (s, pub, proof))) :
    validate_pool_v1_pair_forest_terminal_statement_v1 s = .ok (.Ok ()) := by
  obtain ⟨s', p', proof', valid, _, found⟩ := entry_success
    (fun t p b => .ok (.Ok (t, p, b))) c.program_id c.accounts c.data c.current_slot
    (s, pub, proof) input
  cases core.result.Result.Ok.inj (Result.ok_injective found)
  exact valid

theorem finish_rejected_code (inst : aspis_core.digest.Digest32 Unit)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (valid : validate_pool_v1_pair_forest_terminal_statement_v1 s = .ok (.Ok ()))
    (code : solana_program_error.ProgramError) (returned : finish inst s pub proof = .ok (.Err code)) :
    code = .InvalidInstructionData := by
  rw [finish_control] at returned
  rw [AspisRefine.Parser.bind_eq_ok_iff] at returned
  obtain ⟨outcome, _, out⟩ := returned
  cases outcome with
  | Ok u =>
    obtain ⟨bytes, emits⟩ := AspisBlitzRustConvW9.emit_result_converse s valid
    change r1_pool_adapter.emit_result s = .ok (.Err code) at out
    rw [emits] at out
    cases Result.ok_injective out
  | Err err =>
    rw [AspisRefine.Parser.bind_eq_ok_iff] at out
    obtain ⟨mapped, logged, read⟩ := out
    exact (core.result.Result.Err.inj (Result.ok_injective read)).symm.trans
      (mapped_error_code err mapped logged)

/-- No digest evaluation occurs in this reconstruction. Early errors
are reproduced by the literal preflight, and returned verifier
rejections use the normalized post-preflight program error. -/
def observationFromBit (c : EntryContext) (accepted : Bool) : StageReturned Observation :=
  afterInputs (fun s pub proof =>
    if accepted then
      Aeneas.Std.bind (r1_pool_adapter.emit_result s) fun out =>
        .ok (match out with | .Ok bytes => .Ok (s, pub, proof, bytes) | .Err e => .Err e)
    else .ok (.Err .InvalidInstructionData)) (callerInputs c)

/-- Acceptance implies the exact same unobserved output and public
inputs across SHA tables. Neither the hash nor a verifier execution is
needed to reconstruct the accepted buffer from the fixed preflight. -/
theorem accepted_observation_from_context (c : EntryContext) (H : Oracle)
    (o : Observation) (run : observed (dig H) c = .ok (.Ok o)) :
    observationFromBit c true = .ok (.Ok o) := by
  obtain ⟨s, pub, proof, input, leaf⟩ := entry_caller_inputs (captureFinish (dig H))
    c.program_id c.accounts c.data c.current_slot o run
  obtain ⟨out, same, finishRun⟩ := capture_success (dig H) s pub proof o leaf
  subst o
  have verified := finish_success (dig H) s pub proof out finishRun
  change aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () =
    .ok (.Ok ()) at verified
  rw [finish_control, verified, bind_ok] at finishRun
  simp only [observationFromBit, input, afterInputs, bind_ok, finishRun, ite_true]

theorem rejected_observation_from_context (c : EntryContext) (H : Oracle)
    (code : solana_program_error.ProgramError) (run : observed (dig H) c = .ok (.Err code)) :
    observationFromBit c false = .ok (.Err code) := by
  unfold observed at run
  rw [entry_afterInputs] at run
  rcases AspisE2E.PoolCostF.result_trichotomy (callerInputs c) with
    ⟨out, input⟩ | ⟨err, failed⟩ | diverged
  · cases out with
    | Err err =>
      simpa only [observationFromBit, input, afterInputs, bind_ok] using run
    | Ok tuple =>
      obtain ⟨s, pub, proof⟩ := tuple
      simp only [input, afterInputs, bind_ok, captureFinish] at run
      rw [AspisRefine.Parser.bind_eq_ok_iff] at run
      obtain ⟨out, finishRun, captured⟩ := run
      cases out with
      | Ok bytes => cases Result.ok_injective captured
      | Err err =>
        have same := core.result.Result.Err.inj (Result.ok_injective captured)
        subst err
        have norm := finish_rejected_code (dig H) s pub proof (caller_validates c s pub proof input)
          code finishRun
        subst code
        simp only [observationFromBit, input, afterInputs, bind_ok, Bool.false_eq_true, ite_false]
  · simp only [failed, afterInputs, bind_fail] at run
    exact False.elim (QueryForm.fail_ne_ok _ _ run)
  · simp only [diverged, afterInputs, bind_div] at run
    exact False.elim (QueryForm.div_ne_ok _ run)

theorem returned_observation_from_rustVerdict
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (c : EntryContext) (H : Oracle) (out : core.result.Result Observation solana_program_error.ProgramError)
    (run : observed (dig H) c = .ok out) :
    observationFromBit c (rustVerdict H c) = .ok out := by
  have eq := stage2Reads_bit D d ContractAny H c
  rw [(stage2Reads_spec H c).1, run] at eq
  rw [← eq]
  cases out with
  | Ok o => exact accepted_observation_from_context c H o run
  | Err e => exact rejected_observation_from_context c H e run

/-- The raw feedback needed in addition to the Boolean branch is the
outer result status. Failure carries its exact Aeneas error. -/
def resultFeedback (result : StageReturned Observation) : Result Bool := do
  let out ← result
  .ok (match out with | .Ok _ => true | .Err _ => false)

theorem observation_from_resultFeedback (c : EntryContext) (H : Oracle) :
    Aeneas.Std.bind (resultFeedback (observed (dig H) c)) (observationFromBit c) =
      observed (dig H) c := by
  rcases AspisE2E.PoolCostF.result_trichotomy (observed (dig H) c) with
    ⟨out, returned⟩ | ⟨err, failed⟩ | diverged
  · cases out with
    | Ok o =>
      simpa only [resultFeedback, returned, bind_ok] using
        accepted_observation_from_context c H o returned
    | Err e =>
      simpa only [resultFeedback, returned, bind_ok] using
        rejected_observation_from_context c H e returned
  · simp only [resultFeedback, failed, bind_fail]
  · simp only [resultFeedback, diverged, bind_div]

/-- On passed preflight, the only remaining outer stop is a stop of the
verifier, or of its logging/error mapping after a returned rejection. -/
theorem admitted_outer_stop (c : EntryContext) (H : Oracle)
    (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (input : callerInputs c = .ok (.Ok (s, pub, proof))) :
    let verify := aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved (dig H) pub proof ()
    (¬ ∃ out, observed (dig H) c = .ok out) ↔
      (¬ ∃ result, verify = .ok result) ∨
      (∃ err, verify = .ok (.Err err) ∧ ¬ ∃ code, AspisX1.error err = .ok code) := by
  dsimp only
  unfold observed
  rw [entry_afterInputs]
  simp only [input, afterInputs, bind_ok, captureFinish, finish_control]
  rcases AspisE2E.PoolCostF.result_trichotomy
      (aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved (dig H) pub proof ()) with
    ⟨outcome, returned⟩ | ⟨err, failed⟩ | diverged
  · cases outcome with
    | Ok _ =>
      obtain ⟨out, valid⟩ :=
        AspisBlitzRustConvW9.emit_result_converse s (caller_validates c s pub proof input)
      simp [returned, valid, bind_ok]
    | Err err =>
      rcases AspisE2E.PoolCostF.result_trichotomy (AspisX1.error err) with
        ⟨code, logged⟩ | ⟨failure, logFailed⟩ | logDiverged
      · simp [returned, logged, bind_ok]
      · simp [returned, logFailed, bind_ok, bind_fail, QueryForm.fail_ne_ok]
      · simp [returned, logDiverged, bind_ok, bind_div, QueryForm.div_ne_ok]
  · simp [failed, bind_fail, QueryForm.fail_ne_ok]
  · simp [diverged, bind_div, QueryForm.div_ne_ok]

#print axioms entry_afterInputs
#print axioms finish_control
#print axioms mapped_error_code
#print axioms accepted_observation_from_context
#print axioms returned_observation_from_rustVerdict
#print axioms observation_from_resultFeedback
#print axioms admitted_outer_stop
end AspisE2E.PortH.G1.ReplyBit
