import AspisCampaignSourceObservations
import AspisParserCanonicalJoin

/-! Round 10: exact whole-domain front gate and result continuation.
These are source control-flow equations. The admitted continuation still
contains emitted cryptography; it is not a model-run replay witness. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.InputBoundary
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Parser AspisRefine.Join AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- Rust `?` for this error type, retaining outer aborts and divergence. -/
def continueVerifier (r : Result (core.result.Result Unit verifier.Error))
    (next : Result (core.result.Result Unit verifier.Error)) := do
  let v ← r
  match v with
  | .Ok _ => next
  | .Err e => .ok (.Err e)

/-- All slices, including malformed lengths. Reuses the P1 exact header row;
no arithmetic or wrapping-site proof is repeated. -/
theorem verifier_front_gate
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (inst : aspis_core.digest.Digest32 Unit) (pub : Public) (proof : Slice U8) :
    verifier.candidate.one_tx.verify_unobserved inst pub proof () =
      if AspisOneTx.acceptsSummed (modelBytes proof) then
        continueVerifier (verifier.candidate.canonical_scan proof)
          (joinPrepare inst pub proof () .NONE)
      else .ok (.Err verifier.Error.Parse) := by
  unfold verifier.candidate.one_tx.verify_unobserved
  rw [verify_hooked_stages]
  unfold verifyHookedStages
  rw [parse_packed_shape_result ContractNe]
  split <;> simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, bind_tc_eq, bind_ok]
  unfold joinScan continueVerifier
  congr 1
  funext r
  cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, bind_tc_eq, bind_ok]

/-- Wrong lengths are exactly Parse, for every public input and digest.
The check happens before the digest-dependent continuation. -/
theorem verifier_wrong_length
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (inst : aspis_core.digest.Digest32 Unit) (pub : Public) (proof : Slice U8)
    (hlen : proof.val.length ≠ 55815) :
    verifier.candidate.one_tx.verify_unobserved inst pub proof () =
      .ok (.Err verifier.Error.Parse) := by
  rw [verifier_front_gate ContractNe]
  have h : AspisOneTx.acceptsSummed (modelBytes proof) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have hl := ((AspisOneTx.acceptsSummed_iff _).mp ht).1
    exact hlen (by simpa only [modelBytes, List.length_map] using hl)
  rw [h]
  rfl

/-- A real result-factorisation witness on the entire header-rejection domain.
D and input are arbitrary: no model-image premise is needed for a constant
source result. This does not cover the admitted cryptographic continuation. -/
theorem header_rejection_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (pub : Public) (proof : Slice U8)
    (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (h : AspisOneTx.acceptsSummed (modelBytes proof) = false) :
    ∃ observe : AspisCampaign.Observed.VerifierRun →
        Result (core.result.Result Unit verifier.Error),
      ∀ H : Bytes → State,
        verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () =
          observe (SourceObservations.modelRun D input H) := by
  refine ⟨fun _ => .ok (.Err verifier.Error.Parse), ?_⟩
  intro H
  rw [verifier_front_gate ContractNe, h]
  rfl

/-- Exact suffix transformer for every verifier result, including opaque
Aeneas effects. Logging and emit_result remain literal emitted boundaries. -/
def finishResult (s : Statement)
    (r : Result (core.result.Result Unit verifier.Error)) :
    Result (core.result.Result ResultBytes solana_program_error.ProgramError) := do
  let r ← r
  match r with
  | .Ok _ => r1_pool_adapter.emit_result s
  | .Err e => do
    let pe ← error e
    .ok (.Err pe)

theorem finish_result_exact (inst : aspis_core.digest.Digest32 Unit)
    (s : Statement) (pub : Public) (proof : Slice U8) :
    finish inst s pub proof = finishResult s
      (verifier.candidate.one_tx.verify_unobserved inst pub proof ()) := by
  unfold finish finishResult
  congr 1
  funext r
  cases r with
  | Ok u =>
    cases u
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, bind_tc_eq]
  | Err e =>
    simp only [core.result.Result.map_err,
      P.Insts.CoreOpsFunctionFnOnceTupleErrorProgramError.call_once,
      bind_tc_eq, Aeneas.Std.bind_assoc]
    congr 1
    funext pe
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_tc_eq, bind_ok]

/-- The whole result of finish on a header rejection is oracle independent;
this includes failure of the opaque logging boundary. -/
theorem finish_header_rejection
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (inst : aspis_core.digest.Digest32 Unit)
    (s : Statement) (pub : Public) (proof : Slice U8)
    (h : AspisOneTx.acceptsSummed (modelBytes proof) = false) :
    finish inst s pub proof = (do
      solana_msg.sol_log (SourceObservations.errorText verifier.Error.Parse)
      .ok (.Err solana_program_error.ProgramError.InvalidInstructionData)) := by
  rw [finish_result_exact, verifier_front_gate ContractNe, h]
  simp only [Bool.false_eq_true, ite_false, finishResult, bind_tc_eq, bind_ok,
    SourceObservations.error_exact, Aeneas.Std.bind_assoc]
  congr 1
  funext u
  simp only [bind_ok]

/-- The precise model-image domain. No acceptance is asserted, and no caller
restriction is hidden. The off-33 messages are constructed from the parser. -/
theorem inputImage_exists_iff (pub : Public) (proof : Slice U8) :
    (∃ input, InputImage pub proof input) ↔
      (∃ mpub, Semantic.absPublic pub = .ok (some mpub)) ∧
      (∃ parsed, AspisOneTx.parseSummed (codecModelBytes proof) = some parsed) := by
  constructor
  · rintro ⟨input,mpub,parsed,hpub,hparse,_⟩
    exact ⟨⟨mpub,hpub⟩,⟨parsed,hparse⟩⟩
  · rintro ⟨⟨mpub,hpub⟩,⟨parsed,hparse⟩⟩
    exact ⟨{ stored := codecModelBytes proof, statement := mpub,
      proof := Messages.baseMsgs (codecModelBytes proof) parsed },
      mpub,parsed,hpub,hparse,rfl,rfl,fun _ _ => rfl⟩

set_option pp.fullNames true
#check @verifier_front_gate
#print axioms verifier_front_gate
#check @verifier_wrong_length
#print axioms verifier_wrong_length
#check @header_rejection_replay
#print axioms header_rejection_replay
#check @finish_result_exact
#print axioms finish_result_exact
#check @finish_header_rejection
#print axioms finish_header_rejection
#check @inputImage_exists_iff
#print axioms inputImage_exists_iff
end AspisCampaign.InputBoundary
end
