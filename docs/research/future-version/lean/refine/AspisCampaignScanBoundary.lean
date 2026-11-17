import AspisCampaignInputBoundary

/-! Round 10. Exact three-way source partition, including outer Aeneas
failure and divergence at the canonical scan. The final branch is deliberately
left as the reached source continuation, not relabelled a model theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.InputBoundary
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Parser AspisRefine.Join AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

/-- A failed Rust result or nonreturning Aeneas result never runs next. -/
theorem continueVerifier_non_success
    (r next : Result (core.result.Result Unit verifier.Error))
    (h : r ≠ .ok (.Ok ())) : continueVerifier r next = r := by
  cases r with
  | ret r =>
    cases r with
    | Ok u => cases u; exact False.elim (h rfl)
    | Err e => simp only [continueVerifier, bind_tc_eq, bind_ok]
  | div => simp only [continueVerifier, bind_tc_eq, bind_div]
  | vis e k =>
    simp only [continueVerifier, bind_tc_eq, bind_vis]
    congr 1
    funext x
    cases e
    exact PEmpty.elim x

/-- Exhaustive exact emitted-domain split. No input length, public canonicality,
parse success, acceptance, or successful allocation premise is imposed. -/
theorem verifier_domain_split
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (inst : aspis_core.digest.Digest32 Unit) (pub : Public) (proof : Slice U8) :
    verifier.candidate.one_tx.verify_unobserved inst pub proof () =
      if AspisOneTx.acceptsSummed (modelBytes proof) then
        if verifier.candidate.canonical_scan proof = .ok (.Ok ()) then
          joinPrepare inst pub proof () .NONE
        else verifier.candidate.canonical_scan proof
      else .ok (.Err verifier.Error.Parse) := by
  classical
  rw [verifier_front_gate ContractNe]
  by_cases hh : AspisOneTx.acceptsSummed (modelBytes proof) = true
  · simp only [hh, ite_true]
    by_cases hs : verifier.candidate.canonical_scan proof = .ok (.Ok ())
    · simp only [hs, ite_true, continueVerifier, bind_tc_eq, bind_ok]
    · rw [if_neg hs, continueVerifier_non_success _ _ hs]
  · simp only [hh, Bool.false_eq_true, ite_false]

/-- Replay on the entire non-success scan domain. The constant observation
retains its exact Error or outer abort/divergence, rather than a Bool verdict. -/
theorem scan_rejection_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (pub : Public) (proof : Slice U8)
    (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (hs : verifier.candidate.canonical_scan proof ≠ .ok (.Ok ())) :
    ∃ observe : AspisCampaign.Observed.VerifierRun →
        Result (core.result.Result Unit verifier.Error),
      ∀ H : Bytes → State,
        verifier.candidate.one_tx.verify_unobserved (dig H) pub proof () =
          observe (SourceObservations.modelRun D input H) := by
  classical
  refine ⟨fun _ => if AspisOneTx.acceptsSummed (modelBytes proof) then
    verifier.candidate.canonical_scan proof else .ok (.Err verifier.Error.Parse), ?_⟩
  intro H
  rw [verifier_domain_split ContractNe]
  simp only [hs, ite_false]

/-- The model-image exclusion is exact. It is not evidence that every
non-image input returns before cryptography: those paths still need replay. -/
theorem outside_inputImage_iff (pub : Public) (proof : Slice U8) :
    ¬ (∃ input, InputImage pub proof input) ↔
      (¬ ∃ mpub, Semantic.absPublic pub = .ok (some mpub)) ∨
      AspisOneTx.parseSummed (codecModelBytes proof) = none := by
  classical
  rw [inputImage_exists_iff, not_and_or]
  cases h : AspisOneTx.parseSummed (codecModelBytes proof) <;> simp

set_option pp.fullNames true
#check @continueVerifier_non_success
#print axioms continueVerifier_non_success
#check @verifier_domain_split
#print axioms verifier_domain_split
#check @scan_rejection_replay
#print axioms scan_rejection_replay
#check @outside_inputImage_iff
#print axioms outside_inputImage_iff
end AspisCampaign.InputBoundary
end
