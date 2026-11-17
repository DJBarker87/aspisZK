import AspisCampaignScanBoundary

/-! Exact replay of the maximal front-gate domain proved here. A rejected
cryptographic continuation is explicitly outside this theorem's scope. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.InputBoundary
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Parser AspisRefine.Join AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

/-- Result before any digest call, preserving the scan's complete outcome. -/
def frontResult (proof : Slice U8) : Result (core.result.Result Unit verifier.Error) :=
  if AspisOneTx.acceptsSummed (modelBytes proof) then
    verifier.candidate.canonical_scan proof else .ok (.Err verifier.Error.Parse)

/-- Exact complement of the emitted caller-admission domain; no accepted-run
contraposition is used. The cryptographic continuation is never entered. -/
theorem verifier_outside_admission
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (inst : aspis_core.digest.Digest32 Unit) (pub : Public) (proof : Slice U8)
    (h : ¬ PackedCallerAdmitted proof) :
    verifier.candidate.one_tx.verify_unobserved inst pub proof () = frontResult proof := by
  rw [verifier_domain_split ContractNe]
  unfold frontResult
  by_cases hh : AspisOneTx.acceptsSummed (modelBytes proof) = true
  · have hs : verifier.candidate.canonical_scan proof ≠ .ok (.Ok ()) := by
      intro hs
      apply h
      exact ⟨(parse_packed_shape_iff ContractNe proof).mpr hh, hs⟩
    simp only [hh, ite_true, hs, ite_false]
  · simp only [hh, Bool.false_eq_true, ite_false]

/-- One replay function returns both the entire verifier result and the
entire finish result. This includes all Error variants possible at these gates,
outer abort/divergence, and the reached logging boundary's own failure. -/
theorem boundary_result_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (s : Statement) (pub : Public) (proof : Slice U8)
    (input : AspisR1.OraclePortStoredExperimentC4.Input)
    (h : ¬ PackedCallerAdmitted proof) :
    ∃ observe : AspisCampaign.Observed.VerifierRun →
        (Result (core.result.Result Unit verifier.Error) ×
          Result (core.result.Result ResultBytes solana_program_error.ProgramError)),
      ∀ H : Bytes → State,
        (verifier.candidate.one_tx.verify_unobserved (dig H) pub proof (),
          finish (dig H) s pub proof) =
          observe (SourceObservations.modelRun D input H) := by
  refine ⟨fun _ => (frontResult proof, finishResult s (frontResult proof)), ?_⟩
  intro H
  rw [finish_result_exact, verifier_outside_admission ContractNe _ _ _ h]

set_option pp.fullNames true
#check @verifier_outside_admission
#print axioms verifier_outside_admission
#check @boundary_result_replay
#print axioms boundary_result_replay
end AspisCampaign.InputBoundary
end
