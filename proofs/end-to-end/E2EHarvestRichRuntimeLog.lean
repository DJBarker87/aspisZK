import E2EHarvestRuntimeLogPin
import E2EHarvestRichDiagnosticRisk
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

open AspisRefine.SemanticTranscript AspisRefine.SamplerValues
attribute [local irreducible] recordState causalState

theorem runtime_log_exact : runtimeLogReturns ↔ ¬ diagnosticRisk := by
  constructor
  · rintro ⟨r,p,m⟩ ⟨e,he,msg,tag,stop⟩
    apply stop
    rcases he with h|h|h <;> subst e <;>
      simp only [error_log,Result.ok.injEq] at tag <;> subst msg
    · exact r
    · exact p
    · exact m
  · intro safe
    refine ⟨?_,?_,?_⟩
    · by_contra stop
      exact safe ⟨.Relation,Or.inl rfl,_,rfl,stop⟩
    · by_contra stop
      exact safe ⟨.Parse,Or.inr (Or.inl rfl),_,rfl,stop⟩
    · by_contra stop
      exact safe ⟨.Merkle,Or.inr (Or.inr rfl),_,rfl,stop⟩

theorem runtime_log_of_unchanged_error
    (unchanged : ∀ e : verifier.Error, (e = .Relation ∨ e = .Parse ∨ e = .Merkle) →
      AspisX1.error e = .ok .InvalidInstructionData) :
    runtimeLogReturns := by
  exact runtime_log_iff_unchanged_error.mpr unchanged

#print axioms runtime_log_exact
#print axioms runtime_log_of_unchanged_error

end AspisE2E.PortH.G1.Labelled
