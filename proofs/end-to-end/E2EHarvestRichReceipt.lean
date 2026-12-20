import E2EHarvestRichSource
import E2EPortHG1MorningLabelledSource
set_option autoImplicit false
noncomputable section
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (Tape Model)


open AspisE2E.HarvestLimit AspisE2E.CampaignConservation


open AspisRefine.Payment AspisRefine AspisE2E.PortH.G3


open AspisE2E.PortH.G1.ReplyCut
open Aeneas.Std (Result)

namespace Rich
open AspisE2E.PortH.G1

def bit (b : FeedbackSymbol) : Bool := decide (b = 1)

theorem verdict (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (H : Oracle) :
    (fun c => bit (source H c)) = rustVerdict H := by
  funext c
  have h := sourceFeedbackProgram_verdict D d contract H c
  rw [(sourceFeedbackProgram_exact H c).1] at h
  exact h

variable {S R : Type} (flow : Flow S) (pad : EntryContext) (n : Nat) (s : S)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k w : Nat)

def runs (V : Model) (H : Oracle) : Tape :=
  (Labelled.shadow V (source H) bit (live flow pad n s w) H k Labelled.History.empty).map
    Labelled.Record.verdict

include D d in
theorem live_exact (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (V : Model) (H : Oracle) (xs : List Tick)
    (aligned : xs = timeline flow H (source H) n s) (cap : ticksCost xs ≤ w) :
    runs flow pad n s k w V H = (render pad H (rustVerdict H) V k xs []).1 := by
  subst xs
  have eq := shadow_render flow pad (n,s) w H V (source H) bit k n s Labelled.History.empty rfl cap
  rw [verdict D d contract H] at eq
  exact eq

theorem receipt_exact (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (driver : Program Bytes State R) (ticks : R → List Tick) (H : Oracle)
    (aligned : ticks (eval H driver).2 = timeline flow H (source H) n s)
    (cap : ticksCost (ticks (eval H driver).2) ≤ w) :
    let V := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
    let actual := eval H (receipt pad D d k driver ticks)
    actual.2 = ((eval H driver).2, runs flow pad n s k w V H) ∧
      ∃ post, actual.1 = (eval H driver).1 ++ post ∧ post.length ≤ 2696*k := by
  obtain ⟨same, bound⟩ := materialize_exact pad D d contract H k (ticks (eval H driver).2) []
  simp only [receipt, eval_bind, eval, List.append_nil]
  rw [same, live_exact flow pad n s D d k w contract _ H _ aligned cap]
  exact ⟨rfl, _, rfl, bound⟩

#print axioms live_exact
#print axioms receipt_exact
end Rich
end AspisE2E.Interactive
