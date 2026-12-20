import E2EHarvestRichReceipt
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


/-- Pointwise witness for the ledger only. The fixed oracle must never be
supplied to an adversary in a probability bound. -/
def atWorld (H : Oracle) (a : Labelled.Driver Bytes State EntryContext FeedbackSymbol) :
    Adversary Bytes State EntryContext :=
  fun own hist => a own (hist.map fun p => (p.1, source H p.1))

theorem point_shadow (H : Oracle) (V : Model)
    (a : Labelled.Driver Bytes State EntryContext FeedbackSymbol)
    (k : Nat) (own full : ShaHistory) (hist : List (EntryContext × Bool)) :
    shadow V (fun c => bit (source H c)) (atWorld H a) H k own full hist =
    (Labelled.shadow V (source H) bit a H k
      ⟨own,full,hist.map fun p => (p.1,source H p.1)⟩).map Labelled.Record.verdict := by
  induction k generalizing own full hist with
  | zero => rfl
  | succ k ih =>
    rw [shadow, Labelled.shadow, List.map_cons]
    congr 1
    rw [ih]
    simp only [List.map_append, List.map_cons, List.map_nil]
    rfl

theorem point_runs {S : Type} (flow : Flow S) (pad : EntryContext) (n : Nat) (s : S)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k w : Nat)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (H : Oracle) :
    campaignRunsV D d (atWorld H (live flow pad n s w)) k H =
      runs flow pad n s k w (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) H := by
  unfold campaignRunsV
  rw [← verdict D d contract H]
  exact point_shadow H _ _ k [] [] []

#print axioms point_runs
end Rich
end AspisE2E.Interactive
