import E2EHarvestRichPoint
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



theorem point_budget {S : Type} (flow : Flow S) (pad : EntryContext) (n : Nat) (s : S)
    (w : Nat) (H G : Oracle) (V : Model) (k : Nat) (own : ShaHistory)
    (hist : List (EntryContext × Bool)) :
    ownReads V id (atWorld H (live flow pad n s w)) G k own hist ≤ w - own.length := by
  induction k generalizing own hist with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have cap : (eval G (atWorld H (live flow pad n s w) own hist)).1.length ≤ w - own.length := by
      simp only [atWorld,live,limited,eval_bind,eval,List.append_nil]
      exact bounded _ _ _
    rw [ownReads]
    apply (Nat.add_le_add_left (ih _ _) _).trans
    rw [List.length_append]
    omega

#print axioms point_budget
end Rich
end AspisE2E.Interactive
