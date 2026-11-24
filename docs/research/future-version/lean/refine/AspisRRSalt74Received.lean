import AspisRRSalt74Campaign
import AspisRRSalt73Received

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt74
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70

theorem shift_reads (node : NodeAddress) (x : Public) (base : Nat) (e : SEvent) :
    eventReads node x (shiftEvent base e) = eventReads node x e := by
  cases e <;> rfl

theorem appendShifted_reads (node : NodeAddress) (x : Public)
    (es : List SEvent) (stages : List (List SEvent)) :
    (appendShifted es stages).flatMap (eventReads node x) =
      es.flatMap (eventReads node x) ++ stages.flatten.flatMap (eventReads node x) := by
  induction stages generalizing es with
  | nil => simp [appendShifted]
  | cons stage rest ih =>
    simp only [appendShifted, ih, List.flatMap_append, List.flatten_cons, List.flatMap_map,
      shift_reads, List.append_assoc]

theorem visit_agree {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run K (genI node D tape C dec)).2.2.2) :
    TableAgrees K v.history.table := by
  apply RoundSalt43.vagree_member K _ _ v hv
  apply RoundSalt43.vagree_experiment
  apply RoundSalt43.vagree_game
  intro a w hit
  simp [Round168.Fixed.initial, emptyTable] at hit

#print axioms shift_reads
#print axioms appendShifted_reads
#print axioms visit_agree
end AspisRR.RoundSalt74
end
