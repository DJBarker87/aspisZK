import AspisPrivacyCertificate59fP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59g.lean (sha256 54f1f4e90b87c28b): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59gP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP PTOP.AspisPrivacyCertificate59dP PTOP.AspisPrivacyCertificate59fP
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P PTOP.ComposeChallenge40P
open ComposeWidths35P ComposeFactor33P ComposeTerminal31P CausalWitness20P T1AssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

def startAddr59 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store) (r : Ready) : Bytes :=
  frameAddress s.publicInput (.start (PVSim.PModel.foldRow s.publicInput H
    (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) r) 18 0))

theorem prefix_start_slot59 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (r : Ready)
    (accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Accepted r) :
    (sourceTranscript36s H s k st).1[PVSim.PModel.offset 18 19]? =
      some (startAddr59 H s k st r, H (startAddr59 H s k st r)) := by
  have T := prefix_accepted_reads36s H (attemptData7 (backbone21 s).data k st) s.publicInput s.history s.helper
    (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
    (backbone21 s).encodeC2 (backbone21 s).maskSum
    (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)) r accepted
  change (sourceTranscript36s H s k st).1 = _ at T
  rw [T, tree_body_prefix36s, List.append_assoc]
  have cnt := body_tree_count36s s.publicInput H (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) r) 18
  rw [List.getElem?_append_right (by rw [cnt])]
  simp only [cnt, Nat.sub_self, startAddr59]
  rfl

theorem row0_start_state59 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (r : Ready) : row0State59 H s k st r = H (startAddr59 H s k st r) := by
  unfold row0State59 startAddr59
  rw [treeCode_eval, lastState3_run]

#print axioms prefix_start_slot59
#print axioms row0_start_state59
end PTOP.AspisPrivacyCertificate59gP
