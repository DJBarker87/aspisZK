import AspisPrivacyCertificate59iP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59j.lean (sha256 2bbb996f85579913): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59jP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP PTOP.AspisPrivacyCertificate59dP PTOP.AspisPrivacyCertificate59gP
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

def earlyAddr59 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (r : Ready) (row : Nat) (phase : Fin 3) : Bytes :=
  semanticRowAddress36s H (startAddr59 H s k st r) (fun _ => (0, [])) row phase

/-- Every phase of the first two semantic rows occupies its expected prefix slot. -/
theorem prefix_early_slot59 {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (r : Ready) (accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Accepted r)
    (row : Fin 2) (phase : Fin 3) :
    (sourceTranscript36s H s k st).1[A40 + 3*row.val + phase.val]? =
      some (earlyAddr59 H s k st r row.val phase, H (earlyAddr59 H s k st r row.val phase)) := by
  have T := prefix_accepted_reads36s H (attemptData7 (backbone21 s).data k st) s.publicInput s.history s.helper
    (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
    (backbone21 s).encodeC2 (backbone21 s).maskSum
    (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)) r accepted
  have cnt : (eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) r) 18)).1.length = A40 := by
    rw [c1_full_count36s, height18_count36s, A40_eq]
  change (sourceTranscript36s H s k st).1 = _ at T
  rw [T, show A40 + 3*row.val + phase.val = A40 + (3*row.val + phase.val) by omega, app_slot40 _ _ A40 _ cnt]
  have st_eq := row0_start_state59 H s k st r
  fin_cases row <;> fin_cases phase <;> simp only [earlyAddr59, semanticRowAddress36s, semanticRail35,
    railBefore35, phaseInput35, decide_true, decide_false, Bool.false_eq_true, if_false, if_true] <;>
    rw [← st_eq] <;> rfl

#print axioms prefix_early_slot59
end PTOP.AspisPrivacyCertificate59jP
