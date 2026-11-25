import ComposeReplayXhc

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
local infix:25 " ≃ₑ " => _root_.Equiv


def startAddrX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store) (r : Ready) : Bytes :=
  AspisRR.Repaired.frameAddress s.publicInput (.start (PVSim.PModel.foldRow s.publicInput H
    (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) r) 18 0))

def row0StateX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store) (r : Ready) : State :=
  lastState3 (eval H (treeCode s.publicInput
    (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) r) 18)).2

theorem prefix_start_slotX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (r : Ready)
    (accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Accepted r) :
    (sourceTranscript36s H s k st).1[PVSim.PModel.offset 18 19]? =
      some (startAddrX H s k st r, H (startAddrX H s k st r)) := by
  have T := prefix_accepted_reads36s H (attemptData7 (backbone21 s).data k st) s.publicInput s.history s.helper
    (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
    (backbone21 s).encodeC2 (backbone21 s).maskSum
    (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)) r accepted
  change (sourceTranscript36s H s k st).1 = _ at T
  rw [T, tree_body_prefix36s, List.append_assoc]
  have cnt := body_tree_count36s s.publicInput H (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) r) 18
  rw [List.getElem?_append_right (by rw [cnt])]
  simp only [cnt, Nat.sub_self, startAddrX]
  rfl

theorem row0_start_stateX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (r : Ready) : row0StateX H s k st r = H (startAddrX H s k st r) := by
  unfold row0StateX startAddrX
  rw [treeCode_eval, lastState3_run]

def earlyAddrX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (r : Ready) (row : Nat) (phase : Fin 3) : Bytes :=
  semanticRowAddress36s H (startAddrX H s k st r) (fun _ => (0, [])) row phase

theorem prefix_early_slotX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (r : Ready) (accepted : (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Accepted r)
    (row : Fin 2) (phase : Fin 3) :
    (sourceTranscript36s H s k st).1[A40 + 3*row.val + phase.val]? =
      some (earlyAddrX H s k st r row.val phase, H (earlyAddrX H s k st r row.val phase)) := by
  have T := prefix_accepted_reads36s H (attemptData7 (backbone21 s).data k st) s.publicInput s.history s.helper
    (paddingAt14m H (backbone21 s) (padding21 s) (attemptData7 (backbone21 s).data k st))
    (backbone21 s).encodeC2 (backbone21 s).maskSum
    (eval H (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)) r accepted
  have cnt : (eval H (treeCode s.publicInput (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) r) 18)).1.length = A40 := by
    rw [c1_full_count36s, height18_count36s, A40_eq]
  change (sourceTranscript36s H s k st).1 = _ at T
  rw [T, show A40 + 3*row.val + phase.val = A40 + (3*row.val + phase.val) by omega, app_slot40 _ _ A40 _ cnt]
  have st_eq := row0_start_stateX H s k st r
  fin_cases row <;> fin_cases phase <;> simp only [earlyAddrX, semanticRowAddress36s, semanticRail35,
    railBefore35, phaseInput35, decide_true, decide_false, Bool.false_eq_true, if_false, if_true] <;>
    rw [← st_eq] <;> rfl

#print axioms prefix_start_slotX
#print axioms prefix_early_slotX
end PTOP.ComposeReplayX
end
