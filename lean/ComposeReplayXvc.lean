import ComposeReplayXvb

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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode PVSim.Causal.c2Code3 PVSim.Semantic.c2Input
local infix:25 " ≃ₑ " => _root_.Equiv


section ReplayEncodingX
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  {C D : Type} (s : CallInputs21 C D) (store : Store) {Pi : Type} (publish0 : Publication → Pi) (pv : State)

/-- A symbolic inhabitant supplies the total encoding fallback. -/
noncomputable def replayDefaultX : ReplayImageX g rep ext s store publish0 pv :=
  imagePublishX g rep ext s store publish0 pv 0 (fun _ => zero,(0,0)) (fun _ => zero)

/-- The fallback is only used for values outside the model's finite image. -/
noncomputable def encodeReplayX (p : Pi × List (Bytes × State)) : ReplayImageX g rep ext s store publish0 pv :=
  if h : p ∈ ReplayImageX g rep ext s store publish0 pv then ⟨p,h⟩ else replayDefaultX g rep ext s store publish0 pv

/-- ADDED membership hypothesis justifies the inverse projection. -/
theorem encodeReplay_valueX (p : Pi × List (Bytes × State))
    (member_added : p ∈ ReplayImageX g rep ext s store publish0 pv) :
    (encodeReplayX g rep ext s store publish0 pv p).val = p := by
  unfold encodeReplayX
  rw [dif_pos member_added]

/-- An indexed model publication encodes to its finite-image representative. -/
theorem encode_publishX (k : Fin 8) (cu : TCs42 s store × (URecord F 22 × V F E 10 64 22))
    (tr : TRIndex33 (guarded33 s store) → State) :
    encodeReplayX g rep ext s store publish0 pv (publishX g rep ext s store publish0 pv (s.data k.val).coins.1 cu tr) =
      imagePublishX g rep ext s store publish0 pv k cu tr := by
  apply Subtype.ext
  apply encodeReplay_valueX
  exact ⟨(k,cu,tr),rfl⟩

#print axioms replayDefaultX
#print axioms encodeReplay_valueX
#print axioms encode_publishX
end ReplayEncodingX
end PTOP.ComposeReplayX
end
