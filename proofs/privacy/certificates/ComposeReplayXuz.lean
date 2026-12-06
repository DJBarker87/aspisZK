import ComposeReplayXuy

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


section FiniteReplayX
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  {C D : Type} (s : CallInputs21 C D) (store : Store) {Pi : Type} (publish0 : Publication → Pi) (pv : State)

/-- A finite source of every model publication, indexed by attempt. -/
def ReplayDomainX := Fin 8 × (TCs42 s store × (URecord F 22 × V F E 10 64 22)) ×
    (TRIndex33 (guarded33 s store) → State)

noncomputable instance replayDomainFintypeX : Fintype (ReplayDomainX (F:=F) (E:=E) s store) := by
  unfold ReplayDomainX TCs42 SpecAttemptPivot.V LateRowsPivot.URecord LateRowsPivot.Full LateRowsPivot.Late LateRowsPivot.Tail
    LateRowsPivot.Endpoints LateRowsPivot.Originals EarlyRows.Chart EarlyRows.Early EarlyRows.Rounds
    EarlyRows.Wire EarlyRows.Free EarlyRows.Claims EarlyRows.UClaims FoldCoset.Opening ProtocolRecords.Vec
  infer_instance

/-- Only reachable extended model publications form the finite output carrier. -/
def ReplayImageX := Set.range (fun d : ReplayDomainX (F:=F) (E:=E) s store =>
  publishX g rep ext s store publish0 pv (s.data d.1.val).coins.1 d.2.1 d.2.2)

noncomputable instance replayImageFintypeX : Fintype (ReplayImageX g rep ext s store publish0 pv) := by
  unfold ReplayImageX
  exact Fintype.ofFinite _

/-- The finite carrier forgets to the concrete publication and replay list. -/
def imagePublishX (k : Fin 8) (cu : TCs42 s store × (URecord F 22 × V F E 10 64 22))
    (tr : TRIndex33 (guarded33 s store) → State) : ReplayImageX g rep ext s store publish0 pv :=
  ⟨publishX g rep ext s store publish0 pv (s.data k.val).coins.1 cu tr, ⟨(k,cu,tr),rfl⟩⟩

#print axioms replayDomainFintypeX
#print axioms replayImageFintypeX
#print axioms imagePublishX
end FiniteReplayX
end PTOP.ComposeReplayX
end
