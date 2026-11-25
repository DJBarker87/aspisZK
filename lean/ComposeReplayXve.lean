import ComposeReplayXvd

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


attribute [local irreducible] pubOf50 publishX attachAttemptX replayLogX
set_option maxRecDepth 16384

section ExtendedModelX
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : CanonicalWords18 base) (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (tower : TowerBasis base) (pre : Columns F 10) (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (queryPoint : Nat → F × F) (foldPoint : Nat → E × E) (hpre : pre ∈ typedColumns base)
  {C D : Type} (s : CallInputs21 C D) (store : Store)
  (sigma : ↥(sourceShared35 s store) → State) {Pi : Type} (publish0 : Publication → Pi) (pv : State)

/-- Finite encodings preserve the attempt's replay-carrying output. -/
def finiteAttemptX (k : Nat) (x : Slice38 s store) : Outcome31 (ReplayImageX g rep ext s store publish0 pv) :=
  mapOutcomeX (encodeReplayX g rep ext s store publish0 pv) (attemptFX s store sigma publish0 pv () k x)

def finitePublishX (k : Nat) (cu : TCs42 s store × (URecord F 22 × V F E 10 64 22))
    (tr : TRIndex33 (guarded33 s store) → State) : ReplayImageX g rep ext s store publish0 pv :=
  encodeReplayX g rep ext s store publish0 pv (publishX g rep ext s store publish0 pv (s.data k).coins.1 cu tr)

def finiteStageX (k : Nat) (x : Slice38 s store) : Outcome31 (ReplayImageX g rep ext s store publish0 pv) :=
  mapOutcomeX (encodeReplayX g rep ext s store publish0 pv)
    (stagedInstX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 pv k x)

def finitePublicX (k : Nat) (x : Slice38 s store) : Outcome31 (ReplayImageX g rep ext s store publish0 pv) :=
  publicStagedAttempt32 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (finitePublishX g rep ext s store publish0 pv k) (env42 s store sigma k) (gates42 s store) ()
    (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
    (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) x

/-- The finite stage uses exactly the finite image of the extended publisher. -/
theorem finiteStage_eqX (k : Nat) (x : Slice38 s store) :
    finiteStageX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 pv k x =
    stagedAttempt32 pivot base (ConcreteSources.aSource base 10)
      (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
      (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
      (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
      (finitePublishX g rep ext s store publish0 pv k) (env42 s store sigma k) (gates42 s store) ()
      (arith42 s store sigma k) (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
      (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre) x := by
  unfold finiteStageX stagedInstX finitePublishX
  rw [staged_mapX]

/-- Off the retained arithmetic stop, the finite stage equals the public stage. -/
theorem finiteStage_off_stopX (k : Nat) (x : Slice38 s store) (safe : ¬ StopCut43 s store sigma k x) :
    finiteStageX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 pv k x =
    finitePublicX pivot g base words rep ext layout tower pre index variant terminal queryPoint foldPoint hpre
      s store sigma publish0 pv k x := by
  rw [finiteStage_eqX]
  unfold finitePublicX
  apply off_stop43 pivot base (ConcreteSources.aSource base 10)
    (ConcreteSources2Pivot.bSource2 pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g)) terminal
    (ConcreteSources2Pivot.bTyped pivot g base (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (issued42 g rep ext queryPoint foldPoint s store) id (joint42 pivot g base words layout tower s store)
    (finitePublishX g rep ext s store publish0 pv k) (env42 s store sigma k) (gates42 s store) ()
    (arith42 s store sigma k (F := F) (n := 10))
    (W42 pivot g rep ext pre index variant queryPoint foldPoint s store)
    (hW42 pivot g base rep ext pre index variant queryPoint foldPoint s store hpre)
    (fun x => StopCut43 s store sigma k x) _ x safe
  intro t ht
  funext site
  by_contra hne
  exact ht ⟨site,hne⟩

#print axioms finiteStage_eqX
#print axioms finiteStage_off_stopX
end ExtendedModelX
end PTOP.ComposeReplayX
end
