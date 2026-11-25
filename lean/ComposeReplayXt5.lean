import ComposeReplayXt4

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


/-- The semantic C2 root is the native C2 computation. -/
theorem semantic_c2_nativeX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : Publication) (q : Stage27 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    q.sem.c2 = (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready q.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18)).2.1 := by
  let d := attemptData7 (backbone21 s).data k st
  let c2 := (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18)).2.1
  have semantic := q.semantic
  rw [sem_run40] at semantic
  obtain ⟨raw,hs,hh,hp,hl,hz,semEq,other⟩ := semantic_data26 _ _ _ _ _ _ _ _ _ _ _ _ _ semantic
  show q.sem.c2 = _
  have hc2 : q.sem.c2 = c2 := by
    have hroot := congrArg (fun x : Semantic.Success => x.c2) semEq
    have hhelper := congrArg (fun x : Semantic.Success => x.helper) semEq
    change q.sem.helper = hs at hhelper
    change q.sem.c2 = Semantic.root s.publicInput H
      (Semantic.c2Input (nonceId d.coins.1) q.ready hs (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18 at hroot
    dsimp only [c2]
    rw [c2Code3_eval, hhelper]
    exact hroot
  exact hc2

#print axioms semantic_c2_nativeX
end PTOP.ComposeReplayX
end
