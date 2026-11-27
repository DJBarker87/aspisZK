import ComposeReplayXho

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


/-- Published data supplies the native semantic payloads in rows zero through fourteen. -/
theorem semantic_prefix_payloadsX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : Publication) (q : Stage27 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) pub) (answers : List State) :
    let c2 := (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready q.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18)).2.1
    ∀ i, i < 15 → semanticPayload10 ⟨pub, answers⟩ i =
      Semantic.payloads c2 ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper) i := by
  intro c2 i hi
  have root : pub.roots.2.1 = c2 := semantic_c2_publishedX H s k st pub q
  have mask : (⟨pub, answers⟩ : GamePublication).payload10 14 =
      Semantic.wide ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper) := by
    have h := semantic_row14_publishedX H s k st pub q
    have pred : (fun p : PublishedRecord8 => decide (p.row = 14)) = (fun p => p.row == 14) := by
      funext p
      by_cases eq : p.row = 14 <;> simp [eq]
    simp only [GamePublication.payload10, recordPayload23] at h ⊢
    rw [pred]
    exact h
  interval_cases i <;> simp [semanticPayload10, Semantic.payloads, root, mask]

#print axioms semantic_prefix_payloadsX
end PTOP.ComposeReplayX
end
