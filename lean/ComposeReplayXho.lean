import ComposeReplayXhn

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


/-- The C2 root used by the source rail is the published root. -/
theorem semantic_c2_publishedX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : Publication) (q : Stage27 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    pub.roots.2.1 = (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready q.sem.helper
        (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18)).2.1 := by
  have p := congrArg (fun p : Publication => p.roots.2.1) q.publication
  change pub.roots.2.1 = rootData8 ((body27 H (attemptInput27 H s k st)
    (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall.privateRun.events ++ q.op.tree) .C2 at p
  rw [p, (c2_events49 H s k st pub q).1, c2Code3_eval]

/-- Row 14 of the publication contains the mask payload used by the source rail. -/
theorem semantic_row14_publishedX {C D : Type} (H : Hash) (s : CallInputs21 C D) (k : Nat) (st : Store)
    (pub : Publication) (q : Stage27 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    recordPayload23 pub 14 = Semantic.wide ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper) := by
  have h := six_row14_bytes26 H (attemptInput27 H s k st)
    (attemptData7 (backbone21 s).data k st) q.ready q.sem q.accepted q.semantic
  calc
    recordPayload23 pub 14 = recordPayload23 (assemble8 (body27 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st)).2 q.op q.received.queries) 14 := congrArg (fun p => recordPayload23 p 14) q.publication
    _ = _ := assembled_row14_26 _ _ _ _ h

#print axioms semantic_c2_publishedX
#print axioms semantic_row14_publishedX
end PTOP.ComposeReplayX
end
