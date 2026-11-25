import ComposeReplayXhh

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
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv


/-- The first reconstructed transcript pair is a read of the published attempt. -/
theorem transcript_start_replay_memberX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) :
    let tc := tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1
    let g : GamePublication := ⟨pub, transcriptAnswersX tc⟩
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k, .prefixTranscript, PModel.offset 18 19) ∧
      ((transcriptReads10 s.publicInput g)[0]?) = some (ev.ra.2, ev.val) := by
  intro tc g
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  obtain ⟨ev, hev, lab, addr, val⟩ := transcript_start_memberX t G k st reached pub q
  have root : pub.roots.1 = PModel.foldRow s.publicInput H
      (input (nonceId (attemptData7 (backbone21 s).data k st).coins.1) q.ready) 18 0 := by
    have p := congrArg (fun p : Publication => p.roots.1) q.publication
    change pub.roots.1 = rootData8 ((body27 H (attemptInput27 H s k st)
      (attemptData7 (backbone21 s).data k st)).2.priorResult.priorCall.privateRun.events ++ q.op.tree) .C1 at p
    exact p.trans (c1_events47 H s k st pub q).1
  have ans : g.answer10 0 = tc .prefixTranscript (PModel.offset 18 19) := by
    rw [transcript_answer_coordinateX pub tc 0 (by omega)]
    have cnt := height18_count36s
    simp only [transcriptCoordinateX, if_true]
    rw [← cnt]
    simp
  refine ⟨ev, hev, lab, ?_⟩
  simp only [transcriptReads10, List.singleton_append, List.cons_append, List.getElem?_cons_zero, ans, val, addr, startAddrX]
  change some (AspisRR.Repaired.frameAddress s.publicInput (.start pub.roots.1), _) = _
  rw [root]

#print axioms transcript_start_replay_memberX
end PTOP.ComposeReplayX
end
