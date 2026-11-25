import ComposeReplayXhr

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


/-- All phases of the first fifteen reconstructed semantic rows occur in the attempt. -/
theorem semantic_prefix_memberX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (row : Nat) (hr : row < 15) (phase : Fin 3) :
    let tc := tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1
    let g : GamePublication := ⟨pub, transcriptAnswersX tc⟩
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k, .prefixTranscript, posPrefix40 row phase.val) ∧
      ((semanticRow10 g row).reads s.publicInput)[phase.val]? = some (ev.ra.2,ev.val) := by
  intro tc g
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  let d := attemptData7 (backbone21 s).data k st
  let c2 := (eval H (c2Code3 s.publicInput
      (Semantic.c2Input (nonceId d.coins.1) q.ready q.sem.helper (fun _ => (backbone21 s).encodeC2 (restrictReady q.ready))) 18)).2.1
  let messages := Semantic.payloads c2 ((backbone21 s).maskSum (restrictReady q.ready) q.sem.helper)
  let root := startAddrX H s k st q.ready
  obtain ⟨e0, he0, _, a0, v0⟩ := transcript_start_memberX t G k st reached pub q
  have hash0 := hash_events38 s store sigma (fun (_ : Nat) ra => rhoT38 s store t ra) G.g G.hg e0 he0
  rw [a0, v0] at hash0
  have start : g.answer10 0 = H root := by
    rw [transcript_answer_coordinateX pub tc 0 (by omega)]
    have cnt := height18_count36s
    simp only [transcriptCoordinateX, if_true]
    rw [← cnt]
    simpa only [Nat.add_sub_cancel_right] using hash0.symm
  have answers := semantic_prefix_answersX t G k st reached pub q
  have payloads := semantic_prefix_payloadsX H s k st pub q (transcriptAnswersX tc)
  have readback := prefix_rail_readbackX s.publicInput H root messages g start answers payloads row hr phase
  by_cases early : row < 2
  · let r : Fin 2 := ⟨row,early⟩
    obtain ⟨ev, hev, lab, addr, val⟩ := early_rows_memberX t G k st reached pub q r phase
    have ae : earlyAddrX H s k st q.ready r.val phase = semanticRowAddress36s H root messages row phase := by
      interval_cases row <;> fin_cases phase <;> rfl
    rw [ae] at addr
    have hval := hash_events38 s store sigma (fun (_ : Nat) ra => rhoT38 s store t ra) G.g G.hg ev hev
    change H ev.ra.2 = ev.val at hval
    refine ⟨ev, hev, ?_, ?_⟩
    · simpa [posPrefix40, early] using lab
    · rw [readback, ← addr, hval]
  · let i := row-2
    have hi : i < 13 := by dsimp [i]; omega
    have er : 2+i = row := by dsimp [i]; omega
    obtain ⟨ev, hev, lab, addr, val⟩ := later_semantic_coordinatesX t G k st reached pub q i hi phase
    have hval := hash_events38 s store sigma (fun (_ : Nat) ra => rhoT38 s store t ra) G.g G.hg ev hev
    change H ev.ra.2 = ev.val at hval
    refine ⟨ev, hev, ?_, ?_⟩
    · simpa [posPrefix40, early, i] using lab
    · rw [er] at addr
      rw [readback, ← addr, hval]

#print axioms semantic_prefix_memberX
end PTOP.ComposeReplayX
end
