import ComposeReplayXhg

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


theorem transcript_answer_coordinateX (p : Publication) (tc : Reader40) (n : Nat) (hn : n < 115) :
    (⟨p, transcriptAnswersX tc⟩ : GamePublication).answer10 n =
      tc (transcriptCoordinateX n).1 (transcriptCoordinateX n).2 := by
  simp [GamePublication.answer10, transcriptAnswersX, List.getElem?_map, hn]

/-- The first semantic row reconstructed from the attempt's TC coordinates is in the global log. -/
theorem first_row_readbackX {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State}
    (t : Fin 8 → Slice38 s store) (G : Glob38 s store sigma (rhoT38 s store t))
    (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (pub : Publication) (q : Stage27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (attemptInput27 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s k st)
      (attemptData7 (backbone21 s).data k st) pub) (phase : Fin 3) :
    let tc := tcReader40 (guarded33 s store) (t ⟨k % 8, Nat.mod_lt _ (by omega)⟩).1
    let g : GamePublication := ⟨pub, transcriptAnswersX tc⟩
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k, .prefixTranscript, A40+phase.val) ∧
      ((semanticRow10 g 0).reads s.publicInput)[phase.val]? = some (ev.ra.2,ev.val) := by
  intro tc g
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  obtain ⟨e0, he0, l0, a0, v0⟩ := transcript_start_memberX t G k st reached pub q
  have hash0 := hash_events38 s store sigma (fun (_ : Nat) ra => rhoT38 s store t ra) G.g G.hg e0 he0
  rw [a0, v0] at hash0
  have ans0 : g.answer10 0 = H (startAddrX H s k st q.ready) := by
    rw [transcript_answer_coordinateX pub tc 0 (by omega)]
    have cnt := height18_count36s
    simp only [transcriptCoordinateX, if_true]
    rw [← cnt]
    exact hash0.symm
  have answer (ph : Fin 3) : g.answer10 (1+ph.val) = H (earlyAddrX H s k st q.ready 0 ph) := by
    obtain ⟨ev, hev, lab, addr, val⟩ := early_rows_memberX t G k st reached pub q 0 ph
    have hash := hash_events38 s store sigma (fun (_ : Nat) ra => rhoT38 s store t ra) G.g G.hg ev hev
    rw [addr, val] at hash
    rw [transcript_answer_coordinateX pub tc (1+ph.val) (by omega)]
    fin_cases ph <;> simp only [transcriptCoordinateX, posPrefix40, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT, if_true, if_false] at * <;> exact hash.symm
  have g1 := answer 0
  have g2 := answer 1
  have g3 := answer 2
  change g.answer10 1 = H (earlyAddrX H s k st q.ready 0 0) at g1
  change g.answer10 2 = H (earlyAddrX H s k st q.ready 0 1) at g2
  change g.answer10 3 = H (earlyAddrX H s k st q.ready 0 2) at g3
  have c1 : tc .prefixTranscript A40 = g.answer10 1 := by
    symm; simpa [transcriptCoordinateX, posPrefix40] using transcript_answer_coordinateX pub tc 1 (by omega)
  have c2 : tc .prefixTranscript (A40+1) = g.answer10 2 := by
    symm; simpa [transcriptCoordinateX, posPrefix40] using transcript_answer_coordinateX pub tc 2 (by omega)
  have c3 : tc .prefixTranscript (A40+2) = g.answer10 3 := by
    symm; simpa [transcriptCoordinateX, posPrefix40] using transcript_answer_coordinateX pub tc 3 (by omega)
  obtain ⟨ev, hev, hlab, ha, hv⟩ := early_rows_memberX t G k st reached pub q 0 phase
  change ev.val = tc .prefixTranscript (A40 + 3*(0 : Fin 2).val + phase.val) at hv
  dsimp only [H] at ans0 g1 g2 g3
  refine ⟨ev, hev, ?_, ?_⟩
  · simpa using hlab
  · rw [ha, hv]
    have st0 := row0_start_stateX H s k st q.ready
    fin_cases phase <;>
      simp only [semanticRow10, semanticPayload10, Row4.reads, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, if_false, if_true] <;>
      (try simp only [Nat.reduceAdd, Nat.reduceMul, c1, c2, c3, ans0, g1, g2, g3]) <;>
      simp [earlyAddrX, semanticRowAddress36s, semanticRail35, railBefore35,
        phaseInput35, semanticPayload10, AspisRR.Repaired.frameAddress, H, st0, c1, c2, c3, g1, g2, g3]

#print axioms first_row_readbackX
end PTOP.ComposeReplayX
end
