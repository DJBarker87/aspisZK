import AspisPrivacyCertificate59lP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59m.lean (sha256 89846bde896c60f8): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59mP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP PTOP.AspisPrivacyCertificate59dP PTOP.AspisPrivacyCertificate59gP
open PTOP.AspisPrivacyCertificate59hP PTOP.AspisPrivacyCertificate59jP PTOP.AspisPrivacyCertificate59kP PTOP.AspisPrivacyCertificate59lP
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P PTOP.ComposeChallenge40P
open ComposeWidths35P ComposeFactor33P ComposeTerminal31P CausalWitness20P T1AssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

/-- The first two reconstructed rows, all phases, read back from the labelled run. -/
theorem early_rows_readback59 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (r : Ready)
    (accepted : (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Accepted r)
    (pub : Publication) (row : Fin 2) (phase : Fin 3) :
    let g : GamePublication := ⟨pub, (List.range 115).map (eventAnswer59 G.g.evs k)⟩
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k, .prefixTranscript, A40+3*row.val+phase.val) ∧
      ((semanticRow10 g row.val).reads s.publicInput)[phase.val]? = some (ev.ra.2,ev.val) := by
  dsimp only
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  let g : GamePublication := ⟨pub, (List.range 115).map (eventAnswer59 G.g.evs k)⟩
  have g0 : g.answer10 0 = row0State59 H s k st r :=
    (observation_answer59 G.g.evs k 0 pub (by omega)).trans (start_answer59 G k st reached r accepted)
  have gv (row : Fin 2) (phase : Fin 3) : g.answer10 (1+3*row.val+phase.val) = H (earlyAddr59 H s k st r row.val phase) := by
    exact (observation_answer59 G.g.evs k _ pub (by omega)).trans (early_answer59 G k st reached r accepted row phase)
  have g1 := gv 0 0
  have g2 := gv 0 1
  have g3 := gv 0 2
  have g4 := gv 1 0
  have g5 := gv 1 1
  have g6 := gv 1 2
  change g.answer10 1 = H (earlyAddr59 H s k st r 0 0) at g1
  change g.answer10 2 = H (earlyAddr59 H s k st r 0 1) at g2
  change g.answer10 3 = H (earlyAddr59 H s k st r 0 2) at g3
  change g.answer10 4 = H (earlyAddr59 H s k st r 1 0) at g4
  change g.answer10 5 = H (earlyAddr59 H s k st r 1 1) at g5
  change g.answer10 6 = H (earlyAddr59 H s k st r 1 2) at g6
  dsimp only [g, H] at g0 g1 g2 g3 g4 g5 g6
  obtain ⟨ev, hev, hlab, ha, hv⟩ := labelled_early59 G k st reached r accepted row phase
  refine ⟨ev, hev, hlab, ?_⟩
  rw [ha, hv]
  have state := row0_start_state59 H s k st r
  dsimp only [H] at state
  fin_cases row <;> fin_cases phase <;>
    simp only [semanticRow10, semanticPayload10, Row4.reads, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff,
      if_false, if_true] <;>
    simp only [g0, g1, g2, g3, g4, g5, g6] <;>
    simp only [earlyAddr59, semanticRowAddress36s, semanticRail35, railBefore35,
      phaseInput35, decide_true, decide_false, Bool.false_eq_true, if_false, if_true, state] <;> rfl

#print axioms early_rows_readback59
end PTOP.AspisPrivacyCertificate59mP
