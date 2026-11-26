import AspisPrivacyCertificate59kP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59l.lean (sha256 548ba459536f633e): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59lP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP PTOP.AspisPrivacyCertificate59fP PTOP.AspisPrivacyCertificate59hP
open PTOP.AspisPrivacyCertificate59jP PTOP.AspisPrivacyCertificate59kP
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

/-- Each early phase is present in the global labelled log. -/
theorem labelled_early59 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (r : Ready)
    (accepted : (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Accepted r)
    (row : Fin 2) (phase : Fin 3) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    let a := earlyAddr59 H s k st r row.val phase
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k, .prefixTranscript, A40+3*row.val+phase.val) ∧ ev.ra.2 = a ∧ ev.val = H a := by
  dsimp only
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  let a := earlyAddr59 H s k st r row.val phase
  exact event_in_evs40 G k st reached .prefixTranscript (Or.inl rfl) _ (a, H a)
    (prefix_early_slot59 H s k st r accepted row phase)

/-- The selected source answers are exactly the corresponding observation answers. -/
theorem observation_answer59 {A : Type} (evs : List (Ev38 A)) (k n : Nat) (pub : Publication) (hn : n < 115) :
    (⟨pub, (List.range 115).map (eventAnswer59 evs k)⟩ : GamePublication).answer10 n = eventAnswer59 evs k n := by
  simp [GamePublication.answer10, List.getElem?_map, hn]

#print axioms labelled_early59
#print axioms observation_answer59
end PTOP.AspisPrivacyCertificate59lP
