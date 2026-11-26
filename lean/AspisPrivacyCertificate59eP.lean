import AspisPrivacyCertificate59dP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59e.lean (sha256 c4c24f68163dda17): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59eP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP PTOP.AspisPrivacyCertificate59dP
open PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P
open ComposeWidths35P ComposeFactor33P ComposeTerminal31P CausalWitness20P T1AssemblyPivot
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Round23.Provenance
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

/-- The reached, accepted attempt's first semantic absorb is in the global labelled log. -/
theorem labelled_row0_59 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (r : Ready)
    (accepted : (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Accepted r) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    let a := frameAddress s.publicInput (.semantic (row0State59 H s k st r) 0 0 [])
    ∃ ev ∈ G.g.evs, ev.ra.1 = (k, .prefixTranscript, A40) ∧ ev.ra.2 = a ∧ ev.val = H a := by
  dsimp only
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  let a := frameAddress s.publicInput (.semantic (row0State59 H s k st r) 0 0 [])
  exact event_in_evs40 G k st reached .prefixTranscript (Or.inl rfl) A40 (a, H a)
    (prefix_row0_slot59 H s k st r accepted)

#print axioms labelled_row0_59
end PTOP.AspisPrivacyCertificate59eP
