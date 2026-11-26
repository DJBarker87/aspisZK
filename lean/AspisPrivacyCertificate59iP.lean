import AspisPrivacyCertificate59hP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59i.lean (sha256 2aa3aabb5ff4598e): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59iP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP PTOP.AspisPrivacyCertificate59cP PTOP.AspisPrivacyCertificate59dP
open PTOP.AspisPrivacyCertificate59eP PTOP.AspisPrivacyCertificate59fP PTOP.AspisPrivacyCertificate59hP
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

/-- The reconstructed first semantic read is an actual labelled run event. -/
theorem first_row_readback59 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (r : Ready)
    (accepted : (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Accepted r)
    (pub : Publication) :
    let g : GamePublication := ⟨pub, (List.range 115).map (eventAnswer59 G.g.evs k)⟩
    let pair := (frameAddress s.publicInput (.semantic (g.answer10 0) 0 0 []), g.answer10 1)
    pair ∈ transcriptReads10 s.publicInput g ∧
      ∃ ev ∈ G.g.evs, ev.ra.1 = (k, .prefixTranscript, A40) ∧ (ev.ra.2, ev.val) = pair := by
  dsimp only
  let g : GamePublication := ⟨pub, (List.range 115).map (eventAnswer59 G.g.evs k)⟩
  have g0 : g.answer10 0 = eventAnswer59 G.g.evs k 0 := by
    simp [g, GamePublication.answer10]
  have g1 : g.answer10 1 = eventAnswer59 G.g.evs k 1 := by
    simp [g, GamePublication.answer10]
  have v0 := start_answer59 G k st reached r accepted
  have v1 := row0_answer59 G k st reached r accepted
  refine ⟨transcript_row0_59 s.publicInput g, ?_⟩
  obtain ⟨ev, hev, hlab, ha, hv⟩ := labelled_row0_59 G k st reached r accepted
  refine ⟨ev, hev, hlab, ?_⟩
  rw [g0, g1, v0, v1]
  exact Prod.ext ha hv

#print axioms first_row_readback59
end PTOP.AspisPrivacyCertificate59iP
