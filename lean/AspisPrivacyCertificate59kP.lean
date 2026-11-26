import AspisPrivacyCertificate59jP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59k.lean (sha256 ad296093f25ce433): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59kP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP PTOP.AspisPrivacyCertificate59fP PTOP.AspisPrivacyCertificate59jP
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

theorem early_site59 (row : Fin 2) (phase : Fin 3) :
    siteAt59 (1+3*row.val+phase.val) = .semantic row.val phase.val := by
  fin_cases row <;> fin_cases phase <;> rfl

/-- All six early site answers come from their unique labelled events. -/
theorem early_answer59 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (r : Ready)
    (accepted : (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Accepted r)
    (row : Fin 2) (phase : Fin 3) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    eventAnswer59 G.g.evs k (1+3*row.val+phase.val) = H (earlyAddr59 H s k st r row.val phase) := by
  dsimp only
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  let a := earlyAddr59 H s k st r row.val phase
  let j := A40 + 3*row.val + phase.val
  obtain ⟨ev, hev, hlab, ha, hv⟩ := event_in_evs40 G k st reached .prefixTranscript (Or.inl rfl)
    j (a, H a) (prefix_early_slot59 H s k st r accepted row phase)
  have hsite : site33 ev.ra.1.2.1 ev.ra.1.2.2 = siteAt59 (1+3*row.val+phase.val) := by
    rw [hlab, early_site59]
    have h := site_prefix_pos40 row.val phase.val (by omega) phase.isLt
    simpa [posPrefix40, j, show row.val < 2 from row.isLt] using h
  have hp : (fun e => decide (e.ra.1.1 = k ∧ site33 e.ra.1.2.1 e.ra.1.2.2 = siteAt59 (1+3*row.val+phase.val))) ev = true := by
    simp only [decide_eq_true_eq]
    exact ⟨congrArg Prod.fst hlab, hsite⟩
  have existsFound : ∃ e, G.g.evs.find? (fun e => e.ra.1.1 = k ∧ site33 e.ra.1.2.1 e.ra.1.2.2 = siteAt59 (1+3*row.val+phase.val)) = some e := by
    cases hf : G.g.evs.find? (fun e => e.ra.1.1 = k ∧ site33 e.ra.1.2.1 e.ra.1.2.2 = siteAt59 (1+3*row.val+phase.val)) with
    | none => exact False.elim ((List.find?_eq_none.mp hf) ev hev hp)
    | some e => exact ⟨e, rfl⟩
  obtain ⟨e, he⟩ := existsFound
  have emem := List.mem_of_find?_eq_some he
  have ep := List.find?_some he
  simp only [decide_eq_true_eq] at ep
  have es : site33 e.ra.1.2.1 e.ra.1.2.2 = .semantic row.val phase.val := by
    rw [early_site59] at ep
    exact ep.2
  obtain ⟨eb, ei⟩ := site_prefix_row40 e.ra.1.2.1 e.ra.1.2.2 row.val phase.val (by omega) es
  have hlabel : e.ra.1 = ev.ra.1 := by
    rw [hlab]
    apply Prod.ext ep.1
    apply Prod.ext eb
    simpa [j, show row.val < 2 from row.isLt] using ei
  have ee := label_unique59 (fun z => z.ra.1) G.g.evs (labels_nodup39 G) e ev emem hev hlabel
  unfold eventAnswer59
  rw [he, ee]
  exact hv

#print axioms early_answer59
end PTOP.AspisPrivacyCertificate59kP
