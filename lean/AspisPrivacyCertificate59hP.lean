import AspisPrivacyCertificate59gP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59h.lean (sha256 9b047f3292bac7fd): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59hP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP PTOP.AspisPrivacyCertificate59dP PTOP.AspisPrivacyCertificate59fP PTOP.AspisPrivacyCertificate59gP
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

theorem start_site_unique59 (b : Block33) (i : Nat) (h : site33 b i = .semanticStart) :
    b = .prefixTranscript ∧ i = PVSim.PModel.offset 18 19 := by
  have cnt := height18_count36s
  cases b <;> simp only [site33, saltSite33, treeSite33, prefixSite33, openingSite33] at h
  all_goals first
    | (exfalso; (try split_ifs at h) <;> (try simp at h) <;> omega)
    | (refine ⟨rfl, ?_⟩; split_ifs at h <;> simp at h <;> omega)

theorem start_answer59 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (r : Ready)
    (accepted : (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Accepted r) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    eventAnswer59 G.g.evs k 0 = row0State59 H s k st r := by
  dsimp only
  let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
  let a := startAddr59 H s k st r
  obtain ⟨ev, hev, hlab, ha, hv⟩ := event_in_evs40 G k st reached .prefixTranscript (Or.inl rfl)
    (PVSim.PModel.offset 18 19) (a, H a) (prefix_start_slot59 H s k st r accepted)
  have hsite : site33 ev.ra.1.2.1 ev.ra.1.2.2 = siteAt59 0 := by
    rw [hlab]
    simpa [siteAt59] using prefix_start_site36s
  have hp : (fun e => decide (e.ra.1.1 = k ∧ site33 e.ra.1.2.1 e.ra.1.2.2 = siteAt59 0)) ev = true := by
    simp only [decide_eq_true_eq]
    exact ⟨congrArg Prod.fst hlab, hsite⟩
  have existsFound : ∃ e, G.g.evs.find? (fun e => e.ra.1.1 = k ∧ site33 e.ra.1.2.1 e.ra.1.2.2 = siteAt59 0) = some e := by
    cases hf : G.g.evs.find? (fun e => e.ra.1.1 = k ∧ site33 e.ra.1.2.1 e.ra.1.2.2 = siteAt59 0) with
    | none => exact False.elim ((List.find?_eq_none.mp hf) ev hev hp)
    | some e => exact ⟨e, rfl⟩
  obtain ⟨e, he⟩ := existsFound
  have emem := List.mem_of_find?_eq_some he
  have ep := List.find?_some he
  simp only [decide_eq_true_eq] at ep
  have es : site33 e.ra.1.2.1 e.ra.1.2.2 = .semanticStart := by simpa [siteAt59] using ep.2
  obtain ⟨eb, ei⟩ := start_site_unique59 e.ra.1.2.1 e.ra.1.2.2 es
  have hlabel : e.ra.1 = ev.ra.1 := by
    rw [hlab]
    exact Prod.ext ep.1 (Prod.ext eb ei)
  have ee := label_unique59 (fun z => z.ra.1) G.g.evs (labels_nodup39 G) e ev emem hev hlabel
  unfold eventAnswer59
  rw [he, ee]
  exact hv.trans (row0_start_state59 H s k st r).symm

#print axioms start_site_unique59
#print axioms start_answer59
end PTOP.AspisPrivacyCertificate59hP
