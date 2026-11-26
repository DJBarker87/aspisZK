import AspisPrivacyCertificate59eP
/- Certificate P lexical pivot port of lean/AspisPrivacyCertificate59f.lean (sha256 8a82889930943750): module/namespace suffix P, specification pivot twins, explicit pivot parameter. Edits against the old file are listed in COMPOSE-RESULT, thirty-sixth pass. -/

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate59fP
variable (pivot : Fin 10 → Bool)
open PTOP.AspisPrivacyCertificate59bP PTOP.AspisPrivacyCertificate59dP PTOP.AspisPrivacyCertificate59eP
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

/-- A list with distinct labels has at most one member at a given label. -/
theorem label_unique59 {A B : Type} (f : A → B) (xs : List A) (nd : (xs.map f).Nodup)
    (x y : A) (hx : x ∈ xs) (hy : y ∈ xs) (eq : f x = f y) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨y, hy, eq.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨x, hx, eq⟩))
    · exact ih nd.2 hx hy

/-- The site-selected value for row zero is the answer of its labelled event. -/
theorem row0_answer59 {C D : Type} {s : CallInputs21 C D} {store : Store}
    {sigma : ↥(sourceShared35 s store) → State} {rho : Occurrence33 → State}
    (G : Glob38 s store sigma rho) (k : Nat) (st : Store)
    (reached : Reached35 (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma) s 8 0 store k st)
    (r : Ready)
    (accepted : (eval (sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma)
      (preludeProgram14m (attemptData7 (backbone21 s).data k st) s.publicInput)).2.outcome = .Accepted r) :
    let H := sourceHash35 s store (cut38 store) (replay38 s store G.g) sigma
    eventAnswer59 G.g.evs k 1 = H (frameAddress s.publicInput (.semantic (row0State59 H s k st r) 0 0 [])) := by
  dsimp only
  obtain ⟨ev, hev, hlab, ha, hv⟩ := labelled_row0_59 G k st reached r accepted
  have hsite : site33 ev.ra.1.2.1 ev.ra.1.2.2 = siteAt59 1 := by
    rw [hlab]
    have h := site_prefix_pos40 0 0 (by omega) (by omega)
    simpa [posPrefix40, siteAt59] using h
  have hp : (fun e => decide (e.ra.1.1 = k ∧ site33 e.ra.1.2.1 e.ra.1.2.2 = siteAt59 1)) ev = true := by
    simp only [decide_eq_true_eq]
    exact ⟨congrArg Prod.fst hlab, hsite⟩
  have existsFound : ∃ e, G.g.evs.find? (fun e => e.ra.1.1 = k ∧ site33 e.ra.1.2.1 e.ra.1.2.2 = siteAt59 1) = some e := by
    cases hf : G.g.evs.find? (fun e => e.ra.1.1 = k ∧ site33 e.ra.1.2.1 e.ra.1.2.2 = siteAt59 1) with
    | none =>
      have hn := List.find?_eq_none.mp hf
      have hfalse := hn ev hev
      exact False.elim (hfalse hp)
    | some e => exact ⟨e, rfl⟩
  obtain ⟨e, he⟩ := existsFound
  have emem := List.mem_of_find?_eq_some he
  have ep := List.find?_some he
  simp only [decide_eq_true_eq] at ep
  have es : site33 e.ra.1.2.1 e.ra.1.2.2 = .semantic 0 0 := by
    simpa [siteAt59] using ep.2
  obtain ⟨eb, ei⟩ := site_prefix_row40 e.ra.1.2.1 e.ra.1.2.2 0 0 (by omega) es
  have hlabel : e.ra.1 = ev.ra.1 := by
    rw [hlab]
    apply Prod.ext ep.1
    apply Prod.ext eb
    simpa using ei
  have ee := label_unique59 (fun z => z.ra.1) G.g.evs (labels_nodup39 G) e ev emem hev hlabel
  unfold eventAnswer59
  rw [he, ee]
  exact hv

#print axioms label_unique59
#print axioms row0_answer59
end PTOP.AspisPrivacyCertificate59fP
