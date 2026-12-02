import AspisPrivacyCertificate63_70gj

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35





/-- Rail inversion for start consumers uses the accepted symbolic
positive-state exclusion; no recurrence or payload is normalized. -/
theorem start_rail_before_key70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (start_added : p.kind = .semanticStart ∨ p.kind = .openingStart)
    (root : Bytes) (A : Nat → State → Bytes) (cap : Nat)
    (domain_added : RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root A cap)
    (j : Nat) (bound_added : j ≤ cap)
    (value_added : sourceHash35 s store cut u sigma (transcriptPointAddress70 p) =
      railBefore35 (sourceHash35 s store cut u sigma) root A j) :
    transcriptPointAddress70 p = root ∧ j = 0 := by
  by_cases zero_added : j = 0
  · subst j
    exact ⟨source_injective35 s store cut u sigma guard_added safe_added p.domain_added domain_added.1 value_added,rfl⟩
  · exact False.elim (start_positive_rail_ne70 s store cut u sigma guard_added precheck_added safe_added p start_added
      root A cap domain_added j (by omega) bound_added value_added)

/-- Semantic consumers of a start answer are exactly phase zero of row
zero, at the same root address. No publicity callback is used here. -/
theorem start_semantic_consumer_zero70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (start_added : p.kind = .semanticStart ∨ p.kind = .openingStart)
    (q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (row : Nat) (bound_added : row < q.cap) (phase : Fin 3)
    (window_added : sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ∈
      windows56 s.publicInput.pubBytes.length (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase)) :
    transcriptPointAddress70 p = semanticRoot36s q ∧ row = 0 ∧ phase.val = 0 := by
  have zero_added : phase.val = 0 := by
    by_contra nonzero_added
    apply transcript_semantic_nonzero_not_window70 s store cut u sigma guard_added safe_added p _ q row bound_added phase nonzero_added window_added
    rcases start_added with kind_added | kind_added <;> rw [kind_added] <;> simp only [AbsorbKind70,not_false_eq_true]
  have keys_added := start_rail_before_key70 s store cut u sigma guard_added precheck_added safe_added p start_added
    (semanticRoot36s q) (semanticRail35 q.messages) q.cap q.reads row (by omega)
    (semantic_zero_window70 _ s store _ guard_added q row bound_added phase zero_added _ window_added)
  exact ⟨keys_added.1,keys_added.2,zero_added⟩

/-- Opening consumers of a start answer likewise preserve the actual
root address and are only row zero, phase zero. -/
theorem start_opening_consumer_zero70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (start_added : p.kind = .semanticStart ∨ p.kind = .openingStart)
    (q : OpeningRowPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (window_added : sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ∈
      windows56 s.publicInput.pubBytes.length (openingPointAddress36s q)) :
    transcriptPointAddress70 p = (OpeningFrame5.start s.variant q.rail.source.semanticState).address ∧
      q.row = 0 ∧ q.phase.val = 0 := by
  have zero_added : q.phase.val = 0 := by
    by_contra nonzero_added
    apply transcript_opening_nonzero_not_window70 s store cut u sigma guard_added safe_added p _ q nonzero_added window_added
    rcases start_added with kind_added | kind_added <;> rw [kind_added] <;> simp only [AbsorbKind70,not_false_eq_true]
  have keys_added := start_rail_before_key70 s store cut u sigma guard_added precheck_added safe_added p start_added
    _ (openingRail35 q.rail.messages) q.rail.cap q.rail.reads q.row (by have := q.bound; omega)
    (opening_zero_window70 _ s store _ guard_added q.rail q.row q.bound q.phase zero_added _ window_added)
  exact ⟨keys_added.1,keys_added.2,zero_added⟩
theorem start_opening_start_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (start_added : p.kind = .semanticStart ∨ p.kind = .openingStart)
    (q : OpenedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (OpeningFrame5.start s.variant q.semanticState).address := by
  let H := sourceHash35 s store cut u sigma
  obtain ⟨pre,complete,state_added⟩ := opening_arithmetic_state35 H s q.attempt q.target
    q.material q.context q.seed q.semanticState q.opened
  have exclude_added := (transcript_start_arith_states_ne70 s store cut u sigma guard_added precheck_added safe_added p start_added
    q.attempt q.target q.reached pre).2
  rw [arithmetic_rows_complete_end35 H s q.attempt q.target pre complete] at exclude_added
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (opening_start_shape35 _ _ _)]
  simpa only [winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,opening_start_read56,state_added] using exclude_added


theorem start_query_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (start_added : p.kind = .semanticStart ∨ p.kind = .openingStart)
    (q : QueryPoint36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (queryPointAddress36s q) := by
  let H := sourceHash35 s store cut u sigma
  have shape_added := query_point_shape36s H s store q
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added]
  cases q with
  | root q =>
    have exclude_added := start_positive_rail_ne70 s store cut u sigma guard_added precheck_added safe_added p start_added
      _ (scannerRail36s H s store q) 4 (source_scanner_rail_domain36s s store cut u sigma precheck_added q)
      4 (by omega) le_rfl
    rw [scanner_before36s] at exclude_added
    simpa only [queryPointKind36s,winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,
      queryPointAddress36s,scannerRoot36s,source_opening_state_read56] using exclude_added
  | pair q j bound phase =>
    have exclude_added := start_scanner_orbit_ne70 s store cut u sigma guard_added precheck_added safe_added p start_added q j (by omega)
    cases phase <;> simpa only [queryPointKind36s,winOff56,Option.toList_some,List.map_cons,List.map_nil,
      List.mem_singleton,queryPointAddress36s,phaseInput35,Bool.false_eq_true,if_false,if_true,
      squeeze_state_read56,advance_state_read56] using exclude_added

theorem start_rho_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (start_added : p.kind = .semanticStart ∨ p.kind = .openingStart)
    (q : RhoPoint36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (rhoPointAddress36s q) := by
  let H := sourceHash35 s store cut u sigma
  have shape_added := rho_point_shape36s H s store q
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added,
    winOff_rawPhase56 _ _ (show winOff56 s.publicInput.pubBytes.length .open32 = some 0 from rfl)]
  simp only [Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton]
  by_cases zero_added : q.phase.val = 0
  · obtain ⟨j,bound,selected⟩ := query_selected_orbit36s H s store q.source q.positions q.state q.accepted
    have exclude_added := start_scanner_orbit_ne70 s store cut u sigma guard_added precheck_added safe_added p start_added q.source j bound
    simpa only [rhoPointAddress36s,rawPhase36s,if_pos zero_added,source_opening_state_read56,selected] using exclude_added
  · have exclude_added := transcript_other_answer_ne70 s store cut u sigma guard_added safe_added p _
      (source_rho_absorb_domain36s s store cut u sigma precheck_added q.source q.positions q.state q.accepted)
      .open32 (by rcases start_added with kind_added | kind_added <;> rw [kind_added] <;> decide)
      (source_opening_shape35 s.publicInput.pubBytes.length q.state 32 [] (by omega) (by omega) rfl)
    unfold rhoPointAddress36s rawPhase36s
    rw [if_neg zero_added]
    by_cases two_added : q.phase.val = 2
    · simpa only [phaseInput35,two_added,decide_true,if_true,advance_state_read56] using exclude_added
    · simpa only [phaseInput35,two_added,decide_false,Bool.false_eq_true,if_false,squeeze_state_read56] using exclude_added

#print axioms start_rail_before_key70
#print axioms start_semantic_consumer_zero70
#print axioms start_opening_consumer_zero70
#print axioms start_opening_start_not_window70
#print axioms start_query_not_window70
#print axioms start_rho_not_window70
end PTOP.AspisPrivacyCertificate62
