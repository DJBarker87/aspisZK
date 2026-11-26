import AspisPrivacyCertificate63_70ej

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


/-- Every scanner consumer of an absorb answer is a canonical phase address. -/
theorem absorb_query_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : AbsorbPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : QueryPoint36s (sourceHash35 s store cut u sigma) s store)
    (window_added : sourceHash35 s store cut u sigma (absorbPointAddress70 p) ∈
      windows56 s.publicInput.pubBytes.length (queryPointAddress36s q)) :
    PhaseAddress70 (sourceHash35 s store cut u sigma (absorbPointAddress70 p)) (queryPointAddress36s q) := by
  let H := sourceHash35 s store cut u sigma
  cases q with
  | root r =>
    have shape_added := query_point_shape36s H s store (.root r)
    rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added] at window_added
    have exclude_added := absorb_rail_end_ne70 s store cut u sigma guard_added safe_added p _ _ 3
      (source_scanner_rail_domain36s s store cut u sigma precheck_added r)
    rw [scanner_before36s] at exclude_added
    exact False.elim (exclude_added (by simpa only [queryPointKind36s,winOff56,Option.toList_some,
      List.map_cons,List.map_nil,List.mem_singleton,queryPointAddress36s,scannerRoot36s,source_opening_state_read56] using window_added))
  | pair r i bound phase =>
    have same_added := phase_window_address70 _ (public_guard35 s.publicInput guard_added).1 _ _ phase window_added
    cases phase
    · exact Or.inl same_added
    · exact Or.inr same_added

/-- Rho's selected input is a strictly positive scanner advance. Its other
consumers are canonical phases of its own absorb answer. -/
theorem absorb_rho_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : AbsorbPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : RhoPoint36s (sourceHash35 s store cut u sigma) s store)
    (window_added : sourceHash35 s store cut u sigma (absorbPointAddress70 p) ∈
      windows56 s.publicInput.pubBytes.length (rhoPointAddress36s q)) :
    PhaseAddress70 (sourceHash35 s store cut u sigma (absorbPointAddress70 p)) (rhoPointAddress36s q) := by
  let H := sourceHash35 s store cut u sigma
  by_cases zero_added : q.phase.val = 0
  · obtain ⟨i,positive_added,bound_added,selected_added⟩ := scanner_selected_positive70 H 7
      (H (scannerRoot36s H s store q.source)) [] q.positions q.state q.accepted
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have domain_added := source_scanner_orbit_domain36s s store cut u sigma precheck_added q.source
    have exclude_added := absorb_other_answer_ne70 s store cut u sigma guard_added safe_added p _
      (domain_added.2 n (by omega)) .advance (absorb_kind_ne70 p .advance (by simp only [AbsorbKind70,not_false_eq_true])) (advance_shape35 _ _)
    have shape_added := rho_point_shape36s H s store q
    rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added,
      winOff_rawPhase56 _ _ (show winOff56 s.publicInput.pubBytes.length .open32 = some 0 from rfl)] at window_added
    exact False.elim (exclude_added (by simpa only [rhoPointAddress36s,rawPhase36s,if_pos zero_added,
      source_opening_state_read56,selected_added,advanceOrbit35,Option.toList_some,List.map_cons,List.map_nil,
      List.mem_singleton] using window_added))
  · exact raw_phase_window_address70 _ (public_guard35 s.publicInput guard_added).1 _ _ q.phase zero_added _ window_added

#print axioms absorb_query_consumer70
#print axioms absorb_rho_consumer70
end PTOP.AspisPrivacyCertificate62
