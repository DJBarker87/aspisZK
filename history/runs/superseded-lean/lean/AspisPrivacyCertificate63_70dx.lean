import AspisPrivacyCertificate63_70dw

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


/-- All query consumers (absorb and eight squeeze/advance pairs) exclude
all binding answers under the original source safety event. The original four
opening rows and eight-state orbit supply their domain facts internally. -/
theorem binding_query_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : BindingPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : QueryPoint36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (bindingPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (queryPointAddress36s q) := by
  let H := sourceHash35 s store cut u sigma
  have shape_added := query_point_shape36s H s store q
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added]
  cases q with
  | root r =>
    have exclude_added := binding_rail_end_ne70 s store cut u sigma guard_added safe_added p _ _ 3
      (source_scanner_rail_domain36s s store cut u sigma precheck_added r)
    rw [scanner_before36s] at exclude_added
    simpa only [queryPointKind36s,winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,
      queryPointAddress36s,scannerRoot36s,source_opening_state_read56] using exclude_added
  | pair r i bound phase =>
    have exclude_added := binding_orbit_ne70 s store cut u sigma guard_added safe_added p _ 8
      (source_scanner_orbit_domain36s s store cut u sigma precheck_added r) .open31
      (by apply binding_kind_ne70 p <;> decide)
      (scanner_root_shape36s H s store r) i (by omega)
    cases phase <;>
      simpa only [queryPointKind36s,queryPointAddress36s,winOff56,Option.toList_some,List.map_cons,List.map_nil,
        List.mem_singleton,phaseInput35,Bool.false_eq_true,if_false,if_true,squeeze_state_read56,advance_state_read56] using exclude_added

#print axioms binding_query_not_window70
/-- The rho consumer's selected state is an original query-orbit state;
its squeeze/advance operands are its own absorb answer. Every domain and
shape fact is supplied from the reached scanner and accepted receipt. -/
theorem binding_rho_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : BindingPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : RhoPoint36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (bindingPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (rhoPointAddress36s q) := by
  let H := sourceHash35 s store cut u sigma
  have shape_added := rho_point_shape36s H s store q
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added,
    winOff_rawPhase56 _ _ (show winOff56 s.publicInput.pubBytes.length .open32 = some 0 from rfl)]
  simp only [Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton]
  by_cases zero_added : q.phase.val = 0
  · obtain ⟨i,bound,selected⟩ := query_selected_orbit36s H s store q.source q.positions q.state q.accepted
    have exclude_added := binding_orbit_ne70 s store cut u sigma guard_added safe_added p _ 8
      (source_scanner_orbit_domain36s s store cut u sigma precheck_added q.source) .open31
      (by apply binding_kind_ne70 p <;> decide)
      (scanner_root_shape36s H s store q.source) i bound
    simpa only [rhoPointAddress36s,rawPhase36s,if_pos zero_added,source_opening_state_read56,selected] using exclude_added
  · have exclude_added := binding_other_answer_ne70 s store cut u sigma guard_added safe_added p _
      (source_rho_absorb_domain36s s store cut u sigma precheck_added q.source q.positions q.state q.accepted)
      .open32 (by apply binding_kind_ne70 p <;> decide)
      (source_opening_shape35 s.publicInput.pubBytes.length q.state 32 [] (by omega) (by omega) rfl)
    unfold rhoPointAddress36s rawPhase36s
    rw [if_neg zero_added]
    by_cases two_added : q.phase.val = 2
    · simpa only [phaseInput35,two_added,decide_true,if_true,advance_state_read56] using exclude_added
    · simpa only [phaseInput35,two_added,decide_false,Bool.false_eq_true,if_false,squeeze_state_read56] using exclude_added

#print axioms binding_rho_not_window70

end PTOP.AspisPrivacyCertificate62
