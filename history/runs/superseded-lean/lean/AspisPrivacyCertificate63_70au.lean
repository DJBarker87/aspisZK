import AspisPrivacyCertificate63_70at

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- All query consumers (absorb and eight squeeze/advance pairs) exclude
all tree digests under the original source safety event. The original four
opening rows and eight-state orbit supply their domain facts internally. -/
theorem forest_query_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : QueryPoint36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (forestPointAddress36s p) ∉
      windows56 s.publicInput.pubBytes.length (queryPointAddress36s q) := by
  let H := sourceHash35 s store cut u sigma
  have shape_added := query_point_shape36s H s store q
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added]
  cases q with
  | root r =>
    have exclude_added := forest_rail_end_ne70 s store cut u sigma guard_added safe_added p _ _ 3
      (source_scanner_rail_domain36s s store cut u sigma precheck_added r)
    rw [scanner_before36s] at exclude_added
    simpa only [queryPointKind36s,winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,
      queryPointAddress36s,scannerRoot36s,source_opening_state_read56] using exclude_added
  | pair r i bound phase =>
    have exclude_added := forest_orbit_ne70 s store cut u sigma guard_added safe_added p _ 8
      (source_scanner_orbit_domain36s s store cut u sigma precheck_added r) .open31
      (by unfold forestPointKind36s; split_ifs <;> cases p.source.tree <;> decide)
      (scanner_root_shape36s H s store r) i (by omega)
    cases phase <;>
      simpa only [queryPointKind36s,queryPointAddress36s,winOff56,Option.toList_some,List.map_cons,List.map_nil,
        List.mem_singleton,phaseInput35,Bool.false_eq_true,if_false,if_true,squeeze_state_read56,advance_state_read56] using exclude_added

#print axioms forest_query_not_window70
end PTOP.AspisPrivacyCertificate62
