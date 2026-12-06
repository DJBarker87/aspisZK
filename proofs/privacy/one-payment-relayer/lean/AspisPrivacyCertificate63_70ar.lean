import AspisPrivacyCertificate63_70ap

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

theorem opening_kind_ne_forest70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : ForestPoint36s H s store domain) (row : Nat) : openingKind35 row ≠ forestPointKind36s p := by
  unfold openingKind35 forestPointKind36s
  split_ifs <;> cases p.source.tree <;> decide

/-- No original opening-rail row consumes a tree digest as its designated
operand. Root, absorb and predecessor advance shapes are discharged from the
native rail, with only original public validity and source safety retained. -/
theorem forest_opening_row_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : OpeningRowPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma)) :
    sourceHash35 s store cut u sigma (forestPointAddress36s p) ∉
      windows56 s.publicInput.pubBytes.length (openingPointAddress36s q) := by
  have shape_added := opening_point_shape36s (sourceHash35 s store cut u sigma) s store _ q
  have not_operand_added := forest_rail_operand_ne70 s store cut u sigma guard_added safe_added p
    (OpeningFrame5.start s.variant q.rail.source.semanticState).address
    (openingRail35 q.rail.messages) q.rail.cap q.rail.reads (opening_hstate56 q.rail.messages)
    .openingStart (by unfold forestPointKind36s; split_ifs <;> cases p.source.tree <;> decide)
    (opening_start_shape35 s.publicInput.pubBytes.length _ _) (fun i => openingKind35 (27+i))
    (fun i _ => opening_kind_ne_forest70 p (27+i))
    (fun i ib state => source_opening_shape35 s.publicInput.pubBytes.length state (27+i) (q.rail.messages i)
      (by omega) (by have := q.rail.capBound; omega) (q.rail.payloadWidth i ib)) q.row q.bound q.phase
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added]
  unfold openingPointKind36s
  rw [winOff_rawPhase56 _ _ (winOff_openingKind56 _ _) q.phase]
  simpa only [openingPointAddress36s,openingAbsorb36s,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton] using not_operand_added

#print axioms opening_kind_ne_forest70
#print axioms forest_opening_row_not_window70
end PTOP.AspisPrivacyCertificate62
