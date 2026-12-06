import AspisPrivacyCertificate63_70ao

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- All original semantic absorb kinds are disjoint from every tree kind. -/
theorem semantic_kind_ne_forest70 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store} {domain : Set Bytes}
    (p : ForestPoint36s H s store domain) (row : Nat) : semanticKind35 row ≠ forestPointKind36s p := by
  unfold semanticKind35 forestPointKind36s
  split_ifs <;> cases p.source.tree <;> decide

/-- No phase of any native semantic rail row can use a tree digest as its
designated operand, off the ORIGINAL charged source event. Original rail
shapes, domain and running-state readers are supplied internally. ADDED facts
are public validity, source safety and the literal source points/row bound. -/
theorem forest_semantic_row_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (row : Nat) (bound_added : row < q.cap) (phase : Fin 3) :
    sourceHash35 s store cut u sigma (forestPointAddress36s p) ∉ windows56 s.publicInput.pubBytes.length
      (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase) := by
  have shape_added := prefix_point_shape36s (sourceHash35 s store cut u sigma) s store _ (.row q row bound_added phase)
  change Shape35 s.publicInput.pubBytes.length (rawPhaseKind36s (semanticKind35 row) phase)
    (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase) at shape_added
  have not_operand_added := forest_rail_operand_ne70 s store cut u sigma guard_added safe_added p
    (semanticRoot36s q) (semanticRail35 q.messages) q.cap q.reads (semantic_hstate56 q.messages)
    .semanticStart (by unfold forestPointKind36s; split_ifs <;> cases p.source.tree <;> decide)
    (semantic_start_shape35 s.publicInput _) semanticKind35
    (fun i _ => semantic_kind_ne_forest70 p i)
    (fun i ib state => semantic_shape35 s.publicInput.pubBytes.length state i (q.messages i).1 (q.messages i).2
      (by have := q.capBound; omega) (q.payloadWidth i ib)) row bound_added phase
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added,
    winOff_rawPhase56 _ _ (winOff_semanticKind56 _ row) phase]
  simpa only [semanticAbsorb36s,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton] using not_operand_added

#print axioms semantic_kind_ne_forest70
#print axioms forest_semantic_row_not_window70
end PTOP.AspisPrivacyCertificate62
