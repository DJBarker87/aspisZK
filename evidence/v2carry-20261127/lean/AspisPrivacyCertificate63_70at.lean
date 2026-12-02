import AspisPrivacyCertificate63_70ar

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- A positive rail endpoint is the last advance answer. ADDED domain and
positive-cap inputs are local rail facts; no stability premise occurs. -/
theorem forest_rail_end_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (root : Bytes) (absorb : Nat → State → Bytes) (n : Nat)
    (domain_added : RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root absorb (n+1)) :
    sourceHash35 s store cut u sigma (forestPointAddress36s p) ≠
      railBefore35 (sourceHash35 s store cut u sigma) root absorb (n+1) := by
  apply forest_other_answer_ne70 s store cut u sigma guard_added safe_added p
    _ (domain_added.2 n (by omega)).2 .advance
  · unfold forestPointKind36s
    split_ifs <;> cases p.source.tree <;> decide
  · exact advance_shape35 _ _

/-- An orbit state comes from its root or a previous advance. The root's
non-tree shape is ADDED explicitly; it will be supplied for native queries. -/
theorem forest_orbit_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (root : Bytes) (cap : Nat)
    (domain_added : OrbitDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root cap)
    (kind : Kind35) (kind_added : kind ≠ forestPointKind36s p)
    (shape_added : Shape35 s.publicInput.pubBytes.length kind root)
    (i : Nat) (bound_added : i ≤ cap) :
    sourceHash35 s store cut u sigma (forestPointAddress36s p) ≠
      advanceOrbit35 (sourceHash35 s store cut u sigma) (sourceHash35 s store cut u sigma root) i := by
  cases i with
  | zero => exact forest_other_answer_ne70 s store cut u sigma guard_added safe_added p root domain_added.1 kind kind_added shape_added
  | succ n =>
    apply forest_other_answer_ne70 s store cut u sigma guard_added safe_added p _ (domain_added.2 n (by omega)) .advance
    · unfold forestPointKind36s
      split_ifs <;> cases p.source.tree <;> decide
    · exact advance_shape35 _ _

#print axioms forest_rail_end_ne70
#print axioms forest_orbit_ne70
end PTOP.AspisPrivacyCertificate62
