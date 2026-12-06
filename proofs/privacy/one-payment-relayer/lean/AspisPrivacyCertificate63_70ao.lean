import AspisPrivacyCertificate63_70an

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- Whole-domain answers of different byte kinds are distinct under the
ORIGINAL source event. The shape is retained instead of postulating an
answer inequality; no stronger collision event is introduced. -/
theorem forest_other_answer_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (b : Bytes) (domain_added : b ∈ sourceWhole35 s store cut u sigma)
    (kind : Kind35) (kind_added : kind ≠ forestPointKind36s p)
    (shape_added : Shape35 s.publicInput.pubBytes.length kind b) :
    sourceHash35 s store cut u sigma (forestPointAddress36s p) ≠ sourceHash35 s store cut u sigma b := by
  intro equal_added
  have addresses_added := source_injective35 s store cut u sigma guard_added safe_added domain_added
    (p.source.reads.2 p.level p.levelBound p.index p.indexBound) equal_added.symm
  exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 _ _ _ _ shape_added
    (forest_point_shape36s _ s store _ p) kind_added addresses_added

/-- Rail rows cannot consume a tree digest if their root and absorb kinds
are non-tree kinds. ADDED shape/domain inputs are the generic rail contract;
the predecessor address and advance-kind exclusion are supplied internally. -/
theorem forest_rail_operand_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (root : Bytes) (absorb : Nat → State → Bytes) (cap : Nat)
    (domain_added : RailDomain35 (sourceHash35 s store cut u sigma) (sourceWhole35 s store cut u sigma) root absorb cap)
    (state_added : ∀ row state, stateAt56 (absorb row state) 0 = state)
    (root_kind : Kind35) (root_kind_added : root_kind ≠ forestPointKind36s p)
    (root_shape_added : Shape35 s.publicInput.pubBytes.length root_kind root)
    (absorb_kind : Nat → Kind35)
    (absorb_kind_added : ∀ row < cap, absorb_kind row ≠ forestPointKind36s p)
    (absorb_shape_added : ∀ row < cap, ∀ state, Shape35 s.publicInput.pubBytes.length (absorb_kind row) (absorb row state))
    (row : Nat) (bound_added : row < cap) (phase : Fin 3) :
    sourceHash35 s store cut u sigma (forestPointAddress36s p) ≠
      stateAt56 (rawPhase36s (sourceHash35 s store cut u sigma)
        (absorb row (railBefore35 (sourceHash35 s store cut u sigma) root absorb row)) phase) 0 := by
  let H := sourceHash35 s store cut u sigma
  have operand_added := rail_operand70 H _ root absorb cap domain_added state_added row bound_added phase
  rw [operand_added.2]
  have reject (kind : Kind35) (different_added : kind ≠ forestPointKind36s p)
      (shape_added : Shape35 s.publicInput.pubBytes.length kind (railOperandAddress70 H root absorb row phase)) :=
    forest_other_answer_ne70 s store cut u sigma guard_added safe_added p _ operand_added.1 kind different_added shape_added
  by_cases zero_added : phase.val = 0
  · cases row with
    | zero =>
      apply reject root_kind root_kind_added
      simpa only [railOperandAddress70,if_pos zero_added] using root_shape_added
    | succ n =>
      apply reject .advance
      · unfold forestPointKind36s
        split_ifs <;> cases p.source.tree <;> decide
      · simpa only [railOperandAddress70,if_pos zero_added] using
          advance_shape35 s.publicInput.pubBytes.length (H (absorb n (railBefore35 H root absorb n)))
  · apply reject (absorb_kind row) (absorb_kind_added row bound_added)
    simpa only [railOperandAddress70,if_neg zero_added] using
      absorb_shape_added row bound_added (railBefore35 H root absorb row)

#print axioms forest_other_answer_ne70
#print axioms forest_rail_operand_ne70
end PTOP.AspisPrivacyCertificate62
