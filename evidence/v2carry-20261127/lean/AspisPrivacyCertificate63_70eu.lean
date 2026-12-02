import AspisPrivacyCertificate63_70es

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


/-- Original advance values identify the unique next rail row. The root
exclusion is a local byte-shape fact, supplied by each concrete rail. -/
theorem advance_rail_successor_key70 (H : Hash) (domain : Set Bytes)
    (root other : Bytes) (A B : Nat → State → Bytes) (capA capB : Nat)
    (domainA_added : RailDomain35 H domain root A capA)
    (domainB_added : RailDomain35 H domain other B capB)
    (injective_added : Set.InjOn H domain)
    (operand_added : ∀ i, i < min capA capB → ∀ s t, A i s = B i t → s = t)
    (row_added : ∀ i, i < capA → ∀ j, j < capB → ∀ s t, A i s = B j t → i = j)
    (i j : Nat) (boundA_added : i < capA) (boundB_added : j ≤ capB)
    (root_added : advanceInput (H (A i (railBefore35 H root A i))) ≠ other)
    (value_added : H (advanceInput (H (A i (railBefore35 H root A i)))) =
      railBefore35 H other B j) : root = other ∧ j = i+1 := by
  cases j with
  | zero =>
    exact False.elim (root_added (injective_added (domainA_added.2 i boundA_added).2 domainB_added.1 value_added))
  | succ n =>
    have address_added := injective_added (domainA_added.2 i boundA_added).2
      (domainB_added.2 n (by omega)).2 value_added
    have keys_added := rail_phase_key_cuts35 H domain root other A B capA capB
      domainA_added domainB_added injective_added operand_added row_added i n boundA_added (by omega) true true address_added
    exact ⟨keys_added.1,by omega⟩

/-- Semantic advance reverse use retains the actual attempt and successor
row, including an endpoint. Source safety and the original rail domains suffice. -/
theorem semantic_advance_successor70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i j : Nat) (boundA_added : i < p.cap) (boundB_added : j ≤ q.cap)
    (value_added : sourceHash35 s store cut u sigma
      (advanceInput (sourceHash35 s store cut u sigma (semanticAbsorb36s p i))) =
      railBefore35 (sourceHash35 s store cut u sigma) (semanticRoot36s q) (semanticRail35 q.messages) j) :
    p.attempt = q.attempt ∧ j = i+1 := by
  let H := sourceHash35 s store cut u sigma
  have keys_added := advance_rail_successor_key70 H (sourceWhole35 s store cut u sigma)
    (semanticRoot36s p) (semanticRoot36s q) (semanticRail35 p.messages) (semanticRail35 q.messages)
    p.cap q.cap p.reads q.reads (source_injective35 s store cut u sigma guard_added safe_added)
    (fun row _ st sv same => semantic_rail_operands35 _ _ row st sv same)
    (fun row rb col cb st sv same => semantic_rail_rows35 _ _ row col
      (by have := p.capBound; omega) (by have := q.capBound; omega) st sv same)
    i j boundA_added boundB_added
    (different_kinds35 _ (public_guard35 s.publicInput guard_added).1 .advance .semanticStart _ _
      (advance_shape35 _ _) (semantic_start_shape35 s.publicInput _) (by decide)) value_added
  have roots_added := semantic_start_operand35 s.publicInput _ _ keys_added.1
  have trees_added := source_c1_labels35 s store cut u sigma guard_added precheck_added safe_added
    p.attempt q.attempt p.target q.target p.reached q.reached p.ready q.ready p.source q.source p.accepted q.accepted
    18 18 0 0 (by omega) (by omega) (by simp [PModel.width]) (by simp [PModel.width]) roots_added
  exact ⟨trees_added.1,keys_added.2⟩

/-- Opening advance reverse use retains its original attempt and next row. -/
theorem opening_advance_successor70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p q : OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i j : Nat) (boundA_added : i < p.cap) (boundB_added : j ≤ q.cap)
    (value_added : sourceHash35 s store cut u sigma
      (advanceInput (sourceHash35 s store cut u sigma (openingAbsorb36s p i))) =
      railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant q.source.semanticState).address
        (openingRail35 q.messages) j) : p.source.attempt = q.source.attempt ∧ j = i+1 := by
  let H := sourceHash35 s store cut u sigma
  have keys_added := advance_rail_successor_key70 H (sourceWhole35 s store cut u sigma)
    (OpeningFrame5.start s.variant p.source.semanticState).address
    (OpeningFrame5.start s.variant q.source.semanticState).address
    (openingRail35 p.messages) (openingRail35 q.messages) p.cap q.cap p.reads q.reads
    (source_injective35 s store cut u sigma guard_added safe_added)
    (fun row _ st sv same => opening_rail_operands35 _ _ row st sv same)
    (fun row rb col cb st sv same => opening_rail_rows35 _ _ row col
      (by have := p.capBound; omega) (by have := q.capBound; omega) st sv same)
    i j boundA_added boundB_added
    (different_kinds35 _ (public_guard35 s.publicInput guard_added).1 .advance .openingStart _ _
      (advance_shape35 _ _) (opening_start_shape35 _ _ _) (by decide)) value_added
  have attempts_added := source_opening_start_key35 s store cut u sigma guard_added precheck_added safe_added
    p.source.attempt q.source.attempt p.source.target q.source.target p.source.reached q.source.reached
    p.source.material q.source.material p.source.context q.source.context p.source.seed q.source.seed
    p.source.semanticState q.source.semanticState p.source.opened q.source.opened (congrArg H keys_added.1)
  exact ⟨attempts_added,keys_added.2⟩

#print axioms advance_rail_successor_key70
#print axioms semantic_advance_successor70
#print axioms opening_advance_successor70
end PTOP.AspisPrivacyCertificate62
