import AspisPrivacyCertificate63_70fa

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


/-- A start answer used as a rail state can occur only at row zero when
its original address differs from every reached advance address. -/
theorem start_rail_zero_key70 (H : Hash) (domain : Set Bytes) (address root : Bytes)
    (A : Nat → State → Bytes) (cap : Nat) (injective_added : Set.InjOn H domain)
    (domain_added : address ∈ domain) (rail_added : RailDomain35 H domain root A cap)
    (different_added : ∀ i, i < cap → address ≠ advanceInput (H (A i (railBefore35 H root A i))))
    (j : Nat) (bound_added : j ≤ cap)
    (value_added : H address = railBefore35 H root A j) : address = root ∧ j = 0 := by
  cases j with
  | zero => exact ⟨injective_added domain_added rail_added.1 value_added,rfl⟩
  | succ n =>
    exact False.elim (different_added n (by omega)
      (injective_added domain_added (rail_added.2 n (by omega)).2 value_added))

/-- An original semantic start is only the original attempt's row-zero
semantic predecessor. All positive rows are excluded by their advance kind. -/
theorem semantic_start_before70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (j : Nat) (bound_added : j ≤ q.cap)
    (value_added : sourceHash35 s store cut u sigma (semanticRoot36s p) =
      railBefore35 (sourceHash35 s store cut u sigma) (semanticRoot36s q) (semanticRail35 q.messages) j) :
    p.attempt = q.attempt ∧ j = 0 := by
  let H := sourceHash35 s store cut u sigma
  have keys_added := start_rail_zero_key70 H (sourceWhole35 s store cut u sigma)
    (semanticRoot36s p) (semanticRoot36s q) (semanticRail35 q.messages) q.cap
    (source_injective35 s store cut u sigma guard_added safe_added) p.reads.1 q.reads
    (fun _ _ => different_kinds35 _ (public_guard35 s.publicInput guard_added).1 .semanticStart .advance _ _
      (semantic_start_shape35 s.publicInput _) (advance_shape35 _ _) (by decide)) j bound_added value_added
  have roots_added := semantic_start_operand35 s.publicInput _ _ keys_added.1
  have trees_added := source_c1_labels35 s store cut u sigma guard_added precheck_added safe_added
    p.attempt q.attempt p.target q.target p.reached q.reached p.ready q.ready p.source q.source p.accepted q.accepted
    18 18 0 0 (by omega) (by omega) (by simp [PModel.width]) (by simp [PModel.width]) roots_added
  exact ⟨trees_added.1,keys_added.2⟩

/-- Opening starts have exactly the matching original row-zero predecessor. -/
theorem opening_start_before70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p q : OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (j : Nat) (bound_added : j ≤ q.cap)
    (value_added : sourceHash35 s store cut u sigma (OpeningFrame5.start s.variant p.source.semanticState).address =
      railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant q.source.semanticState).address
        (openingRail35 q.messages) j) : p.source.attempt = q.source.attempt ∧ j = 0 := by
  let H := sourceHash35 s store cut u sigma
  have keys_added := start_rail_zero_key70 H (sourceWhole35 s store cut u sigma)
    (OpeningFrame5.start s.variant p.source.semanticState).address (OpeningFrame5.start s.variant q.source.semanticState).address
    (openingRail35 q.messages) q.cap (source_injective35 s store cut u sigma guard_added safe_added) p.reads.1 q.reads
    (fun _ _ => different_kinds35 _ (public_guard35 s.publicInput guard_added).1 .openingStart .advance _ _
      (opening_start_shape35 _ _ _) (advance_shape35 _ _) (by decide)) j bound_added value_added
  have attempts_added := source_opening_start_key35 s store cut u sigma guard_added precheck_added safe_added
    p.source.attempt q.source.attempt p.source.target q.source.target p.source.reached q.source.reached
    p.source.material q.source.material p.source.context q.source.context p.source.seed q.source.seed
    p.source.semanticState q.source.semanticState p.source.opened q.source.opened (congrArg H keys_added.1)
  exact ⟨attempts_added,keys_added.2⟩

#print axioms start_rail_zero_key70
#print axioms semantic_start_before70
#print axioms opening_start_before70
end PTOP.AspisPrivacyCertificate62
