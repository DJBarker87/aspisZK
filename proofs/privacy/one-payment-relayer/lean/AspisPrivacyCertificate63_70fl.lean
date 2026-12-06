import AspisPrivacyCertificate63_70fk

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


/-- An original semantic advance cannot be any received opening rail
state, including its endpoint. The original cross-grammar theorem supplies
the positive-index exclusion; row zero uses only the start byte shape. -/
theorem semantic_advance_opening_before_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i j : Nat) (producer_bound_added : i < p.cap) (bound_added : j ≤ q.cap) :
    sourceHash35 s store cut u sigma (advanceInput (sourceHash35 s store cut u sigma (semanticAbsorb36s p i))) ≠
      railBefore35 (sourceHash35 s store cut u sigma) (OpeningFrame5.start s.variant q.source.semanticState).address
        (openingRail35 q.messages) j := by
  intro value_added
  have injective_added := source_injective35 s store cut u sigma guard_added safe_added
  cases j with
  | zero =>
    exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 .advance .openingStart _ _
      (advance_shape35 _ _) (opening_start_shape35 _ _ _) (by decide)
      (injective_added (p.reads.2 i producer_bound_added).2 q.reads.1 value_added)
  | succ n =>
    have address_added := injective_added (p.reads.2 i producer_bound_added).2 (q.reads.2 n (by omega)).2 value_added
    exact source_semantic_opening_raw_ne36s s store cut u sigma guard_added safe_added p q i n producer_bound_added
      (by omega) ⟨2,by omega⟩ ⟨2,by omega⟩ address_added

/-- An original opening advance cannot be any received semantic rail state.
The comparison preserves both actual source domains and all reached prefixes. -/
theorem opening_advance_semantic_before_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i j : Nat) (producer_bound_added : i < q.cap) (bound_added : j ≤ p.cap) :
    sourceHash35 s store cut u sigma (advanceInput (sourceHash35 s store cut u sigma (openingAbsorb36s q i))) ≠
      railBefore35 (sourceHash35 s store cut u sigma) (semanticRoot36s p) (semanticRail35 p.messages) j := by
  intro value_added
  have injective_added := source_injective35 s store cut u sigma guard_added safe_added
  cases j with
  | zero =>
    exact different_kinds35 _ (public_guard35 s.publicInput guard_added).1 .advance .semanticStart _ _
      (advance_shape35 _ _) (semantic_start_shape35 s.publicInput _) (by decide)
      (injective_added (q.reads.2 i producer_bound_added).2 p.reads.1 value_added)
  | succ n =>
    have address_added := injective_added (q.reads.2 i producer_bound_added).2 (p.reads.2 n (by omega)).2 value_added
    exact source_semantic_opening_raw_ne36s s store cut u sigma guard_added safe_added p q n i
      (by omega) producer_bound_added ⟨2,by omega⟩ ⟨2,by omega⟩ address_added.symm

#print axioms semantic_advance_opening_before_ne70
#print axioms opening_advance_semantic_before_ne70
end PTOP.AspisPrivacyCertificate62
