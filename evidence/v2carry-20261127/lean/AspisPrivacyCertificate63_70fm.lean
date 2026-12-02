import AspisPrivacyCertificate63_70fl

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


/-- No phase of an original opening row consumes an original semantic
advance answer. The phase-zero and phase-consumer cases are supplied internally. -/
theorem semantic_advance_opening_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))

    (i j : Nat) (producer_bound_added : i < p.cap) (bound_added : j < q.cap) (phase : Fin 3) :
    sourceHash35 s store cut u sigma (advanceInput (sourceHash35 s store cut u sigma (semanticAbsorb36s p i))) ∉
      windows56 s.publicInput.pubBytes.length
        (rawPhase36s (sourceHash35 s store cut u sigma) (openingAbsorb36s q j) phase) := by
  intro window_added
  by_cases zero_added : phase.val = 0
  · exact semantic_advance_opening_before_ne70 s store cut u sigma guard_added safe_added p q i j producer_bound_added
      (by omega) (opening_zero_window70 _ s store _ guard_added q j bound_added phase zero_added _ window_added)
  · let producer : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) :=
      ⟨advanceInput (sourceHash35 s store cut u sigma (semanticAbsorb36s p i)),.advance,trivial,
        advance_shape35 _ _,(p.reads.2 i producer_bound_added).2⟩
    exact transcript_opening_nonzero_not_window70 s store cut u sigma guard_added safe_added producer
      (by simp only [producer,AbsorbKind70,not_false_eq_true]) ⟨q,j,bound_added,phase⟩ zero_added window_added

/-- No phase of an original semantic row consumes an original opening
advance answer. The result retains the actual original domain and shapes. -/
theorem opening_advance_semantic_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))

    (i j : Nat) (producer_bound_added : i < q.cap) (bound_added : j < p.cap) (phase : Fin 3) :
    sourceHash35 s store cut u sigma (advanceInput (sourceHash35 s store cut u sigma (openingAbsorb36s q i))) ∉
      windows56 s.publicInput.pubBytes.length
        (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s p j) phase) := by
  intro window_added
  by_cases zero_added : phase.val = 0
  · exact opening_advance_semantic_before_ne70 s store cut u sigma guard_added safe_added p q i j producer_bound_added
      (by omega) (semantic_zero_window70 _ s store _ guard_added p j bound_added phase zero_added _ window_added)
  · let producer : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) :=
      ⟨advanceInput (sourceHash35 s store cut u sigma (openingAbsorb36s q i)),.advance,trivial,
        advance_shape35 _ _,(q.reads.2 i producer_bound_added).2⟩
    exact transcript_semantic_nonzero_not_window70 s store cut u sigma guard_added safe_added producer
      (by simp only [producer,AbsorbKind70,not_false_eq_true]) p j bound_added phase zero_added window_added

#print axioms semantic_advance_opening_not_window70
#print axioms opening_advance_semantic_not_window70
end PTOP.AspisPrivacyCertificate62
