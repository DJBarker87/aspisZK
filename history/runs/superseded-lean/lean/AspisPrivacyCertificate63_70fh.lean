import AspisPrivacyCertificate63_70fd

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


/-- The designated operand of semantic phase zero is exactly its
original received rail state, without unfolding any predecessor recurrence. -/
theorem semantic_zero_window70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (q : SemanticRail36s H s store domain) (row : Nat) (bound_added : row < q.cap)
    (phase : Fin 3) (zero_added : phase.val = 0) (w : State)
    (window_added : w ∈ windows56 s.publicInput.pubBytes.length (rawPhase36s H (semanticAbsorb36s q row) phase)) :
    w = railBefore35 H (semanticRoot36s q) (semanticRail35 q.messages) row := by
  have shape_added := prefix_point_shape36s H s store domain (.row q row bound_added phase)
  change Shape35 s.publicInput.pubBytes.length (rawPhaseKind36s (semanticKind35 row) phase)
    (rawPhase36s H (semanticAbsorb36s q row) phase) at shape_added
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added,
    winOff_rawPhase56 _ _ (winOff_semanticKind56 _ row) phase] at window_added
  simpa only [rawPhase36s,if_pos zero_added,semanticAbsorb36s,Option.toList_some,List.map_cons,
    List.map_nil,List.mem_singleton,semantic_hstate56] using window_added

/-- Original semantic start answers enter only row zero, phase zero of the
same original attempt. The other phases are excluded by source safety. -/
theorem semantic_start_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (row : Nat) (bound_added : row < q.cap) (phase : Fin 3)
    (window_added : sourceHash35 s store cut u sigma (semanticRoot36s p) ∈ windows56 s.publicInput.pubBytes.length
      (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase)) :
    p.attempt = q.attempt ∧ row = 0 ∧ phase.val = 0 := by
  have zero_added : phase.val = 0 := by
    by_contra nonzero_added
    let producer : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) :=
      ⟨semanticRoot36s p,.semanticStart,trivial,semantic_start_shape35 s.publicInput _,p.reads.1⟩
    exact transcript_semantic_nonzero_not_window70 s store cut u sigma guard_added safe_added producer
      (by simp only [producer,AbsorbKind70,not_false_eq_true]) q row bound_added phase nonzero_added window_added
  have keys_added := semantic_start_before70 s store cut u sigma guard_added precheck_added safe_added p q row
    (by omega) (semantic_zero_window70 _ s store _ guard_added q row bound_added phase zero_added _ window_added)
  exact ⟨keys_added.1,keys_added.2,zero_added⟩

/-- Original semantic advances enter only the exact successor row at phase
zero in the same attempt, including arithmetic boundary states as endpoints. -/
theorem semantic_advance_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i row : Nat) (producer_bound_added : i < p.cap) (bound_added : row < q.cap) (phase : Fin 3)
    (window_added : sourceHash35 s store cut u sigma
      (advanceInput (sourceHash35 s store cut u sigma (semanticAbsorb36s p i))) ∈ windows56 s.publicInput.pubBytes.length
      (rawPhase36s (sourceHash35 s store cut u sigma) (semanticAbsorb36s q row) phase)) :
    p.attempt = q.attempt ∧ row = i+1 ∧ phase.val = 0 := by
  have zero_added : phase.val = 0 := by
    by_contra nonzero_added
    let producer : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) :=
      ⟨advanceInput (sourceHash35 s store cut u sigma (semanticAbsorb36s p i)),.advance,trivial,
        advance_shape35 _ _,(p.reads.2 i producer_bound_added).2⟩
    exact transcript_semantic_nonzero_not_window70 s store cut u sigma guard_added safe_added producer
      (by simp only [producer,AbsorbKind70,not_false_eq_true]) q row bound_added phase nonzero_added window_added
  have keys_added := semantic_advance_successor70 s store cut u sigma guard_added precheck_added safe_added p q i row
    producer_bound_added (by omega) (semantic_zero_window70 _ s store _ guard_added q row bound_added phase zero_added _ window_added)
  exact ⟨keys_added.1,keys_added.2,zero_added⟩

#print axioms semantic_zero_window70
#print axioms semantic_start_consumer70
#print axioms semantic_advance_consumer70
end PTOP.AspisPrivacyCertificate62
