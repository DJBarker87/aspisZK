import AspisPrivacyCertificate63_70fh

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


/-- The designated operand of opening phase zero is exactly its
original received rail state, without unfolding any predecessor recurrence. -/
theorem opening_zero_window70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store) (domain : Set Bytes)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (q : OpeningRail36s H s store domain) (row : Nat) (bound_added : row < q.cap)
    (phase : Fin 3) (zero_added : phase.val = 0) (w : State)
    (window_added : w ∈ windows56 s.publicInput.pubBytes.length (rawPhase36s H (openingAbsorb36s q row) phase)) :
    w = railBefore35 H ((OpeningFrame5.start s.variant q.source.semanticState).address) (openingRail35 q.messages) row := by
  have shape_added := opening_point_shape36s H s store domain (⟨q,row,bound_added,phase⟩ : OpeningRowPoint36s H s store domain)
  change Shape35 s.publicInput.pubBytes.length (rawPhaseKind36s (openingKind35 (27+row)) phase)
    (rawPhase36s H (openingAbsorb36s q row) phase) at shape_added
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added,
    winOff_rawPhase56 _ _ (winOff_openingKind56 _ (27+row)) phase] at window_added
  simpa only [rawPhase36s,if_pos zero_added,openingAbsorb36s,Option.toList_some,List.map_cons,
    List.map_nil,List.mem_singleton,opening_hstate56] using window_added

/-- Original opening start answers enter only row zero, phase zero of the
same original attempt. The other phases are excluded by source safety. -/
theorem opening_start_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p q : OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (row : Nat) (bound_added : row < q.cap) (phase : Fin 3)
    (window_added : sourceHash35 s store cut u sigma ((OpeningFrame5.start s.variant p.source.semanticState).address) ∈ windows56 s.publicInput.pubBytes.length
      (rawPhase36s (sourceHash35 s store cut u sigma) (openingAbsorb36s q row) phase)) :
    p.source.attempt = q.source.attempt ∧ row = 0 ∧ phase.val = 0 := by
  have zero_added : phase.val = 0 := by
    by_contra nonzero_added
    let producer : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) :=
      ⟨(OpeningFrame5.start s.variant p.source.semanticState).address,.openingStart,trivial,opening_start_shape35 _ _ _,p.reads.1⟩
    exact transcript_opening_nonzero_not_window70 s store cut u sigma guard_added safe_added producer
      (by simp only [producer,AbsorbKind70,not_false_eq_true]) ⟨q,row,bound_added,phase⟩ nonzero_added window_added
  have keys_added := opening_start_before70 s store cut u sigma guard_added precheck_added safe_added p q row
    (by omega) (opening_zero_window70 _ s store _ guard_added q row bound_added phase zero_added _ window_added)
  exact ⟨keys_added.1,keys_added.2,zero_added⟩

/-- Original opening advances enter only the exact successor row at phase
zero in the same attempt, including original opening rail endpoints. -/
theorem opening_advance_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p q : OpeningRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i row : Nat) (producer_bound_added : i < p.cap) (bound_added : row < q.cap) (phase : Fin 3)
    (window_added : sourceHash35 s store cut u sigma
      (advanceInput (sourceHash35 s store cut u sigma (openingAbsorb36s p i))) ∈ windows56 s.publicInput.pubBytes.length
      (rawPhase36s (sourceHash35 s store cut u sigma) (openingAbsorb36s q row) phase)) :
    p.source.attempt = q.source.attempt ∧ row = i+1 ∧ phase.val = 0 := by
  have zero_added : phase.val = 0 := by
    by_contra nonzero_added
    let producer : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma) :=
      ⟨advanceInput (sourceHash35 s store cut u sigma (openingAbsorb36s p i)),.advance,trivial,
        advance_shape35 _ _,(p.reads.2 i producer_bound_added).2⟩
    exact transcript_opening_nonzero_not_window70 s store cut u sigma guard_added safe_added producer
      (by simp only [producer,AbsorbKind70,not_false_eq_true]) ⟨q,row,bound_added,phase⟩ nonzero_added window_added
  have keys_added := opening_advance_successor70 s store cut u sigma guard_added precheck_added safe_added p q i row
    producer_bound_added (by omega) (opening_zero_window70 _ s store _ guard_added q row bound_added phase zero_added _ window_added)
  exact ⟨keys_added.1,keys_added.2,zero_added⟩

#print axioms opening_zero_window70
#print axioms opening_start_consumer70
#print axioms opening_advance_consumer70
end PTOP.AspisPrivacyCertificate62
