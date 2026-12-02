import AspisPrivacyCertificate63_70ax

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- All original arithmetic received states and the arithmetic endpoint
exclude every forest digest; the first-state premise is discharged. -/
theorem forest_arith_states_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Nat) (target : Store)
    (reached_added : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a target) :
    (∀ z ∈ arithmeticRows35 (sourceHash35 s store cut u sigma) s a target q,
      sourceHash35 s store cut u sigma (forestPointAddress36s p) ≠ z.before) ∧
    sourceHash35 s store cut u sigma (forestPointAddress36s p) ≠
      rowEnd35 q.material.semantic.state (arithmeticRows35 (sourceHash35 s store cut u sigma) s a target q) :=
  forest_row_chain_ne70 s store cut u sigma guard_added safe_added p _ _ _
    (arithmetic_rows_chain35 _ s a target q)
    (source_arithmetic_rows_domain35 s store cut u sigma precheck_added a target reached_added q)
    (forest_arith_first_ne70 s store cut u sigma guard_added precheck_added safe_added p a target reached_added q)

/-- Every arithmetic absorb/squeeze/advance operand excludes every tree
digest. Original row shapes and literal row-chain membership are supplied. -/
theorem forest_arith_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : ArithPoint36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (forestPointAddress36s p) ∉
      windows56 s.publicInput.pubBytes.length (arithPointAddress36s q) := by
  let H := sourceHash35 s store cut u sigma
  have member_added := List.mem_of_getElem? q.seen
  have chain_added := arithmetic_rows_chain35 H s q.attempt q.target q.pre
  have answers_added := row_chain_answers35 s.publicInput H 15 _ _ chain_added q.z member_added
  have shape_added := arith_point_shape36s H s store q
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added]
  unfold arithPointKind36s
  rw [winOff_rawPhase56 _ _ (winOff_semanticKind56 _ _) q.phase]
  simp only [Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton]
  by_cases zero_added : q.phase.val = 0
  · have exclude_added := (forest_arith_states_ne70 s store cut u sigma guard_added precheck_added safe_added p
      q.attempt q.target q.reached q.pre).1 q.z member_added
    simpa only [arithPointAddress36s,rowSlotRead36s,if_pos zero_added,semantic_state_read56] using exclude_added
  · have bounds_added := arithmetic_rows_bounds35 H s q.attempt q.target q.pre q.z member_added
    have width_added := arithmetic_rows_width36s H s q.attempt q.target q.pre q.z member_added
    have exclude_added := forest_other_answer_ne70 s store cut u sigma guard_added safe_added p _
      (source_arithmetic_rows_domain35 s store cut u sigma precheck_added q.attempt q.target q.reached q.pre q.z member_added).1
      (semanticKind35 q.z.row) (semantic_kind_ne_forest70 p q.z.row)
      (semantic_shape35 _ _ _ _ _ bounds_added.2 width_added)
    unfold arithPointAddress36s rowSlotRead36s
    rw [if_neg zero_added]
    by_cases one_added : q.phase.val = 1
    · simpa only [if_pos one_added,answers_added.1,squeeze_state_read56] using exclude_added
    · simpa only [if_neg one_added,answers_added.1,advance_state_read56] using exclude_added

#print axioms forest_arith_states_ne70
#print axioms forest_arith_not_window70
end PTOP.AspisPrivacyCertificate62
