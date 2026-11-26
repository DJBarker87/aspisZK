import AspisPrivacyCertificate63_70ei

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


/-- The first arithmetic state is the final semantic advance answer.
No arbitrary address witness or additional state-exclusion premise remains. -/
theorem absorb_arith_first_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : AbsorbPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Nat) (target : Store)
    (reached_added : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a target) :
    sourceHash35 s store cut u sigma (absorbPointAddress70 p) ≠ q.material.semantic.state := by
  obtain ⟨ready,sem,accepted,success,material⟩ := arithmetic_material_data35 (sourceHash35 s store cut u sigma) s a target q
  obtain ⟨source⟩ := prelude_source35 (sourceHash35 s store cut u sigma) _ s.publicInput ready accepted
  have states : q.material.semantic.state = sem.state := congrArg (fun m : Material4 => m.semantic.state) material
  have domain_added := source_fixed_semantic_domain35 s store cut u sigma precheck_added
    a target reached_added ready source accepted sem success
  rw [states,domain_added.2]
  exact absorb_rail_end_ne70 s store cut u sigma guard_added safe_added p _ _ 14 domain_added.1

#print axioms absorb_arith_first_ne70
/-- All original arithmetic received states and the arithmetic endpoint
exclude every binding answer; the first-state premise is discharged. -/
theorem absorb_arith_states_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : AbsorbPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Nat) (target : Store)
    (reached_added : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a target) :
    (∀ z ∈ arithmeticRows35 (sourceHash35 s store cut u sigma) s a target q,
      sourceHash35 s store cut u sigma (absorbPointAddress70 p) ≠ z.before) ∧
    sourceHash35 s store cut u sigma (absorbPointAddress70 p) ≠
      rowEnd35 q.material.semantic.state (arithmeticRows35 (sourceHash35 s store cut u sigma) s a target q) :=
  absorb_row_chain_ne70 s store cut u sigma guard_added safe_added p _ _ _
    (arithmetic_rows_chain35 _ s a target q)
    (source_arithmetic_rows_domain35 s store cut u sigma precheck_added a target reached_added q)
    (absorb_arith_first_ne70 s store cut u sigma guard_added precheck_added safe_added p a target reached_added q)

/-- Every arithmetic consumer of an absorb answer is its canonical phase address. -/
theorem absorb_arith_consumer70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : AbsorbPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : ArithPoint36s (sourceHash35 s store cut u sigma) s store)
    (window_added : sourceHash35 s store cut u sigma (absorbPointAddress70 p) ∈
      windows56 s.publicInput.pubBytes.length (arithPointAddress36s q)) :
    PhaseAddress70 (sourceHash35 s store cut u sigma (absorbPointAddress70 p)) (arithPointAddress36s q) := by
  let H := sourceHash35 s store cut u sigma
  have shape_added := arith_point_shape36s H s store q
  by_cases zero_added : q.phase.val = 0
  · have exclude_added := (absorb_arith_states_ne70 s store cut u sigma guard_added precheck_added safe_added p
      q.attempt q.target q.reached q.pre).1 q.z (List.mem_of_getElem? q.seen)
    rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 shape_added] at window_added
    unfold arithPointKind36s at window_added
    rw [winOff_rawPhase56 _ _ (winOff_semanticKind56 _ _) q.phase] at window_added
    exact False.elim (exclude_added (by simpa only [arithPointAddress36s,rowSlotRead36s,if_pos zero_added,
      Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,semantic_state_read56] using window_added))
  · have member_added := List.mem_of_getElem? q.seen
    have answers_added := row_chain_answers35 s.publicInput H 15 _ _
      (arithmetic_rows_chain35 H s q.attempt q.target q.pre) q.z member_added
    have same_added : arithPointAddress36s q = phaseInput35 q.z.absorbed (decide (q.phase.val ≠ 1)) := by
      unfold arithPointAddress36s rowSlotRead36s
      rw [if_neg zero_added]
      by_cases one_added : q.phase.val = 1
      · simp only [one_added,if_true,ne_eq,not_true_eq_false,decide_false,phaseInput35,Bool.false_eq_true,if_false,answers_added.1]
      · simp only [one_added,if_false,ne_eq,not_false_eq_true,decide_true,phaseInput35,if_true,answers_added.1]
    rw [same_added] at window_added ⊢
    have key_added := phase_window_address70 _ (public_guard35 s.publicInput guard_added).1 _ _ _ window_added
    by_cases one_added : q.phase.val = 1
    · exact Or.inl (by simpa only [one_added,ne_eq,not_true_eq_false,decide_false,phaseInput35,Bool.false_eq_true,if_false] using key_added)
    · exact Or.inr (by simpa only [one_added,ne_eq,not_false_eq_true,decide_true,phaseInput35,if_true] using key_added)

/-- The opening-start operand is the original complete arithmetic end
state, so it cannot consume any binding answer. -/
theorem absorb_opening_start_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : AbsorbPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : OpenedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (absorbPointAddress70 p) ∉
      windows56 s.publicInput.pubBytes.length (OpeningFrame5.start s.variant q.semanticState).address := by
  let H := sourceHash35 s store cut u sigma
  obtain ⟨pre,complete,state_added⟩ := opening_arithmetic_state35 H s q.attempt q.target
    q.material q.context q.seed q.semanticState q.opened
  have exclude_added := (absorb_arith_states_ne70 s store cut u sigma guard_added precheck_added safe_added p
    q.attempt q.target q.reached pre).2
  rw [arithmetic_rows_complete_end35 H s q.attempt q.target pre complete] at exclude_added
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (opening_start_shape35 _ _ _)]
  simpa only [winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,opening_start_read56,state_added] using exclude_added

#print axioms absorb_opening_start_not_window70

#print axioms absorb_arith_consumer70
end PTOP.AspisPrivacyCertificate62
