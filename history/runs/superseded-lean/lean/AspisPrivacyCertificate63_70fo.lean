import AspisPrivacyCertificate63_70fn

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
theorem transcript_start_arith_first_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (start_added : p.kind = .semanticStart ∨ p.kind = .openingStart)
    (a : Nat) (target : Store)
    (reached_added : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a target) :
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ≠ q.material.semantic.state := by
  obtain ⟨ready,sem,accepted,success,material⟩ := arithmetic_material_data35 (sourceHash35 s store cut u sigma) s a target q
  obtain ⟨source⟩ := prelude_source35 (sourceHash35 s store cut u sigma) _ s.publicInput ready accepted
  have states : q.material.semantic.state = sem.state := congrArg (fun m : Material4 => m.semantic.state) material
  have domain_added := source_fixed_semantic_domain35 s store cut u sigma precheck_added
    a target reached_added ready source accepted sem success
  rw [states,domain_added.2]
  apply transcript_other_answer_ne70 s store cut u sigma guard_added safe_added p _
    (domain_added.1.2 14 (by omega)).2 .advance _ (advance_shape35 _ _)
  rcases start_added with kind_added | kind_added <;> rw [kind_added] <;> decide

#print axioms transcript_start_arith_first_ne70
/-- All original arithmetic received states and the arithmetic endpoint
exclude every original start answer; the first-state premise is discharged. -/
theorem transcript_start_arith_states_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : TranscriptPoint70 (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (start_added : p.kind = .semanticStart ∨ p.kind = .openingStart)
    (a : Nat) (target : Store)
    (reached_added : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a target) :
    (∀ z ∈ arithmeticRows35 (sourceHash35 s store cut u sigma) s a target q,
      sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ≠ z.before) ∧
    sourceHash35 s store cut u sigma (transcriptPointAddress70 p) ≠
      rowEnd35 q.material.semantic.state (arithmeticRows35 (sourceHash35 s store cut u sigma) s a target q) :=
  transcript_row_chain_ne70 s store cut u sigma guard_added safe_added p
    (by rcases start_added with kind_added | kind_added <;> rw [kind_added] <;> decide) _ _ _
    (arithmetic_rows_chain35 _ s a target q)
    (source_arithmetic_rows_domain35 s store cut u sigma precheck_added a target reached_added q)
    (transcript_start_arith_first_ne70 s store cut u sigma guard_added precheck_added safe_added p start_added a target reached_added q)

#print axioms transcript_start_arith_states_ne70
end PTOP.AspisPrivacyCertificate62
