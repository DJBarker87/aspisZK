import AspisPrivacyCertificate63_70gw
import AspisPrivacyCertificate63_70gv

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56dP PTOP.AspisPrivacyCertificate56eP
open AspisRR.Fixed AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 semanticProgram35 backbone21 paddingAt14m



open PTOP.ComposeReplayX
/-- The prefix/arithmetic successor join preserves the actual indexed
arithmetic row. A prefix advance can supply only row15's entry, and its
producer must be row14 of the same original attempt. -/
theorem semantic_advance_arith_before70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (i : Nat) (bound_added : i < p.cap) (prefix_added : i < 15)
    (q : ArithPoint36s (sourceHash35 s store cut u sigma) s store)
    (value_added : sourceHash35 s store cut u sigma
      (advanceInput (sourceHash35 s store cut u sigma (semanticAbsorb36s p i))) = q.z.before) :
    p.attempt = q.attempt ∧ q.row = 0 ∧ i = 14 := by
  let H := sourceHash35 s store cut u sigma
  have chain := arithmetic_rows_chain35 H s q.attempt q.target q.pre
  rcases row_chain_previousX s.publicInput H 15 q.pre.material.semantic.state _ chain q.row q.z q.seen with
    ⟨zero,before⟩ | ⟨w,positive,seen,before⟩
  · have keys := semantic_advance_arith_entry70 s store cut u sigma guard_added precheck_added safe_added
      p i bound_added q.attempt q.target q.reached q.pre (value_added.trans before)
    exact ⟨keys.1,zero,keys.2⟩
  · have member := List.mem_of_getElem? seen
    have domain_added := source_arithmetic_rows_domain35 s store cut u sigma precheck_added
      q.attempt q.target q.reached q.pre w member
    have answers := row_chain_answers35 s.publicInput H 15 q.pre.material.semantic.state _ chain w member
    have address_added := source_injective35 s store cut u sigma guard_added safe_added
      (p.reads.2 i bound_added).2 domain_added.2 (value_added.trans (before.trans answers.2.2))
    have exclude_added := source_semantic_arithmetic_raw_ne_lt15_36s s store cut u sigma guard_added precheck_added
      safe_added p q.attempt q.target q.reached q.pre i (q.row-1) bound_added prefix_added w seen
      (⟨2,by omega⟩ : Fin 3) (⟨2,by omega⟩ : Fin 3)
    exact False.elim (exclude_added address_added)

#print axioms semantic_advance_arith_before70
end PTOP.AspisPrivacyCertificate62
