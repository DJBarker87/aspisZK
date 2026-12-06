import AspisPrivacyCertificate63_70aw

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35

/-- The first arithmetic state is the final semantic advance answer.
No arbitrary address witness or additional state-exclusion premise remains. -/
theorem forest_arith_first_ne70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (a : Nat) (target : Store)
    (reached_added : Reached35 (sourceHash35 s store cut u sigma) s 8 0 store a target)
    (q : ArithmeticPrefix35 (sourceHash35 s store cut u sigma) s a target) :
    sourceHash35 s store cut u sigma (forestPointAddress36s p) ≠ q.material.semantic.state := by
  obtain ⟨ready,sem,accepted,success,material⟩ := arithmetic_material_data35 (sourceHash35 s store cut u sigma) s a target q
  obtain ⟨source⟩ := prelude_source35 (sourceHash35 s store cut u sigma) _ s.publicInput ready accepted
  have states : q.material.semantic.state = sem.state := congrArg (fun m : Material4 => m.semantic.state) material
  have domain_added := source_fixed_semantic_domain35 s store cut u sigma precheck_added
    a target reached_added ready source accepted sem success
  rw [states,domain_added.2]
  exact forest_rail_end_ne70 s store cut u sigma guard_added safe_added p _ _ 14 domain_added.1

#print axioms forest_arith_first_ne70
end PTOP.AspisPrivacyCertificate62
