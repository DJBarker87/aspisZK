import AspisPrivacyCertificate63_70ba

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35

/-- The opening-start operand is the original complete arithmetic end
state, so it cannot consume any forest digest. -/
theorem forest_opening_start_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : OpenedAttempt36s (sourceHash35 s store cut u sigma) s store) :
    sourceHash35 s store cut u sigma (forestPointAddress36s p) ∉
      windows56 s.publicInput.pubBytes.length (OpeningFrame5.start s.variant q.semanticState).address := by
  let H := sourceHash35 s store cut u sigma
  obtain ⟨pre,complete,state_added⟩ := opening_arithmetic_state35 H s q.attempt q.target
    q.material q.context q.seed q.semanticState q.opened
  have exclude_added := (forest_arith_states_ne70 s store cut u sigma guard_added precheck_added safe_added p
    q.attempt q.target q.reached pre).2
  rw [arithmetic_rows_complete_end35 H s q.attempt q.target pre complete] at exclude_added
  rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1 (opening_start_shape35 _ _ _)]
  simpa only [winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,opening_start_read56,state_added] using exclude_added

#print axioms forest_opening_start_not_window70
end PTOP.AspisPrivacyCertificate62
