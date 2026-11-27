import AspisPrivacyCertificate63_70ap

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- COMPLETE prefix-consumer classification of any tree digest: its unique
left-child parent, or the same attempt's semantic start at its C1 root.
Semantic rail rows are excluded internally. All points are ORIGINAL source
points; no output comparison or selected-coordinate premise is assumed. -/
theorem forest_prefix_window_key70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : PrefixPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (window_added : sourceHash35 s store cut u sigma (forestPointAddress36s p) ∈
      windows56 s.publicInput.pubBytes.length (prefixPointAddress36s q)) :
    (∃ f, q = .forest f ∧ p.source.source.attempt = f.source.source.attempt ∧
      p.source.tree = f.source.tree ∧ f.level = p.level+1 ∧ p.index = 2*f.index) ∨
    (∃ r, q = .start r ∧ p.source.source.attempt = r.attempt ∧
      p.source.tree = .c1 ∧ p.level = 18 ∧ p.index = 0) := by
  cases q with
  | forest f =>
    exact Or.inl ⟨f,rfl,forest_window_key70 s store cut u sigma guard_added safe_added p f window_added⟩
  | start r =>
    exact Or.inr ⟨r,rfl,forest_semantic_start_window_key70 s store cut u sigma guard_added precheck_added
      safe_added p r window_added⟩
  | row r i bound phase =>
    exact False.elim (forest_semantic_row_not_window70 s store cut u sigma guard_added safe_added p r i bound phase window_added)

#print axioms forest_prefix_window_key70
end PTOP.AspisPrivacyCertificate62
