import AspisPrivacyCertificate63_70t

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P
open PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate56aP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] guarded33 sourceHash35

/-- Roots and right children have NO designated tree consumer. This is a
reverse-use exclusion, not an assertion that every consumer is a tree. -/
theorem forest_nonleft_not_window70 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p q : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (nonleft_added : p.level = 18 ∨ p.index % 2 = 1) :
    sourceHash35 s store cut u sigma (forestPointAddress36s p) ∉
      windows56 s.publicInput.pubBytes.length (forestPointAddress36s q) := by
  intro window_added
  obtain ⟨_,_,level_added,index_added⟩ := forest_window_key70 s store cut u sigma
    guard_added safe_added p q window_added
  have bound_added := q.levelBound
  rcases nonleft_added with root_added | odd_added <;> omega

/-- Native selected tree producers retain the exact parent constraint.
Source safety is supplied from Good, and producer-value equality internally.
ADDED address/window attachments identify the two original source points;
there is no assumed output equality, nonselection or global stability. -/
theorem native_selected_forest_window70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (selected_added : Sum.inl i ∈ commonInventory69 s0 store publish0 x u)
    (p q : ForestPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (address_added : a.1.2 = forestPointAddress36s p)
    (window_added : u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length (forestPointAddress36s q)) :
    p.source.source.attempt = q.source.source.attempt ∧ p.source.tree = q.source.tree ∧
      q.level = p.level+1 ∧ p.index = 2*q.index := by
  have raw_added := labelled_source_read36s (nativeHash68 s0 store x u)
    (withCoins50 s0 (jointCoins62 u)) store a (List.mem_of_getElem? read_added)
  have value_added := eval_value65 (nativeHash68 s0 store x u)
    (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store) (a.1.2,a.2) raw_added
  rw [address_added,native_selected_value70 s0 store publish0 x u i a read_added selected_added] at value_added
  change nativeHash68 s0 store x u (forestPointAddress36s p) = u (.inl i) at value_added
  apply forest_window_key70 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added
    (good_source_safe65 s0 store publish0 Dc67 x u good_added) p q
  change nativeHash68 s0 store x u (forestPointAddress36s p) ∈
    windows56 s0.publicInput.pubBytes.length (forestPointAddress36s q)
  rw [value_added]
  exact window_added

#print axioms forest_nonleft_not_window70
#print axioms native_selected_forest_window70
end PTOP.AspisPrivacyCertificate62
