import AspisPrivacyCertificate63_70bc

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- The literal semantic-start address is reconstructed from its unique
designated window value. No same-attempt or trace-comparison premise occurs. -/
theorem semantic_start_window_address70 (x : AspisRR.Public) (guard_added : sourcePublicCheck x = true)
    (root w : State) (window_added : w ∈ windows56 x.pubBytes.length (semanticStartAddress x root)) :
    semanticStartAddress x root = semanticStartAddress x w := by
  rw [windows_of_kind56 _ _ _ (public_guard35 x guard_added).1 (semantic_start_shape35 x root)] at window_added
  have value_added : w = root := by
    simpa only [winOff56,Option.toList_some,List.map_cons,List.map_nil,List.mem_singleton,semantic_root_read56] using window_added
  rw [value_added]

/-- A root digest's only possible coin-free consumer is the semantic start
whose address is determined by that digest itself. In particular every C1
root consumer is exactly the start reconstructed from the publication root. -/
theorem forest_root_consumer_address70 {C D : Type} (s : CallInputs21 C D) (store : Store) (cut : CallResult21)
    (u : Fin 28423216 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true) (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (root_added : p.level = 18) (a : Bytes) (class_added : ReadClass57 s store cut u sigma a)
    (window_added : sourceHash35 s store cut u sigma (forestPointAddress36s p) ∈ windows56 s.publicInput.pubBytes.length a)
    (coinfree_added : ¬∃ cn, CoinReadOrigin65 (sourceHash35 s store cut u sigma) s store a
      (sourceHash35 s store cut u sigma (forestPointAddress36s p)) cn) :
    a = semanticStartAddress s.publicInput (sourceHash35 s store cut u sigma (forestPointAddress36s p)) := by
  rcases forest_read_class_consumer70 s store cut u sigma guard_added precheck_added safe_added p a class_added
      window_added coinfree_added with ⟨q,_,_,_,level_added,_⟩ | ⟨q,address_added,_⟩
  · have bound_added := q.levelBound
    omega
  · rw [← address_added] at window_added ⊢
    exact semantic_start_window_address70 s.publicInput guard_added _ _ window_added

#print axioms semantic_start_window_address70
#print axioms forest_root_consumer_address70
end PTOP.AspisPrivacyCertificate62
