import AspisPrivacyCertificate63_70u

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate56aP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35

/-- The semantic-start exception to tree-only reverse use is exactly its
own C1 root. ADDED facts are original public validity/precheck, source safety
and literal operand membership. No publishing-output closure is assumed. -/
theorem forest_semantic_start_window_key70 {C D : Type} (s : CallInputs21 C D) (store : Store)
    (cut : CallResult21) (u : Fin 28427056 → State) (sigma : ↥(sourceShared35 s store) → State)
    (guard_added : sourcePublicCheck s.publicInput = true)
    (precheck_added : publicPrecheck21 s = true)
    (safe_added : ¬sourceBad35 s store cut u sigma)
    (p : ForestPoint36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (q : SemanticRail36s (sourceHash35 s store cut u sigma) s store (sourceWhole35 s store cut u sigma))
    (window_added : sourceHash35 s store cut u sigma (forestPointAddress36s p) ∈
      windows56 s.publicInput.pubBytes.length (semanticRoot36s q)) :
    p.source.source.attempt = q.attempt ∧ p.source.tree = .c1 ∧ p.level = 18 ∧ p.index = 0 := by
  let H := sourceHash35 s store cut u sigma
  let rootForest := sourceC1Forest36s s store cut u sigma guard_added precheck_added
    q.attempt q.target q.reached q.ready q.source q.accepted
  have rootWindow : windows56 s.publicInput.pubBytes.length (semanticRoot36s q) =
      [H (forestAddress35 H rootForest.forest 18 0)] := by
    change windows56 s.publicInput.pubBytes.length
      (semanticStartAddress s.publicInput (H (forestAddress35 H rootForest.forest 18 0))) = _
    rw [windows_of_kind56 _ _ _ (public_guard35 s.publicInput guard_added).1
      (semantic_start_shape35 s.publicInput _)]
    simp only [winOff56,Option.toList_some,List.map_cons,List.map_nil,semantic_root_read56]
  rw [rootWindow,List.mem_singleton] at window_added
  have keys_added := forest_labels35 H (sourceWhole35 s store cut u sigma) 18
    p.source.forest rootForest.forest p.source.reads rootForest.reads
    (source_injective35 s store cut u sigma guard_added safe_added)
    (width_word_bound35 18 (by omega)) p.level 18 p.index 0 p.levelBound le_rfl
    p.indexBound (by simp [PModel.width]) window_added
  have attempt_added := source_entry_key36s H s store p.source.source rootForest.source
    (p.source.nonce.symm.trans (keys_added.1.trans rootForest.nonce))
  have tree_added := tree_tag_injective36s
    (p.source.tag.symm.trans (keys_added.2.1.trans rootForest.tag))
  exact ⟨attempt_added,tree_added,keys_added.2.2.1,keys_added.2.2.2⟩

#print axioms forest_semantic_start_window_key70
end PTOP.AspisPrivacyCertificate62
