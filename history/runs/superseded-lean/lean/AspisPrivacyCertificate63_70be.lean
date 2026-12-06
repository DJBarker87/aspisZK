import AspisPrivacyCertificate63_70bd

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- A right child, or a non-C1 root, has no coin-free consumer in the
entire original call. This is independent of publication and stability. -/
theorem forest_nonleft_no_consumer70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (domain : Set Bytes) (p : ForestPoint36s H s store domain)
    (nonleft_added : p.index % 2 = 1 ∨ (p.level = 18 ∧ p.source.tree ≠ .c1)) (b : Bytes) :
    ¬ForestConsumer70 H s store domain p b := by
  rintro (⟨q,_,_,_,level_added,index_added⟩ | ⟨q,_,_,tree_added,level_added,index_added⟩)
  · have bound_added := q.levelBound
    rcases nonleft_added with odd_added | ⟨root_added,_⟩ <;> omega
  · rcases nonleft_added with odd_added | ⟨_,tree_ne_added⟩
    · omega
    · exact tree_ne_added tree_added

/-- All right-child producers and all non-C1 root producers are unselected
in commonInventory69 at Good. The physical-index and forest attachments are
ADDED local facts; hidden consumer existence is supplied internally. -/
theorem native_nonleft_forest_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (p : ForestPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (address_added : a.1.2 = forestPointAddress36s p)
    (nonleft_added : p.index % 2 = 1 ∨ (p.level = 18 ∧ p.source.tree ≠ .c1)) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  intro selected_added
  obtain ⟨b,_,consumer_added⟩ := native_selected_forest_consumer70 s0 store publish0 x u guard_added
    c2width_added good_added i a read_added selected_added p address_added
  exact forest_nonleft_no_consumer70 _ _ _ _ p nonleft_added b consumer_added

#print axioms forest_nonleft_no_consumer70
#print axioms native_nonleft_forest_unselected70
end PTOP.AspisPrivacyCertificate62
