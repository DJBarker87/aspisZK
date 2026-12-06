import AspisPrivacyCertificate63_70bv

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeReadback49cP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- A nonroot forest producer is unselected when its ORIGINAL parent read
is public. Hidden-consumer existence, original site attachment and native
entry equality are discharged here. ADDED parent_read_added,
parent_site_added and parent_public_added are local readback attachments. -/
theorem native_public_parent_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (p : ForestPoint36s (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (address_added : a.1.2 = forestPointAddress36s p) (nonroot_added : p.level < 18)
    (parent : (Occurrence33 × Bytes) × State)
    (parent_read_added : parent ∈ nativeHistory68 s0 store x u)
    (parent_site_added : callSite36s parent.1.1 = (p.source.source.attempt,
      treeSite33 (treeNumber36s p.source.tree) (PModel.offset 18 (p.level+1)+p.index/2)))
    (parent_public_added : ¬hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) parent.1.2) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  intro selected_added
  obtain ⟨e,member_added,hidden_added,site_added⟩ := native_selected_parent_site70 s0 store publish0 x u
    guard_added c2width_added good_added i a read_added selected_added p address_added nonroot_added
  have exponent_added : 18-p.level = (18-(p.level+1))+1 := by omega
  have width_added : PModel.width 18 p.level = 2*PModel.width 18 (p.level+1) := by
    simp only [PModel.width]
    rw [exponent_added,pow_succ]
    omega
  have parent_index_added : p.index/2 < PModel.width 18 (p.level+1) := by
    have bound_added := p.indexBound
    rw [width_added] at bound_added
    omega
  have same_added := native_tree_site_entry70 s0 store x u e parent member_added parent_read_added
    p.source.tree p.source.source.attempt (PModel.offset 18 (p.level+1)+p.index/2)
    (offset_lt49 _ _ (by omega) parent_index_added) site_added parent_site_added
  rw [same_added] at hidden_added
  exact parent_public_added hidden_added

#print axioms native_public_parent_unselected70
end PTOP.AspisPrivacyCertificate62
