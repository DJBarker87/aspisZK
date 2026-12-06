import AspisPrivacyCertificate63_70db

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReadback49cP PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- Every selected original salt producer has a hidden original read at
its own leaf site. The original forest and native read classification supply
the site attachment; no publication or stability equality is assumed. -/
theorem native_selected_salt_leaf_site70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (selected_added : Sum.inl i ∈ commonInventory69 s0 store publish0 x u)
    (p : SaltPoint70 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (address_added : a.1.2 = saltPointAddress70 p) :
    ∃ e ∈ nativeHistory68 s0 store x u,
      hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) e.1.2 ∧
      callSite36s e.1.1 = (p.source.source.attempt,
        treeSite33 (treeNumber36s p.source.tree) p.index) := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨b,hidden_added,q,q_address,attempt_added,tree_added,level_added,index_added⟩ :=
    native_selected_salt_consumer70 s0 store publish0 x u guard_added c2width_added good_added
      i a read_added selected_added p address_added
  obtain ⟨value,logged_added⟩ := hidden_log_mem64 _ _ b hidden_added
  rw [sim_native_history68] at logged_added
  obtain ⟨e,member_added,pair_added⟩ := List.mem_map.mp logged_added
  have consumer_address : e.1.2 = b := congrArg Prod.fst pair_added
  obtain ⟨r,r_address,r_site⟩ := source_tree_read_point70 s store (cut38 store) (fun t => u (.inl t))
    (fun _ => x (anchor57 s0 store)) guard_added c2width_added e member_added (forestPointKind36s q)
    (by rw [consumer_address,← q_address]; exact forest_point_shape36s H s store _ q)
    (forest_class36s q)
  have sites_added := source_forest_point_keys36s s store (cut38 store) (fun t => u (.inl t))
    (fun _ => x (anchor57 s0 store)) guard_added (good_source_safe65 s0 store publish0 Dc67 x u good_added)
    q r (q_address.trans (consumer_address.symm.trans r_address.symm))
  have original_site : forestPointSite36s q = (p.source.source.attempt,
      treeSite33 (treeNumber36s p.source.tree) p.index) := by
    simp only [forestPointSite36s,← attempt_added,← tree_added,level_added,← index_added,PModel.offset,Nat.zero_add]
  refine ⟨e,member_added,by rwa [consumer_address],?_⟩
  exact r_site.symm.trans (sites_added.symm.trans original_site)

/-- A bounded original salt producer is unselected when its ORIGINAL leaf
read is public. Native hidden-consumer existence and same-site read equality
are supplied internally. ADDED leaf_* are literal readback attachments. -/
theorem native_public_leaf_salt_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (p : SaltPoint70 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) store
      (sourceWhole35 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
        (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))))
    (address_added : a.1.2 = saltPointAddress70 p)
    (leaf : (Occurrence33 × Bytes) × State)
    (leaf_read_added : leaf ∈ nativeHistory68 s0 store x u)
    (leaf_site_added : callSite36s leaf.1.1 = (p.source.source.attempt,
      treeSite33 (treeNumber36s p.source.tree) p.index))
    (leaf_public_added : ¬hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) leaf.1.2) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  intro selected_added
  obtain ⟨e,member_added,hidden_added,site_added⟩ := native_selected_salt_leaf_site70 s0 store publish0 x u
    guard_added c2width_added good_added i a read_added selected_added p address_added
  have bound_added : p.index < PModel.offset 18 19 := by
    simpa only [PModel.offset,Nat.zero_add] using offset_lt49 0 p.index (by omega) p.indexBound
  have same_added := native_tree_site_entry70 s0 store x u e leaf member_added leaf_read_added
    p.source.tree p.source.source.attempt p.index bound_added site_added leaf_site_added
  rw [same_added] at hidden_added
  exact leaf_public_added hidden_added

#print axioms native_selected_salt_leaf_site70
#print axioms native_public_leaf_salt_unselected70
end PTOP.AspisPrivacyCertificate62
