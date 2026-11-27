import AspisPrivacyCertificate63_70dd

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate56aP PTOP.ComposeFactor38P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeReadback49cP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- The literal original leaf window is its original salt, for all three
backends. Only original public validity and bounded payload width are used. -/
theorem native_tree_leaf_window70 (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
    (guard_added : sourcePublicCheck x = true) (tree : TreeFlavour36s) (idx : Nat)
    (width_added : (d.payload idx).length = if tree = .c1 then 480 else 128) :
    windows56 x.pubBytes.length (nativeTreeAddress36s x H d tree 0 idx) = [d.salt idx] := by
  have shape_added := native_tree_shape70 x H d tree 0 idx width_added
  change Shape35 x.pubBytes.length (treeKind36s tree) (nativeTreeAddress36s x H d tree 0 idx) at shape_added
  rw [windows_of_kind56 _ _ _ (public_guard35 x guard_added).1 shape_added]
  simp only [PTOP.AspisPrivacyCertificate56dP.winOff_leaf56,
    Option.toList_some,List.map_cons,List.map_nil,nativeTreeAddress36s,AspisRR.Repaired.frameAddress]
  rw [← width_added,leaf_salt_read56]

/-- A published original leaf makes every native salt producer of that
leaf's salt unselected. Source-forest reconstruction, whole-domain binding
and the exact leaf window are discharged internally. ADDED inputs attach
the literal original leaf read/site and its public replay address, and the
actual salt read/shape/value; no cross-run equality or stability is assumed. -/
theorem native_public_tree_leaf_salt70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (tree : TreeFlavour36s) (d : PModel.Input) (k idx : Nat)
    (index_added : idx < PModel.width 18 0)
    (width_added : (d.payload idx).length = if tree = .c1 then 480 else 128)
    (leaf : (Occurrence33 × Bytes) × State)
    (leaf_read_added : leaf ∈ nativeHistory68 s0 store x u)
    (leaf_site_added : callSite36s leaf.1.1 = (k,treeSite33 (treeNumber36s tree) idx))
    (leaf_address_added : leaf.1.2 = nativeTreeAddress36s s0.publicInput (nativeHash68 s0 store x u) d tree 0 idx)
    (leaf_public_added : ¬hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) leaf.1.2)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (salt_shape_added : Shape35 s0.publicInput.pubBytes.length .salt a.1.2)
    (salt_value_added : a.2 = d.salt idx) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  have shape_added : Shape35 s0.publicInput.pubBytes.length
      (if 0 = 0 then treeKind36s tree else .parent) leaf.1.2 := by
    rw [leaf_address_added]
    exact native_tree_shape70 s0.publicInput (nativeHash68 s0 store x u) d tree 0 idx width_added
  have window_added : a.2 ∈ windows56 s0.publicInput.pubBytes.length leaf.1.2 := by
    rw [leaf_address_added,native_tree_leaf_window70 _ _ d guard_added tree idx width_added,List.mem_singleton]
    exact salt_value_added
  exact native_original_public_leaf_salt70 s0 store publish0 x u guard_added c2width_added good_added
    tree k idx index_added leaf leaf_read_added leaf_site_added
    (if 0 = 0 then treeKind36s tree else .parent) shape_added (native_tree_shape_class70 tree 0)
    leaf_public_added i a read_added salt_shape_added window_added

/-- Ordered projection membership retains an actual full opening, even
when queries repeat. This supplies the literal leaf replay for any backend. -/
theorem opening_projection_member70 (pub : Publication) (project : QueryOpening8 → TreeOpening8)
    (opening : Nat → TreeOpening8)
    (projection_added : pub.openings.map project = pub.queries.map opening)
    (q : Nat) (query_added : q ∈ pub.queries) :
    ∃ o ∈ pub.openings, project o = opening q := by
  have member_added : opening q ∈ pub.openings.map project := by
    rw [projection_added]
    exact List.mem_map.mpr ⟨q,query_added,rfl⟩
  exact List.mem_map.mp member_added

#print axioms native_tree_leaf_window70
#print axioms native_public_tree_leaf_salt70
#print axioms opening_projection_member70
end PTOP.AspisPrivacyCertificate62
