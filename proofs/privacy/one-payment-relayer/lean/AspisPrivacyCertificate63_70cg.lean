import AspisPrivacyCertificate63_70bw

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeReadback49cP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- Literal tree sites retain both their tree number and their ordinal. -/
theorem tree_site_keys70 (t v n m : Nat) (site_added : treeSite33 t n = treeSite33 v m) :
    t = v ∧ n = m := by
  unfold treeSite33 at site_added
  split_ifs at site_added <;> simp_all <;> omega

/-- An actual classified forest site's coordinates are its original
bounded tree coordinates, including tree flavour and reached attempt. -/
theorem forest_site_keys70 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (domain : Set Bytes) (p : ForestPoint36s H s store domain)
    (tree : TreeFlavour36s) (k l idx : Nat) (index_added : idx < PModel.width 18 l)
    (site_added : forestPointSite36s p = (k,treeSite33 (treeNumber36s tree) (PModel.offset 18 l+idx))) :
    p.source.tree = tree ∧ p.source.source.attempt = k ∧ p.level = l ∧ p.index = idx := by
  have numbers_added := tree_site_keys70 _ _ _ _ (congrArg Prod.snd site_added)
  have tree_added : p.source.tree = tree := by
    have number_added := numbers_added.1
    cases ht : p.source.tree <;> cases hv : tree <;> simp_all [treeNumber36s]
  have coords_added := forest_ordinal_key36s 18 p.level l p.index idx p.indexBound index_added numbers_added.2
  exact ⟨tree_added,congrArg Prod.fst site_added,coords_added.1,coords_added.2⟩

/-- Public original parent reads exclude selection of a tree producer at
its original coordinate. The source forest is obtained from actual read
classification; no source-forest or stability premise is adopted.
ADDED shape_added and the child/parent read, site and public attachments
are local mathematical antecedents discharged by concrete readback callers. -/
theorem native_original_parent_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (tree : TreeFlavour36s) (k l idx : Nat) (level_added : l < 18)
    (index_added : idx < PModel.width 18 l)
    (child parent : (Occurrence33 × Bytes) × State)
    (child_read_added : child ∈ nativeHistory68 s0 store x u)
    (parent_read_added : parent ∈ nativeHistory68 s0 store x u)
    (child_site_added : callSite36s child.1.1 = (k,treeSite33 (treeNumber36s tree) (PModel.offset 18 l+idx)))
    (parent_site_added : callSite36s parent.1.1 = (k,treeSite33 (treeNumber36s tree) (PModel.offset 18 (l+1)+idx/2)))
    (kind : Kind35) (shape_added : Shape35 s0.publicInput.pubBytes.length kind child.1.2)
    (class_added : classOf36s kind = 1)
    (parent_public_added : ¬hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) parent.1.2)
    (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (address_added : a.1.2 = child.1.2) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  let s := withCoins50 s0 (jointCoins62 u)
  let H := nativeHash68 s0 store x u
  obtain ⟨p,point_address_added,point_site_added⟩ := source_tree_read_point70 s store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added c2width_added child child_read_added
      kind shape_added class_added
  have keys_added := forest_site_keys70 H s store _ p tree k l idx index_added
    (point_site_added.trans child_site_added)
  apply native_public_parent_unselected70 s0 store publish0 x u guard_added c2width_added good_added
    i a read_added p (address_added.trans point_address_added.symm) (by rw [keys_added.2.2.1]; exact level_added)
    parent parent_read_added
  · simpa only [keys_added.1,keys_added.2.1,keys_added.2.2.1,keys_added.2.2.2] using parent_site_added
  · exact parent_public_added

#print axioms tree_site_keys70
#print axioms forest_site_keys70
#print axioms native_original_parent_unselected70
end PTOP.AspisPrivacyCertificate62
