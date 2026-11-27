import AspisPrivacyCertificate63_70cg
import AspisPrivacyCertificate63_70ci

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP PTOP.ComposeReadback49cP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 sim62 guarded33

/-- Original native tree addresses have their explicit leaf/parent
byte shape. ADDED payload_width_added is the original bounded leaf width. -/
theorem native_tree_shape70 (x : AspisRR.Public) (H : Hash) (d : PModel.Input)
    (tree : TreeFlavour36s) (l idx : Nat)
    (payload_width_added : (d.payload idx).length = if tree = .c1 then 480 else 128) :
    Shape35 x.pubBytes.length (if l = 0 then treeKind36s tree else .parent)
      (nativeTreeAddress36s x H d tree l idx) := by
  cases l with
  | zero =>
    cases tree <;> simp only [reduceCtorEq,ite_true,ite_false] at payload_width_added ⊢
    · exact leaf_shape35 _ .c1 _ _ (Or.inl rfl) (by simp only [length35,payload_width_added])
    · exact leaf_shape35 _ .c2 _ _ (Or.inr (Or.inl rfl)) (by simp only [length35,payload_width_added])
    · exact leaf_shape35 _ .folded _ _ (Or.inr (Or.inr rfl)) (by simp only [length35,payload_width_added])
  | succ l => exact parent_shape35 _ _ _

/-- The shape chosen for every original tree coordinate has class one. -/
theorem native_tree_shape_class70 (tree : TreeFlavour36s) (l : Nat) :
    classOf36s (if l = 0 then treeKind36s tree else .parent) = 1 := by
  cases l <;> cases tree <;> rfl

#print axioms native_tree_shape70
#print axioms native_tree_shape_class70
/-- Right children and non-C1 roots are unselected, using actual original
site and shape classification. No source forest is assumed by the caller. -/
theorem native_original_nonleft_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (tree : TreeFlavour36s) (k l idx : Nat) (index_added : idx < PModel.width 18 l)
    (nonleft_added : idx % 2 = 1 ∨ (l = 18 ∧ tree ≠ .c1))
    (child : (Occurrence33 × Bytes) × State)
    (child_read_added : child ∈ nativeHistory68 s0 store x u)
    (child_site_added : callSite36s child.1.1 = (k,treeSite33 (treeNumber36s tree) (PModel.offset 18 l+idx)))
    (kind : Kind35) (shape_added : Shape35 s0.publicInput.pubBytes.length kind child.1.2)
    (class_added : classOf36s kind = 1)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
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
  apply native_nonleft_forest_unselected70 s0 store publish0 x u guard_added c2width_added good_added
    i a read_added p (address_added.trans point_address_added.symm)
  simpa only [keys_added.1,keys_added.2.2.1,keys_added.2.2.2] using nonleft_added

#print axioms native_original_nonleft_unselected70
end PTOP.AspisPrivacyCertificate62
