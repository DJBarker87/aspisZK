import AspisPrivacyCertificate63_70w

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Original static squeeze sites at a common physical slot have equal
native answers. Site-to-shape, nonselection, nonsharing/nonbinding and fresh
values are ALL supplied internally. ADDED synchronization inputs are only
the literal indexed reads and their original static sites. -/
theorem native_squeeze_site_overlap70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (i : Fin 28427056) (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (right_read_added : (nativeHistory68 s0 store x v)[i.val]? = some b)
    (left_site_added : SqueezeSite70 (callSite36s a.1.1).2)
    (right_site_added : SqueezeSite70 (callSite36s b.1.1).2)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) : a.2 = b.2 := by
  have left_shape_added := native_squeeze_site_shape70 s0 store x u guard_added c2width_added
    a (List.mem_of_getElem? left_read_added) left_site_added
  have right_shape_added := native_squeeze_site_shape70 s0 store x v guard_added c2width_added
    b (List.mem_of_getElem? right_read_added) right_site_added
  have left_sites_added := native_phase_sites70 s0 store x u guard_added precheck_added c2width_added
    a (List.mem_of_getElem? left_read_added) left_shape_added.1
  have right_sites_added := native_phase_sites70 s0 store x v guard_added precheck_added c2width_added
    b (List.mem_of_getElem? right_read_added) right_shape_added.1
  rw [native_nonbinding_value68 s0 store publish0 x u guard_added precheck_added c2width_added
      left_good_added i.val i.isLt a left_read_added left_sites_added.1 left_sites_added.2,
    native_nonbinding_value68 s0 store publish0 x v guard_added precheck_added c2width_added
      right_good_added i.val i.isLt b right_read_added right_sites_added.1 right_sites_added.2]
  exact overlap_added _
    (native_squeeze_site_unselected70 s0 store publish0 x u guard_added c2width_added i a left_read_added left_site_added)
    (native_squeeze_site_unselected70 s0 store publish0 x v guard_added c2width_added i b right_read_added right_site_added)

#print axioms native_squeeze_site_overlap70
end PTOP.AspisPrivacyCertificate62
