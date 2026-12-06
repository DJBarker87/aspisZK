import AspisPrivacyCertificate63_69h

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Exact remaining compatibility criterion for the FIXED common inventory.
The right side isolates tape producer selection, nonce origin selection and
non-nonce fill selection. This theorem is a reduction, not a supplier of any
of the three native invariances. It adds no premise or protocol row. -/
theorem common_compatible_iff69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) :
    GoodCompatible65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0) ↔
      ∀ x u v, Good65 s0 store publish0 Dc67 x u → Good65 s0 store publish0 Dc67 x v →
        classMap62 s0 store x u = classMap62 s0 store x v →
        (∀ j, j ∉ commonInventory69 s0 store publish0 x u →
          j ∉ commonInventory69 s0 store publish0 x v → u j = v j) →
        (∀ i, Sum.inl i ∈ taggedRoleInventory65 s0 store publish0 x u ↔
          Sum.inl i ∈ taggedRoleInventory65 s0 store publish0 x v) ∧
        (∀ k, Sum.inr (k,.nonce) ∈ taggedRoleInventory65 s0 store publish0 x u ↔
          Sum.inr (k,.nonce) ∈ taggedRoleInventory65 s0 store publish0 x v) ∧
        (∀ k, fillSelected69 (taggedRoleInventory65 s0 store publish0 x u) k ↔
          fillSelected69 (taggedRoleInventory65 s0 store publish0 x v) k) := by
  constructor
  · intro compatible_added x u v left_added right_added class_added overlap_added
    exact (closed_eq_iff69 _ _).mp
      (compatible_added x u v left_added right_added class_added overlap_added)
  · intro components_added x u v left_added right_added class_added overlap_added
    exact (closed_eq_iff69 _ _).mpr
      (components_added x u v left_added right_added class_added overlap_added)

#print axioms common_compatible_iff69
end PTOP.AspisPrivacyCertificate62
