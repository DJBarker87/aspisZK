import AspisPrivacyCertificate63_69cn
import AspisPrivacyCertificate63_69l

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- For the fixed inventory on the exact distinct Good set, ALL coin
compatibility components are discharged. The sole remaining construction
condition is the displayed tape-producer selection invariance. ADDED fact
is public precheck; this is an exact reduction, not a tape supplier. -/
theorem common_compatible_tape_iff69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (precheck_added : publicPrecheck21 s0 = true) :
    GoodCompatible65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0) ↔
      ∀ x u v, Good65 s0 store publish0 Dc67 x u → Good65 s0 store publish0 Dc67 x v →
        classMap62 s0 store x u = classMap62 s0 store x v →
        (∀ j, j ∉ commonInventory69 s0 store publish0 x u →
          j ∉ commonInventory69 s0 store publish0 x v → u j = v j) →
        ∀ i, Sum.inl i ∈ taggedRoleInventory65 s0 store publish0 x u ↔
          Sum.inl i ∈ taggedRoleInventory65 s0 store publish0 x v := by
  rw [common_compatible_iff69]
  constructor
  · intro components_added x u v left_added right_added class_added overlap_added
    exact (components_added x u v left_added right_added class_added overlap_added).1
  · intro tape_added x u v left_added right_added class_added overlap_added
    refine ⟨tape_added x u v left_added right_added class_added overlap_added,?_,?_⟩
    · intro k
      simpa only [commonInventory69,taggedClosedInventory65,coinFillClosure_nonce65] using
        coin_same_class69 s0 store publish0 x u v precheck_added left_added.2 right_added.2 class_added (k,.nonce)
    · intro k
      simpa only [commonInventory69,taggedClosedInventory65,closed_root69] using
        coin_same_class69 s0 store publish0 x u v precheck_added left_added.2 right_added.2 class_added (k,.root 0)

#print axioms common_compatible_tape_iff69
end PTOP.AspisPrivacyCertificate62
