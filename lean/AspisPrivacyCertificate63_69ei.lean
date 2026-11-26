import AspisPrivacyCertificate63_69dk
import AspisPrivacyCertificate63_69dl
import AspisPrivacyCertificate63_69dd
import AspisPrivacyCertificate63_69dm
import AspisPrivacyCertificate63_69du
import AspisPrivacyCertificate63_69dx
import AspisPrivacyCertificate63_69ef
import AspisPrivacyCertificate63_69eg
import AspisPrivacyCertificate63_69eh
import AspisPrivacyCertificate63_69ek
import AspisPrivacyCertificate63_69ej

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sim62 sourceHash35

/-- COMPLETE first-prelude label synchronization on the distinct Good
cell. Initial attachment, offsets, both entropy/reservation branches and
both rejection streams are supplied internally. ADDED precheck, validity,
width, Good, class and common-inventory overlap are the original cell facts. -/
theorem native_first_prelude_labels69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)

    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (labelledPrelude36s (withCoins50 s0 (jointCoins62 u)) 0 store)).1.map (fun e => e.1.1) =
    (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (labelledPrelude36s (withCoins50 s0 (jointCoins62 v)) 0 store)).1.map (fun e => e.1.1) := by
  simp only [labelledPrelude36s,(withCoins_public50 s0 (jointCoins62 u)).1,
    (withCoins_public50 s0 (jointCoins62 v)).1]
  have material_iff_added := first_material_same_class69 s0 store x u v precheck_added class_added
  by_cases left_material_added : Nonempty (MaterialEntry35 (nativeHash68 s0 store x u)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data 0 store) s0.publicInput)
  · obtain ⟨left_entry_added⟩ := left_material_added
    obtain ⟨right_entry_added⟩ := material_iff_added.mp ⟨left_entry_added⟩
    apply prelude_labels_of_material69 (nativeHash68 s0 store x u) (nativeHash68 s0 store x v) 0
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data 0 store) (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data 0 store)
      s0.publicInput s0.publicInput left_entry_added right_entry_added
    exact native_first_material_labels69 s0 store publish0 x u v guard_added precheck_added c2width_added
      left_good_added right_good_added left_entry_added right_entry_added overlap_added
  · have right_material_added : ¬Nonempty (MaterialEntry35 (nativeHash68 s0 store x v)
        (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data 0 store) s0.publicInput) := fun h => left_material_added (material_iff_added.mpr h)
    apply prelude_nonmaterial_labels_pair69 (nativeHash68 s0 store x u) (nativeHash68 s0 store x v) 0
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data 0 store) (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data 0 store)
      s0.publicInput s0.publicInput left_material_added right_material_added
    exact first_entropy_same_class69 s0 store x u v precheck_added class_added

#print axioms native_first_prelude_labels69
end PTOP.AspisPrivacyCertificate62
