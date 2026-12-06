import AspisPrivacyCertificate63_69dk
import AspisPrivacyCertificate63_69dl
import AspisPrivacyCertificate63_69dd
import AspisPrivacyCertificate63_69dm
import AspisPrivacyCertificate63_69du
import AspisPrivacyCertificate63_69dx
import AspisPrivacyCertificate63_69ef
import AspisPrivacyCertificate63_69ec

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

/-- Native first-material labels with all initial attachment/offset
facts supplied. ADDED entries name the two actual material branches;
there is no label, tape, seed, sampler-safety or output comparison premise. -/
theorem native_first_material_labels69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)

    (left_entry_added : MaterialEntry35 (nativeHash68 s0 store x u)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data 0 store) s0.publicInput)
    (right_entry_added : MaterialEntry35 (nativeHash68 s0 store x v)
      (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data 0 store) s0.publicInput)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    let dl := attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data 0 store
    let dr := attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data 0 store
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (material33 0 dl.encoder dl.witness (entryContext35 (nativeHash68 s0 store x u) dl s0.publicInput left_entry_added)
        left_entry_added.sec left_entry_added.nextStore)).1.map (fun e => e.1.1) =
    (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (material33 0 dr.encoder dr.witness (entryContext35 (nativeHash68 s0 store x v) dr s0.publicInput right_entry_added)
        right_entry_added.sec right_entry_added.nextStore)).1.map (fun e => e.1.1) := by
  dsimp only
  obtain ⟨left_front,left_tail,left_segment_added,left_count_added⟩ :=
    native_first_material_segment69 s0 store x u precheck_added left_entry_added
  obtain ⟨right_front,right_tail,right_segment_added,right_count_added⟩ :=
    native_first_material_segment69 s0 store x v precheck_added right_entry_added
  exact native_material_labels69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added 0 _ _ _ _ _ _ _ _ _ _
    left_front left_tail right_front right_tail left_segment_added right_segment_added
    (left_count_added.trans right_count_added.symm) overlap_added

#print axioms native_first_material_labels69
end PTOP.AspisPrivacyCertificate62
