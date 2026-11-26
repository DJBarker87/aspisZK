import AspisPrivacyCertificate63_69dk
import AspisPrivacyCertificate63_69dl
import AspisPrivacyCertificate63_69dd
import AspisPrivacyCertificate63_69dm
import AspisPrivacyCertificate63_69du
import AspisPrivacyCertificate63_69dx
import AspisPrivacyCertificate63_69ea
import AspisPrivacyCertificate63_69eb

import AspisPrivacyCertificate63_69em
import AspisPrivacyCertificate63_69en
import AspisPrivacyCertificate63_69eo
import AspisPrivacyCertificate63_69ef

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

/-- At ANY paired reached attempts, COMPLETE prelude labels compare from
their literal attempt attachments and initial offset. Entropy/reservation
branches, material attachments, phase offsets and rejection streams are
supplied internally. ADDED attempt offsets remain the retry-induction
obligation; this does not assert whole-call compatibility. -/
theorem native_reached_prelude_labels69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)

    (k : Nat) (left_store right_store : Store)
    (left_reached_added : Reached35 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) 8 0 store k left_store)
    (right_reached_added : Reached35 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) 8 0 store k right_store)
    (left_before left_after right_before right_after : List ((Occurrence33 × Bytes) × State))
    (left_attempt_added : nativeHistory68 s0 store x u = left_before ++
      (eval (nativeLabelHash36s (nativeHash68 s0 store x u)) (attempt33 (withCoins50 s0 (jointCoins62 u)) k left_store)).1 ++ left_after)
    (right_attempt_added : nativeHistory68 s0 store x v = right_before ++
      (eval (nativeLabelHash36s (nativeHash68 s0 store x v)) (attempt33 (withCoins50 s0 (jointCoins62 v)) k right_store)).1 ++ right_after)
    (offset_added : left_before.length = right_before.length)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u)) (labelledPrelude36s (withCoins50 s0 (jointCoins62 u)) k left_store)).1.map (fun e => e.1.1) =
    (eval (nativeLabelHash36s (nativeHash68 s0 store x v)) (labelledPrelude36s (withCoins50 s0 (jointCoins62 v)) k right_store)).1.map (fun e => e.1.1) := by
  have tags_added := native_reached_tags_pair69 s0 store x u v k left_store right_store
    precheck_added class_added left_reached_added right_reached_added
  have entropy_added := attempt_entropy_same_tag69 (nativeHash68 s0 store x u) (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 u)) (withCoins50 s0 (jointCoins62 v)) k k left_store right_store tags_added
  have entries_added := attempt_material_same_tag69 (nativeHash68 s0 store x u) (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 u)) (withCoins50 s0 (jointCoins62 v)) k k left_store right_store tags_added
  simp only [labelledPrelude36s]
  apply prelude_labels_from_branches69 (nativeHash68 s0 store x u) (nativeHash68 s0 store x v) k
    (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 u))).data k left_store) (attemptData7 (backbone21 (withCoins50 s0 (jointCoins62 v))).data k right_store) (withCoins50 s0 (jointCoins62 u)).publicInput (withCoins50 s0 (jointCoins62 v)).publicInput entropy_added entries_added
  intro left_entry_added right_entry_added
  obtain ⟨left_front,left_tail,left_segment_added,left_count_added⟩ :=
    attempt_material_attachment69 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u)) k left_store left_entry_added
      (nativeHistory68 s0 store x u) left_before left_after left_attempt_added
  obtain ⟨right_front,right_tail,right_segment_added,right_count_added⟩ :=
    attempt_material_attachment69 (nativeHash68 s0 store x v) (withCoins50 s0 (jointCoins62 v)) k right_store right_entry_added
      (nativeHistory68 s0 store x v) right_before right_after right_attempt_added
  apply native_material_labels69 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added k _ _ _ _ _ _ _ _ _ _
    left_front left_tail right_front right_tail left_segment_added right_segment_added ?_ overlap_added
  exact left_count_added.trans ((congrArg (fun n => n+2) offset_added).trans right_count_added.symm)

#print axioms native_reached_prelude_labels69
end PTOP.AspisPrivacyCertificate62
