import AspisPrivacyCertificate63_69gh
import AspisPrivacyCertificate63_69cx
import AspisPrivacyCertificate63_68be
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- All matched decoding sites, including every squeeze and rejected
sampler draw, have identical actual answers from common-inventory overlap.
ADDED indexed reads, same label and static site tests are local suppliers. -/
theorem native_decoded_overlap69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true) (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (i : Fin 28423216) (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (right_read_added : (nativeHistory68 s0 store x v)[i.val]? = some b)
    (label_added : a.1.1 = b.1.1)
    (decoded_added : siteWhole69 (callSite36s a.1.1).2 = none)
    (nonstatement_added : (callSite36s a.1.1).2 ≠ .statement) : a.2 = b.2 := by
  have left_kind_added := native_whole_kind69 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added a
    (List.mem_of_getElem? left_read_added)
  have right_kind_added := native_whole_kind69 (withCoins50 s0 (jointCoins62 v)) store (cut38 store)
    (fun t => v (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added b
    (List.mem_of_getElem? right_read_added)
  rw [decoded_added] at left_kind_added
  rw [← label_added,decoded_added] at right_kind_added
  have left_nonbinding_added : (callSite36s a.1.1).2 ≠ .poolBinding := by
    intro same_added
    rw [same_added] at decoded_added
    cases decoded_added
  have right_nonbinding_added : (callSite36s b.1.1).2 ≠ .poolBinding := by
    rw [← label_added]
    exact left_nonbinding_added
  have left_nonshared_added : a.1.2 ≠ s0.publicInput.pubBytes := by
    intro shared_added
    exact nonstatement_added ((native_shared_iff68 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
      (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added a
      (List.mem_of_getElem? left_read_added)).mp shared_added)
  have right_nonshared_added : b.1.2 ≠ s0.publicInput.pubBytes := by
    intro shared_added
    have site_added := (native_shared_iff68 (withCoins50 s0 (jointCoins62 v)) store (cut38 store)
      (fun t => v (.inl t)) (fun _ => x (anchor57 s0 store)) guard_added precheck_added c2width_added b
      (List.mem_of_getElem? right_read_added)).mp shared_added
    rw [← label_added] at site_added
    exact nonstatement_added site_added
  have draw_added := native_unclassified_draw69 s0 store publish0 x u v i a b left_read_added right_read_added
    left_kind_added right_kind_added overlap_added
  exact (native_nonbinding_value68 s0 store publish0 x u guard_added precheck_added c2width_added
    left_good_added i.val i.isLt a left_read_added left_nonshared_added left_nonbinding_added).trans
      (draw_added.trans (native_nonbinding_value68 s0 store publish0 x v guard_added precheck_added c2width_added
        right_good_added i.val i.isLt b right_read_added right_nonshared_added right_nonbinding_added).symm)
#print axioms native_decoded_overlap69
end PTOP.AspisPrivacyCertificate62
