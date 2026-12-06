import AspisPrivacyCertificate63_70l
import AspisPrivacyCertificate63_68bk

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- Every actual 33-byte phase read is nonshared and nonbinding. No
fixture, late-index bound, Good or cross-run shape hypothesis is used. -/
theorem native_phase_sites70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (n : Nat),
      ((backbone21 s0).encodeC2 r hs n).length = 128)
    (a : (Occurrence33 × Bytes) × State) (read_added : a ∈ nativeHistory68 s0 store x u)
    (length_added : a.1.2.length = 33) :
    a.1.2 ≠ s0.publicInput.pubBytes ∧ (callSite36s a.1.1).2 ≠ .poolBinding := by
  constructor
  · intro shared_added
    have width_added := (public_guard35 s0.publicInput guard_added).1
    rw [← shared_added,length_added] at width_added
    omega
  · intro binding_added
    have address_added := native_binding_address68 (withCoins50 s0 (jointCoins62 u)) store
      (cut38 store) (fun t => u (.inl t)) (fun _ => x (anchor57 s0 store))
      guard_added precheck_added c2width_added a read_added binding_added
    have sizes_added := congrArg List.length address_added
    rw [length_added,canonical_binding_length68] at sizes_added
    omega

/-- Every actual squeeze read has an unselected tape coordinate in the
fixed inventory, including squeezes carried by the publishing replay. The
ADDED address fact identifies the original squeeze constructor only. -/
theorem native_squeeze_unselected70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State) (s : State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (squeeze_added : a.1.2 = challengeInput s) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  apply native_unclassified_unselected69 s0 store publish0 x u i a read_added
  rw [squeeze_added]
  exact squeeze_kind70 _ (public_guard35 s0.publicInput guard_added).1 s

#print axioms native_phase_sites70
#print axioms native_squeeze_unselected70
end PTOP.AspisPrivacyCertificate62
