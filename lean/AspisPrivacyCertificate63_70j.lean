import AspisPrivacyCertificate63_70h

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- A literal native indexed event supplies its labelled readback value;
label uniqueness is the existing nativeReader_mem63 supplier. -/
theorem nativeReader_index70 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (i : Nat)
    (e : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i]? = some e) :
    nativeReader62 (nativeHistory68 s0 store x u) e.1.1.1 e.1.1.2.1 e.1.1.2.2 = e.2 := by
  exact nativeReader_mem63 (withCoins50 s0 (jointCoins62 u)) store (nativeHash68 s0 store x u)
    e (List.mem_of_getElem? read_added)

/-- Matched fresh output-reader slots agree from the actual complementary
coordinates. The ADDED local obligations are indexed attachment, nonselection,
nonsharing and nonbinding; all freshness and readback facts are supplied. -/
theorem nativeReader_overlap70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (n : Nat),
      ((backbone21 s0).encodeC2 r hs n).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (i : Fin 28427056) (a b : (Occurrence33 × Bytes) × State)
    (left_read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (right_read_added : (nativeHistory68 s0 store x v)[i.val]? = some b)
    (left_nonshared_added : a.1.2 ≠ s0.publicInput.pubBytes)
    (right_nonshared_added : b.1.2 ≠ s0.publicInput.pubBytes)
    (left_nonbinding_added : (callSite36s a.1.1).2 ≠ .poolBinding)
    (right_nonbinding_added : (callSite36s b.1.1).2 ≠ .poolBinding)
    (left_unselected_added : Sum.inl i ∉ commonInventory69 s0 store publish0 x u)
    (right_unselected_added : Sum.inl i ∉ commonInventory69 s0 store publish0 x v)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    nativeReader62 (nativeHistory68 s0 store x u) a.1.1.1 a.1.1.2.1 a.1.1.2.2 =
      nativeReader62 (nativeHistory68 s0 store x v) b.1.1.1 b.1.1.2.1 b.1.1.2.2 := by
  rw [nativeReader_index70 s0 store x u i.val a left_read_added,
    nativeReader_index70 s0 store x v i.val b right_read_added]
  rw [native_nonbinding_value68 s0 store publish0 x u guard_added precheck_added c2width_added
    left_good_added i.val i.isLt a left_read_added left_nonshared_added left_nonbinding_added,
    native_nonbinding_value68 s0 store publish0 x v guard_added precheck_added c2width_added
    right_good_added i.val i.isLt b right_read_added right_nonshared_added right_nonbinding_added]
  exact overlap_added _ left_unselected_added right_unselected_added

#print axioms nativeReader_index70
#print axioms nativeReader_overlap70
end PTOP.AspisPrivacyCertificate62
