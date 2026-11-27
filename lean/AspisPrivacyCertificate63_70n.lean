import AspisPrivacyCertificate63_70m

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false

/-- General native squeeze readback comparison. Both nonselection facts,
nonsharing, nonbinding, freshness and labelled readback are supplied here.
Only the actual indexed reads and their squeeze constructors remain local
attachment obligations; no whole-tape or all-answer equality is assumed. -/
theorem native_squeeze_reader_overlap70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (precheck_added : publicPrecheck21 s0 = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (n : Nat),
      ((backbone21 s0).encodeC2 r hs n).length = 128)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (i : Fin 28427056) (a b : (Occurrence33 × Bytes) × State) (s t : State)
    (left_read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (right_read_added : (nativeHistory68 s0 store x v)[i.val]? = some b)
    (left_squeeze_added : a.1.2 = challengeInput s)
    (right_squeeze_added : b.1.2 = challengeInput t)
    (overlap_added : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) :
    nativeReader62 (nativeHistory68 s0 store x u) a.1.1.1 a.1.1.2.1 a.1.1.2.2 =
      nativeReader62 (nativeHistory68 s0 store x v) b.1.1.1 b.1.1.2.1 b.1.1.2.2 := by
  have left_sites_added := native_phase_sites70 s0 store x u guard_added precheck_added c2width_added
    a (List.mem_of_getElem? left_read_added) (by rw [left_squeeze_added]; exact (phase_lengths35 s).1)
  have right_sites_added := native_phase_sites70 s0 store x v guard_added precheck_added c2width_added
    b (List.mem_of_getElem? right_read_added) (by rw [right_squeeze_added]; exact (phase_lengths35 t).1)
  exact nativeReader_overlap70 s0 store publish0 x u v guard_added precheck_added c2width_added
    left_good_added right_good_added i a b left_read_added right_read_added
    left_sites_added.1 right_sites_added.1 left_sites_added.2 right_sites_added.2
    (native_squeeze_unselected70 s0 store publish0 x u guard_added i a s left_read_added left_squeeze_added)
    (native_squeeze_unselected70 s0 store publish0 x v guard_added i b t right_read_added right_squeeze_added)
    overlap_added

#print axioms native_squeeze_reader_overlap70
end PTOP.AspisPrivacyCertificate62
