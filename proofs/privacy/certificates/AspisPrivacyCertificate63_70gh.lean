import AspisPrivacyCertificate63_70fv
import AspisPrivacyCertificate63_70gf
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeWidths35P PTOP.ComposeFactor38P PTOP.AspisPrivacyCertificate57aP
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33





/-- Exact remaining exposure transport outside the now-discharged 42
published transcript sites. This is an open construction, not an adopted row. -/
def OtherPublishedExposureTransport70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (left_good_added : Good65 s0 store publish0 Dc67 x u)
    (right_good_added : Good65 s0 store publish0 Dc67 x v)
    (class_added : classMap62 s0 store x u = classMap62 s0 store x v)
    (cell_added : AspisRR.Round150.StableSelection.Cell
      (goodStableExtension65 s0 store publish0 Dc67 (commonInventory69 s0 store publish0)
        x (classMap62 s0 store x u)) u v)
    (e f : (Occurrence33 × Bytes) × State)
    (left_read_added : e ∈ nativeHistory68 s0 store x u)
    (right_read_added : f ∈ nativeHistory68 s0 store x v)
    (site_added : callSite36s e.1.1 = callSite36s f.1.1) ,
    (callSite36s e.1.1).2 ≠ .statement →
    ∀ (k : Nat) (pub : Publication),
      (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
        (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k pub →
      (∀ t, t ∈ remainingTranscriptIndices70 → e.1.1 ≠ (k,transcriptCoordinateX t)) →
    ∀ o, (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 = some o →
      ((∃ a ∈ outputReads62 o, a.1 = e.1.2) ↔ (∃ a ∈ outputReads62 o, a.1 = f.1.2))


/-- Existing output equality plus the new native 42-site attachment reduces
the stability-worker request exactly to exposure at all OTHER matched sites. -/
theorem publishing_exposure_pair_iff_other_transport70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (publishing_overlap_added : PublishingOverlap70 s0 store publish0) :
    PublishingExposurePair70 s0 store publish0 ↔ OtherPublishedExposureTransport70 s0 store publish0 := by
  rw [publishing_exposure_pair_iff_transport70 s0 store publish0 publishing_overlap_added]
  constructor
  · intro transport_added x u v gu gv class_added cell_added e f he hf site_added nonstatement_added k pub hp other_added o ho
    exact transport_added x u v gu gv class_added cell_added e f he hf site_added nonstatement_added k pub hp o ho
  · intro transport_added x u v gu gv class_added cell_added e f he hf site_added nonstatement_added k pub hp o ho
    by_cases remaining_added : ∃ t, t ∈ remainingTranscriptIndices70 ∧ e.1.1 = (k,transcriptCoordinateX t)
    · obtain ⟨t,ht,hcoord⟩ := remaining_added
      obtain ⟨precheck_added,target,reached_added,_⟩ := native_published_stage63
        (withCoins50 s0 (jointCoins62 u)) store (nativeHash68 s0 store x u) k pub hp
      have range_added := reached_range50 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u))
        8 0 store k target reached_added
      let kfin : Fin 8 := ⟨k,by omega⟩
      have absent_added := published_remaining_exposure_pair70 s0 store publish0 x u v guard_added c2width_added
        gu gv class_added e f he hf site_added kfin pub hp t ht hcoord nonstatement_added
      have output_added := cellOutputGood70 s0 store publish0 publishing_overlap_added x u v gu gv class_added cell_added
      rw [← output_added,ho] at absent_added
      change (∀ a ∈ outputReads62 o, a.1 ≠ e.1.2) ↔ (∀ a ∈ outputReads62 o, a.1 ≠ f.1.2) at absent_added
      rw [no_output_read_iff70,no_output_read_iff70] at absent_added
      exact not_iff_not.mp absent_added
    · exact transport_added x u v gu gv class_added cell_added e f he hf site_added nonstatement_added k pub hp
        (by intro t ht hcoord; exact remaining_added ⟨t,ht,hcoord⟩) o ho

#print axioms publishing_exposure_pair_iff_other_transport70
end PTOP.AspisPrivacyCertificate62
