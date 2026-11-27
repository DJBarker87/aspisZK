import AspisPrivacyCertificate63_70kf
import AspisPrivacyCertificate63_70jn

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Reuse the original single induction with all thirty-nine native
reverse advances now supplied. No chain-construction premise remains. -/
theorem native_publishing_chain70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) :
    PublishedTranscriptChain70 s0 store publish0 :=
  native_publishing_chain_of_advances70 s0 store publish0 guard_added c2width_added
    (native_publishing_reverse_complete_step70 s0 store publish0 guard_added c2width_added).1

/-- The exact answer bridge for all original transcript coordinates.
The indexed native witnesses, original literal labels and answers are the
ones supplied by the original single chain, not unrelated replay witnesses. -/
theorem native_publishing_transcript_answers70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (gu : Good65 s0 store publish0 Dc67 x u) (gv : Good65 s0 store publish0 Dc67 x v)
    (cl : classMap62 s0 store x u = classMap62 s0 store x v)
    (overlap : ∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j)
    (k : Fin 8) (pu pv : Publication)
    (hu : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pu)
    (hv : (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pv) :
    (∀ t < 115, nativeReader62 (nativeHistory68 s0 store x u) k.val (transcriptCoordinateX t).1 (transcriptCoordinateX t).2 =
      nativeReader62 (nativeHistory68 s0 store x v) k.val (transcriptCoordinateX t).1 (transcriptCoordinateX t).2) ∧
    transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x u) k.val) =
      transcriptAnswersX (nativeReader62 (nativeHistory68 s0 store x v) k.val) := by
  have chain := native_publishing_chain70 s0 store publish0 guard_added c2width_added x u v gu gv cl overlap k pu pv hu hv
  have answers (t : Nat) (ht : t < 115) :
      nativeReader62 (nativeHistory68 s0 store x u) k.val (transcriptCoordinateX t).1 (transcriptCoordinateX t).2 =
        nativeReader62 (nativeHistory68 s0 store x v) k.val (transcriptCoordinateX t).1 (transcriptCoordinateX t).2 := by
    obtain ⟨i,a,b,ha,hb,ca,cb,_,_,_,eq,_,_⟩ := chain ⟨t,ht⟩
    have ua := nativeReader_index70 s0 store x u i.val a ha
    have vb := nativeReader_index70 s0 store x v i.val b hb
    rw [ca] at ua
    rw [cb] at vb
    exact ua.trans (eq.trans vb.symm)
  refine ⟨answers,?_⟩
  apply List.map_congr_left
  intro t ht
  exact answers t (List.mem_range.mp ht)

#print axioms native_publishing_chain70
#print axioms native_publishing_transcript_answers70
end PTOP.AspisPrivacyCertificate62
