import AspisPrivacyCertificate63_70gr
import AspisPrivacyCertificate63_70gg

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor38P PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate57aP
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.MemoizedProgramLaw
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sourceHash35 sim62 guarded33



/-- Exact original native obligation after both starts and the final rho
advance are discharged. The other 39 advances retain the same quantifiers. -/
def PublishedAdvanceReverseClosure70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u : J57 → State),
    Good65 s0 store publish0 Dc67 x u → ∀ (k : Fin 8) (pub : Publication),
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub →
    ∀ (t : Nat), t ∈ remainingTranscriptIndices70 → t ≠ 0 → t ≠ 82 → t ≠ 114 →
    ∀ (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State),
    (nativeHistory68 s0 store x u)[i.val]? = some a →
    a.1.1 = (k.val,transcriptCoordinateX t) →
    RemainingReverseClosure70 s0 store publish0 x u i

/-- No construction premise is changed: the original 42-coordinate
obligation is exactly the remaining 39-coordinate proposition. -/
theorem published_remaining_reverse_closure_iff_advances70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) :
    PublishedRemainingReverseClosure70 s0 store publish0 ↔ PublishedAdvanceReverseClosure70 s0 store publish0 := by
  constructor
  · intro closure_added x u gu k pub hp t ht first_added second_added final_added i a hi hc
    exact closure_added x u gu k pub hp t ht i a hi hc
  · intro closure_added x u gu k pub hp t ht i a hi hc
    by_cases first_added : t = 0
    · exact (native_remaining_unselection_iff70 s0 store publish0 x u guard_added c2width_added gu
        k.val t ht i a hi hc).mp
        (native_published_starts_unselected70 s0 store publish0 x u guard_added c2width_added gu
          k pub hp t (Or.inl first_added) i a hi hc)
    by_cases second_added : t = 82
    · exact (native_remaining_unselection_iff70 s0 store publish0 x u guard_added c2width_added gu
        k.val t ht i a hi hc).mp
        (native_published_starts_unselected70 s0 store publish0 x u guard_added c2width_added gu
          k pub hp t (Or.inr second_added) i a hi hc)
    by_cases final_added : t = 114
    · subst t
      exact (native_remaining_unselection_iff70 s0 store publish0 x u guard_added c2width_added gu
        k.val 114 ht i a hi hc).mp
        (native_published_rho_end_unselected70 s0 store publish0 x u guard_added c2width_added gu
          k pub hp i a hi hc)
    · exact closure_added x u gu k pub hp t ht first_added second_added final_added i a hi hc

#print axioms published_remaining_reverse_closure_iff_advances70
end PTOP.AspisPrivacyCertificate62
