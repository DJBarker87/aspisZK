import AspisPrivacyCertificate63_70fu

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

/-- One exact open statement for all 42 original published coordinates.
No changed inventory, output equality or stability premise is hidden here. -/
def PublishedRemainingReverseClosure70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u : J57 → State),
    Good65 s0 store publish0 Dc67 x u → ∀ (k : Fin 8) (pub : Publication),
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub →
    ∀ (t : Nat), t ∈ remainingTranscriptIndices70 →
    ∀ (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State),
    (nativeHistory68 s0 store x u)[i.val]? = some a →
    a.1.1 = (k.val,transcriptCoordinateX t) →
    RemainingReverseClosure70 s0 store publish0 x u i

/-- The requested unselection contract for the same 42 coordinates. -/
def PublishedRemainingUnselection70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u : J57 → State),
    Good65 s0 store publish0 Dc67 x u → ∀ (k : Fin 8) (pub : Publication),
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub →
    ∀ (t : Nat), t ∈ remainingTranscriptIndices70 →
    ∀ (i : Fin 28423216) (a : (Occurrence33 × Bytes) × State),
    (nativeHistory68 s0 store x u)[i.val]? = some a →
    a.1.1 = (k.val,transcriptCoordinateX t) →
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u

/-- The displayed reverse closure is exactly the unfinished unselection
obligation, rather than a stronger replacement. Neither side is supplied. -/
theorem published_remaining_unselection_iff70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128) :
    PublishedRemainingUnselection70 s0 store publish0 ↔
      PublishedRemainingReverseClosure70 s0 store publish0 := by
  constructor
  · intro unselected_added x u gu k pub hp t ht i a hi hc
    exact (native_remaining_unselection_iff70 s0 store publish0 x u guard_added c2width_added gu
      k.val t ht i a hi hc).mp (unselected_added x u gu k pub hp t ht i a hi hc)
  · intro closure_added x u gu k pub hp t ht i a hi hc
    exact (native_remaining_unselection_iff70 s0 store publish0 x u guard_added c2width_added gu
      k.val t ht i a hi hc).mpr (closure_added x u gu k pub hp t ht i a hi hc)

#print axioms published_remaining_unselection_iff70
end PTOP.AspisPrivacyCertificate62
