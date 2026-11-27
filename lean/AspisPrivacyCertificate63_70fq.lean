import AspisPrivacyCertificate63_70fj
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
set_option maxRecDepth 2048
attribute [local irreducible] sourceHash35 sim62 guarded33


/-- Exact family-independent missing reverse-use attachment. Unlike the
accepted classification, this requires every designated transcript consumer
of the slot's value to be public. It is not an adopted row. -/
def RemainingConsumerExposure70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (i : Fin 28427056) : Prop :=
  ∀ b, TranscriptConsumer70 (withCoins50 s0 (jointCoins62 u)) store (cut38 store)
    (fun j => u (.inl j)) (fun _ => x (anchor57 s0 store)) b →
    u (.inl i) ∈ windows56 s0.publicInput.pubBytes.length b →
    ¬hiddenRead64 s0.publicInput.pubBytes (sim62 s0 store publish0 (sharedHash62 s0 store x) u) b

/-- Generic assembly of the accepted 42-coordinate attachment. ADDED
consumer_exposure_added is the exact reverse-use publicity obligation still
missing from classification alone. No answer or cross-run equality is assumed. -/
theorem native_remaining_unselected_of_exposure70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (good_added : Good65 s0 store publish0 Dc67 x u)
    (k t : Nat) (slot_added : t ∈ remainingTranscriptIndices70)
    (i : Fin 28427056) (a : (Occurrence33 × Bytes) × State)
    (read_added : (nativeHistory68 s0 store x u)[i.val]? = some a)
    (coordinate_added : a.1.1 = (k,transcriptCoordinateX t))
    (consumer_exposure_added : RemainingConsumerExposure70 s0 store publish0 x u i) :
    Sum.inl i ∉ commonInventory69 s0 store publish0 x u := by
  intro selected_added
  obtain ⟨b,hidden_added,consumer_added,window_added⟩ := native_remaining_selected_consumer70
    s0 store publish0 x u guard_added c2width_added good_added k t slot_added i a read_added
    coordinate_added selected_added
  have value_added := native_selected_value70 s0 store publish0 x u i a read_added selected_added
  rw [value_added] at window_added
  exact consumer_exposure_added b consumer_added window_added hidden_added

#print axioms native_remaining_unselected_of_exposure70
end PTOP.AspisPrivacyCertificate62
