import AspisPrivacyCertificate63_70jm

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- Original complete invariant at all positions, with precisely the same
Good/class/raw-overlap endpoints, physical indices, literal labels, addresses,
nonselection at BOTH points, native answers and transcript memberships. -/
def PublishedTranscriptChain70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) : Prop :=
  ∀ (x : ↥(AD57 s0 store) → State) (u v : J57 → State),
    Good65 s0 store publish0 Dc67 x u → Good65 s0 store publish0 Dc67 x v →
    classMap62 s0 store x u = classMap62 s0 store x v →
    (∀ j, j ∉ commonInventory69 s0 store publish0 x u →
      j ∉ commonInventory69 s0 store publish0 x v → u j = v j) →
    ∀ (k : Fin 8) (pubU pubV : Publication),
    (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pubU →
    (eval (nativeLabelHash36s (nativeHash68 s0 store x v))
      (guarded33 (withCoins50 s0 (jointCoins62 v)) store)).2.outcome = .published k.val pubV →
    let readerU := nativeReader62 (nativeHistory68 s0 store x u) k.val
    let readerV := nativeReader62 (nativeHistory68 s0 store x v) k.val
    let gameU : GamePublication := ⟨pubU,transcriptAnswersX readerU⟩
    let gameV : GamePublication := ⟨pubV,transcriptAnswersX readerV⟩
    let invariant := fun (t : Fin 115) =>
      ∃ (i : Fin 28423216) (a b : (Occurrence33 × Bytes) × State),
        (nativeHistory68 s0 store x u)[i.val]? = some a ∧
        (nativeHistory68 s0 store x v)[i.val]? = some b ∧
        a.1.1 = (k.val,transcriptCoordinateX t.val) ∧
        b.1.1 = (k.val,transcriptCoordinateX t.val) ∧
        a.1.2 = b.1.2 ∧
        Sum.inl i ∉ commonInventory69 s0 store publish0 x u ∧
        Sum.inl i ∉ commonInventory69 s0 store publish0 x v ∧ a.2 = b.2 ∧
        (a.1.2,a.2) ∈ transcriptReads10 s0.publicInput gameU ∧
        (b.1.2,b.2) ∈ transcriptReads10 s0.publicInput gameV
    ∀ t : Fin 115, invariant t

/-- The original single chronological induction, invoked ONCE. Every
payload is supplied by native_publishing_payload_step70, every physical index
and literal current address by their native suppliers. ADDED advances_added
is the only remaining chain-construction boundary; it is not adopted as a row. -/
theorem native_publishing_chain_of_advances70 {C D Pi : Type}
    (s0 : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (c2width_added : ∀ (r : Ready) (hs : List Semantic.Q) (j : Nat),
      ((backbone21 s0).encodeC2 r hs j).length = 128)
    (advances_added : PublishedAdvanceReverseClosure70 s0 store publish0) :
    PublishedTranscriptChain70 s0 store publish0 := by
  intro x u v gu gv cl overlap k pu pv hu hv
  dsimp only
  have step := native_publishing_chain_step_of_advances70 s0 store publish0 guard_added c2width_added advances_added
    x u v gu gv cl overlap k pu pv hu hv
  have payload := native_publishing_payload_step70 s0 store publish0 guard_added c2width_added
    x u v gu gv cl overlap k pu pv hu hv
  exact transcript_chain_induction70 _ _ step payload

#print axioms native_publishing_chain_of_advances70
end PTOP.AspisPrivacyCertificate62
