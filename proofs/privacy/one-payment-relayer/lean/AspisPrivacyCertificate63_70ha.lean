import AspisPrivacyCertificate63_70gx
import AspisPrivacyCertificate63_70gs
import AspisPrivacyCertificate63_70fr

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- The original 115 transcript reads in chronological order. The 42 remaining
coordinates are a subset; the intervening absorb and squeeze reads are retained. -/
def transcriptChainOrder70 (r t : Fin 115) : Prop := r.val < t.val

/-- OPEN construction statement, not an adopted row. Every hypothesis is explicit.
The induction invariant retains the SAME physical tape coordinate, literal
addresses, nonselection at BOTH points, and equal native answers. Payload equality
is required only at the current absorb; no future answer or publication equality
is assumed. The native instance of this statement remains to be established. -/
def PublishedTranscriptChainStep70 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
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
    ∀ (t : Fin 115), (∀ r, transcriptChainOrder70 r t → invariant r) →
      (if t.val = 0 then pubU.roots.1 = pubV.roots.1
       else if t.val ≤ 81 ∧ (t.val-1)%3 = 0 then
         semanticPayload10 gameU ((t.val-1)/3) = semanticPayload10 gameV ((t.val-1)/3)
       else if 83 ≤ t.val ∧ t.val ≤ 92 ∧ (t.val-83)%3 = 0 then
         gameU.payload10 ((t.val-83)/3+27) = gameV.payload10 ((t.val-83)/3+27)
       else if t.val = 95 then gameU.payload10 31 = gameV.payload10 31
       else True) → invariant t

#check PublishedTranscriptChainStep70
#print axioms PublishedTranscriptChainStep70
end PTOP.AspisPrivacyCertificate62
