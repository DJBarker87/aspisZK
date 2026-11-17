import AspisHonestPlacedCopies
import AspisHonestSelectedSerialized
import R1PublicBaseMap
import R1ExactBaseProjection

/-! Serialize the selected semantic polynomials of the same placed trace.
The public statement uses the model's existing prime-field embedding. The
chosen theta=mu=eta=0 remain actual-transcript obligations, not assumptions
about an oracle or endpoint. No committed-word binding is proved here. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestPlacedSerialization
open R0P AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
open SemanticCoefficientCodec HonestPolynomialCodec
open AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.typeDecidableEq

def low (x : M31Exact) : LowWide :=
  ⟨ExactBaseProjection.embed x, by simp [ExactBaseProjection.embed]⟩

def cells (d : HonestSpend.Data) : Fin 29 → Fin 1024 → LowWide :=
  fun c r => low (HonestDigestPlacement.trace d c r)

def pub (d : HonestSpend.Data) : Public WideExact :=
  SpendDataMap.mapPublic ExactBaseProjection.embed (HonestSpend.statement d)

theorem trace_read (d : HonestSpend.Data) :
    HonestSelectedSerialized.trace (cells d) =
      fun c r => ExactBaseProjection.embed (HonestDigestPlacement.trace d c r) := rfl

def payloads (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024)
    (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) (root : State) : SemanticPrefixCodec.Full :=
  HonestSelectedSerialized.payloads pi (pub d) (cells d) lam chi zc alpha root

/-- Coefficient descent and polynomial readback for the actual placed data. -/
theorem serialized_sumcheck (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024)
    (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) (root : State) :
    R0P.Sumcheck.accept 27 10
      (HonestSelectedSerialized.G pi (pub d) (cells d) lam chi zc)
      (R0P.Mask.maskTotal (R0P.Mask.maskClaimsR0 HonestSelectedSerialized.B) pi
        (fun c r => ExactBaseProjection.embed (HonestDigestPlacement.trace d c r)))
      (fun i => polynomial (SemanticPayloadView.coeffAt (payloads d pi lam chi zc alpha root) i))
      (fun i => (alpha i).val) :=
  HonestSelectedSerialized.selected_serialized_sumcheck _ _ _ _ _ _ _ _

/-- The compact semantic section expands and reads to those very payloads. -/
theorem compact_read (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024)
    (lam chi : WideExact) (zc : Fin 10 → WideExact) (alpha : Fin 10 → LowWide)
    (root initialRoot : State) (a : Fin 116 → LowWide) (b : Fin 29 → LowWide)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → WideExact) (states : Fin 25 → State) :
    HonestCompactReadback.readCompact (algebraMap QM31Exact WideExact)
      (HonestCompactAssembly.storedSemantic (payloads d pi lam chi zc alpha root) a b)
      initialRoot c1 c2 ch states = some (SemanticPayloadView.pairs
        (fun _ => LiteralSemanticPrefix.c2Pair (algebraMap QM31Exact WideExact) c2)
        (payloads d pi lam chi zc alpha root) ch) :=
  HonestSelectedSerialized.compact_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

#print axioms trace_read
#print axioms serialized_sumcheck
#print axioms compact_read
end AspisRefine.HonestPlacedSerialization
