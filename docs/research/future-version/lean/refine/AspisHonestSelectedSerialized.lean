import AspisHonestMaskSubfield
import AspisHonestSemanticSerialization
import AspisHonestSelectedSemantic

/-! A hypothesis-free semantic sumcheck/codec constructor for eta zero,
with the selected theta=mu=0 prefix. All trace cells are supplied as typed
low-wide data. No original semantic family, spend, oracle consistency or
full input acceptance is inferred from these deliberately selected challenges. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSelectedSerialized
open R0P R0P.SemSource R0P.Mask R0P.Sumcheck
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
open SemanticCoefficientCodec HonestPolynomialCodec
open AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.typeDecidableEq

abbrev B := ConcretePackBasis.basis

/-- The intended values, still to be realized at the actual transcript addresses. -/
def challenges (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) : Fin 25 → WideExact := fun i =>
  if i.val = 0 then lam else if i.val = 1 then chi
  else if h : 3 ≤ i.val ∧ i.val < 13 then zc ⟨i.val-3, by omega⟩
  else if h : 15 ≤ i.val then (alpha ⟨i.val-15, by omega⟩).val else 0

theorem selected_challenges (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) :
    challenges lam chi zc alpha 2 = 0 ∧ challenges lam chi zc alpha 13 = 0 ∧
      challenges lam chi zc alpha 14 = 0 := by
  simp [challenges]

theorem alpha_challenges (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) (j : Fin 10) :
    challenges lam chi zc alpha ⟨15+j.val, by omega⟩ = (alpha j).val := by
  have hj := j.isLt
  simp [challenges, show 15+j.val ≠ 0 by omega, show 15+j.val ≠ 1 by omega,
    show ¬ (3 ≤ 15+j.val ∧ 15+j.val < 13) by omega]

def trace (t : Fin 29 → Fin 1024 → LowWide) : Trace WideExact := fun c r => (t c r).val

def G (pi : Fin 1024 ≃ Fin 1024) (pub : Public WideExact)
    (t : Fin 29 → Fin 1024 → LowWide) (lam chi : WideExact) (zc : Fin 10 → WideExact) :=
  virtualPolyZ (maskClaimsR0 B) pi pub B (trace t) (HonestSelectedSemantic.pre lam chi zc) 0

theorem closed (pi : Fin 1024 ≃ Fin 1024) (pub : Public WideExact)
    (t : Fin 29 → Fin 1024 → LowWide) (lam chi : WideExact) (zc : Fin 10 → WideExact) :
    ∀ v, (∀ i, v i ∈ lowField) → G pi pub t lam chi zc v ∈ lowField := by
  apply HonestMaskSubfield.eta_zero_closed
  · exact RingHom.mem_fieldRange.mpr ⟨_, rfl⟩
  · exact RingHom.mem_fieldRange.mpr ⟨_, rfl⟩
  · intro c r
    exact (low_mem_iff _).mpr (t c r).property

def degree (pi : Fin 1024 ≃ Fin 1024) (pub : Public WideExact)
    (t : Fin 29 → Fin 1024 → LowWide) (lam chi : WideExact) (zc : Fin 10 → WideExact) :
    IndDeg 27 10 (G pi pub t lam chi zc) :=
  HonestSemanticSumcheck.degree B pi pub (trace t) (HonestSelectedSemantic.pre lam chi zc) 0

def payloads (pi : Fin 1024 ≃ Fin 1024) (pub : Public WideExact)
    (t : Fin 29 → Fin 1024 → LowWide) (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) (root : State) : SemanticPrefixCodec.Full :=
  HonestSemanticSerialization.payloads (G pi pub t lam chi zc) (degree pi pub t lam chi zc)
    (closed pi pub t lam chi zc) (fun i => (alpha i).val)
    (fun i => (low_mem_iff _).mpr (alpha i).property) root

theorem claim_is_mask (pi : Fin 1024 ≃ Fin 1024) (pub : Public WideExact)
    (t : Fin 29 → Fin 1024 → LowWide) (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) (root : State) :
    SemanticPayloadView.claimAt14 (payloads pi pub t lam chi zc alpha root) =
      maskTotal (maskClaimsR0 B) pi (trace t) := by
  rw [payloads, HonestSemanticSerialization.payload_claim]
  change bsum 10 (virtualPolyZ (maskClaimsR0 B) pi pub B (trace t)
    (HonestSelectedSemantic.pre lam chi zc) 0) = _
  rw [HonestSemanticSumcheck.honest_initial_sum, zero_mul, add_zero]

/-- Exact sumcheck equations for the polynomials obtained from serialized
payloads, with the protocol mask claim proved rather than assumed. -/
theorem selected_serialized_sumcheck (pi : Fin 1024 ≃ Fin 1024) (pub : Public WideExact)
    (t : Fin 29 → Fin 1024 → LowWide) (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) (root : State) :
    accept 27 10 (G pi pub t lam chi zc) (maskTotal (maskClaimsR0 B) pi (trace t))
      (fun i => polynomial (SemanticPayloadView.coeffAt
        (payloads pi pub t lam chi zc alpha root) i)) (fun i => (alpha i).val) := by
  rw [← claim_is_mask pi pub t lam chi zc alpha root]
  exact HonestSemanticSerialization.serialized_sumcheck _ _ _ _ _ root

/-- Actual compact-section expansion, strict decode, literal reader readback. -/
theorem compact_read (pi : Fin 1024 ≃ Fin 1024) (pub : Public WideExact)
    (t : Fin 29 → Fin 1024 → LowWide) (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → LowWide) (semanticRoot initialRoot : State)
    (a : Fin 116 → LowWide) (b : Fin 29 → LowWide)
    (c1 : LiteralTranscript.C1Word) (c2 : LiteralTranscript.C2Word)
    (ch : Fin 25 → WideExact) (states : Fin 25 → State) :
    HonestCompactReadback.readCompact (algebraMap QM31Exact WideExact)
      (HonestCompactAssembly.storedSemantic (payloads pi pub t lam chi zc alpha semanticRoot) a b)
      initialRoot c1 c2 ch states = some (SemanticPayloadView.pairs
        (fun _ => LiteralSemanticPrefix.c2Pair (algebraMap QM31Exact WideExact) c2)
        (payloads pi pub t lam chi zc alpha semanticRoot) ch) :=
  HonestCompactReadback.honest_compact_rows_read _ _ _ _ _ _ _ _ _

#print axioms selected_challenges
#print axioms alpha_challenges
#print axioms closed
#print axioms degree
#print axioms claim_is_mask
#print axioms selected_serialized_sumcheck
#print axioms compact_read
end AspisRefine.HonestSelectedSerialized
