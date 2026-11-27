import AspisHonestPolynomialCodec
import AspisHonestCompactReadback

/-! Forward serialization of the correct Boolean sum and all ten round
polynomials. Function degree and subfield closure are generic mathematical
helper domains, not semantic checks. No acceptance premise is used.
Instantiation with the selected semantic function is a separate obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSemanticSerialization
open AspisR1 AspisWideTower Polynomial R0P.Sumcheck
open SemanticRecordCodec SemanticCoefficientCodec HonestPolynomialCodec
open AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable

variable (G : (Fin 10 → WideExact) → WideExact) (hd : IndDeg 27 10 G)
    (closed : ∀ v, (∀ i, v i ∈ lowField) → G v ∈ lowField)
    (alpha : Fin 10 → WideExact) (ha : ∀ i, alpha i ∈ lowField)

def claim : LowWide := ⟨bsum 10 G,
  (low_mem_iff _).mp (HonestCoefficientDescent.bsum_mem lowField 10 G closed)⟩

def payloads (root : State) : SemanticPrefixCodec.Full := fun i =>
  if h2 : i.val = 2 then ⟨.c2Root root, h2⟩
  else if h14 : i.val = 14 then ⟨.maskSum (claim G closed), h14⟩
  else if hpoly : 15 ≤ i.val then
    ⟨.polynomial (honestCoefficients 10 G hd closed alpha ha ⟨i.val-15, by omega⟩), hpoly⟩
  else ⟨.empty, by change i.val < 2 ∨ (3 ≤ i.val ∧ i.val < 14); omega⟩

theorem payload_claim (root : State) :
    SemanticPayloadView.claimAt14 (payloads G hd closed alpha ha root) = bsum 10 G := by
  simp [SemanticPayloadView.claimAt14, SemanticPayloadView.claimPayloadAt14, payloads, claim]

theorem payload_coeff (root : State) (i : Fin 10) :
    SemanticPayloadView.coeffAt (payloads G hd closed alpha ha root) i =
      honestCoefficients 10 G hd closed alpha ha i := by
  have hi := i.isLt
  simp [SemanticPayloadView.coeffAt, payloads, show 15+i.val ≠ 2 by omega,
    show 15+i.val ≠ 14 by omega]

theorem polynomials_read (root : State)
    (recover : State → SemanticPayloadView.InitialWord × SemanticPayloadView.InitialWord)
    (ch : Fin 25 → WideExact) :
    R0P.Mask.semPolysZ (SemanticPayloadView.rounds recover
      (payloads G hd closed alpha ha root) ch) =
      some (HonestSumcheck.polys 27 10 G hd alpha) := by
  rw [SemanticPayloadView.semPolysZ_rounds]
  congr 1
  funext i
  rw [payload_coeff, honest_polynomial]

/-- The parsed polynomial view satisfies the forward sumcheck equations
for the correct sum, not for an assumed protocol claim. -/
theorem serialized_sumcheck (root : State) :
    accept 27 10 G (SemanticPayloadView.claimAt14 (payloads G hd closed alpha ha root))
      (fun i => polynomial (SemanticPayloadView.coeffAt
        (payloads G hd closed alpha ha root) i)) alpha := by
  rw [payload_claim]
  have he : (fun i => polynomial (SemanticPayloadView.coeffAt
      (payloads G hd closed alpha ha root) i)) = HonestSumcheck.polys 27 10 G hd alpha := by
    funext i
    rw [payload_coeff, honest_polynomial]
  rw [he]
  exact HonestSumcheck.honest_accept 27 10 G hd alpha

#print axioms payload_claim
#print axioms payload_coeff
#print axioms polynomials_read
#print axioms serialized_sumcheck
end AspisRefine.HonestSemanticSerialization
