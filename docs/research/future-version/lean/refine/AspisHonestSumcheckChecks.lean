import AspisHonestPlacedSerialization

/-! Recover the model's flat boundary/chain/terminal equations from recursive
sumcheck acceptance, by dimension induction. Concrete use constructs acceptance
from the honest serialized polynomials; no check is assumed there. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSumcheckChecks
open R0P R0P.Sumcheck Polynomial
variable {K : Type} [Field K]

theorem degrees (d n : Nat) (G : (Fin n → K) → K) (claim : K)
    (polys : Fin n → K[X]) (alpha : Fin n → K)
    (h : accept d n G claim polys alpha) : ∀ i, (polys i).natDegree ≤ d := by
  induction n generalizing claim with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    intro i
    refine Fin.cases h.1 (fun j => ?_) i
    exact ih _ _ _ _ h.2.2 j

theorem chain (d n : Nat) (G : (Fin (n+2) → K) → K) (claim : K)
    (polys : Fin (n+2) → K[X]) (alpha : Fin (n+2) → K)
    (h : accept d (n+2) G claim polys alpha) :
    ∀ j : Fin (n+1), (polys j.succ).eval 0 + (polys j.succ).eval 1 =
      (polys j.castSucc).eval (alpha j.castSucc) := by
  induction n generalizing claim with
  | zero =>
    intro j
    fin_cases j
    exact h.2.2.2.1
  | succ n ih =>
    intro j
    refine Fin.cases h.2.2.2.1 (fun i => ?_) j
    simpa only [Fin.tail, Fin.succ_castSucc] using ih _ _ _ _ h.2.2 i

theorem terminal (d n : Nat) (G : (Fin (n+1) → K) → K) (claim : K)
    (polys : Fin (n+1) → K[X]) (alpha : Fin (n+1) → K)
    (h : accept d (n+1) G claim polys alpha) :
    (polys (Fin.last n)).eval (alpha (Fin.last n)) = G alpha := by
  induction n generalizing claim with
  | zero =>
    have he : Fin.cons (alpha 0) (fun i : Fin 0 => i.elim0) = alpha := by
      funext i; fin_cases i; rfl
    exact h.2.2.symm.trans (congrArg G he)
  | succ n ih =>
    have ht := ih _ _ _ _ h.2.2
    simpa only [Fin.tail, Fin.succ_last, Fin.cons_self_tail] using ht

theorem virtual_terminal (maskClaims : (Fin 29 → K) → (Fin 29 → K) → (Fin 10 → K) → K)
    (pi : Fin 1024 ≃ Fin 1024) (pub : Public K) {F : Subfield K} (B : PackBasis F)
    (t : Trace K) (pre : Fin 14 → K) (eta : K) (alpha : Fin 10 → K) :
    Mask.virtualPolyZ maskClaims pi pub B t pre eta alpha =
      Mask.terminalZ maskClaims pub (pre 0) (pre 1) (pre 2) (pre 13) eta
        (SemSource.preZc pre) B (SemSource.honestClaims t alpha) (Mask.honestExtra pi t alpha) alpha := by
  unfold Mask.virtualPolyZ Mask.terminalZ SemSource.virtualPoly
  rfl

theorem checks (maskClaims : (Fin 29 → K) → (Fin 29 → K) → (Fin 10 → K) → K)
    (pi : Fin 1024 ≃ Fin 1024) (pub : Public K) {F : Subfield K} (B : PackBasis F)
    (t : Trace K) (pre : Fin 14 → K) (eta claim : K) (alpha : Fin 10 → K)
    (polys : Fin 10 → K[X])
    (h : accept 27 10 (Mask.virtualPolyZ maskClaims pi pub B t pre eta) claim polys alpha) :
    Mask.sumcheckChecksZ maskClaims pub B pre eta claim alpha polys
      (SemSource.honestClaims t alpha) (Mask.honestExtra pi t alpha) := by
  refine ⟨degrees 27 10 _ _ _ _ h, h.2.1, chain 27 8 _ _ _ _ h, ?_⟩
  have ht := terminal 27 9 (Mask.virtualPolyZ maskClaims pi pub B t pre eta) claim polys alpha h
  exact ht.trans (virtual_terminal maskClaims pi pub B t pre eta alpha)

open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
open SemanticCoefficientCodec

/-- All four actual semantic sumcheck checks for the placed data and decoded
coefficient payloads. The only parameters are construction data. -/
theorem placed_checks (d : HonestSpend.Data) (pi : Fin 1024 ≃ Fin 1024)
    (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (alpha : Fin 10 → SemanticCoefficientCodec.LowWide)
    (root : AspisV8R19.SourceDuplexStep.State) :
    Mask.sumcheckChecksZ (Mask.maskClaimsR0 HonestSelectedSerialized.B)
      (HonestPlacedSerialization.pub d) HonestSelectedSerialized.B
      (HonestSelectedSemantic.pre lam chi zc) 0
      (Mask.maskTotal (Mask.maskClaimsR0 HonestSelectedSerialized.B) pi
        (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d)))
      (fun i => (alpha i).val)
      (fun i => polynomial (SemanticPayloadView.coeffAt
        (HonestPlacedSerialization.payloads d pi lam chi zc alpha root) i))
      (SemSource.honestClaims (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
        (fun i => (alpha i).val))
      (Mask.honestExtra pi (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
        (fun i => (alpha i).val)) := by
  have h := HonestPlacedSerialization.serialized_sumcheck d pi lam chi zc alpha root
  exact checks (Mask.maskClaimsR0 HonestSelectedSerialized.B) pi
    (HonestPlacedSerialization.pub d) HonestSelectedSerialized.B
    (HonestSelectedSerialized.trace (HonestPlacedSerialization.cells d))
    (HonestSelectedSemantic.pre lam chi zc) 0 _ (fun i => (alpha i).val) _ h

#print axioms degrees
#print axioms chain
#print axioms terminal
#print axioms virtual_terminal
#print axioms checks
#print axioms placed_checks
end AspisRefine.HonestSumcheckChecks
