import AspisHonestSemanticSumcheck

/-! The mask claim is constructed before eta or alpha. Its equality to the
selected evaluator's Boolean sum uses Boolean readback and the coefficient
Libra identity, without enumerating any of the 1024 rows. This file does not
assume or prove the outstanding originalTotal-zero fact. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestMaskIdentity
open R0P R0P.SemSource R0P.Mask R0P.Sumcheck
variable {K : Type} [Field K] {F : Subfield K}

def claim (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024) (t : Trace K) : K :=
  bsumB 10 (fun b =>
    maskValue B (fun c => t (Fin.castLE (by omega) c) (rowOf b))
      (fun c => t ⟨16+c.val, by omega⟩ (rowOf b)) (t 27 (rowOf b)) (ofBool b) +
    libraTail (coeffsOf pi t 28) (ofBool b))

theorem mask_total (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024) (t : Trace K) :
    maskTotal (maskClaimsR0 B) pi t = claim B pi t := by
  unfold maskTotal maskClaimsR0 honestExtra
  simp only [honestClaims_ofBool, dot_libraWeight]
  rfl

/-- The claim depends on committed trace/coefficient data, never eta/alpha. -/
theorem initial_sum (B : PackBasis F) (pi : Fin 1024 ≃ Fin 1024)
    (pub : Public K) (t : Trace K) (pre : Fin 14 → K) (eta : K) :
    bsum 10 (virtualPolyZ (maskClaimsR0 B) pi pub B t pre eta) =
      claim B pi t + eta * originalTotal pub B t pre := by
  rw [HonestSemanticSumcheck.honest_initial_sum, mask_total]

#print axioms mask_total
#print axioms initial_sum
end AspisRefine.HonestMaskIdentity
