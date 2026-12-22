import Args12

namespace V2.Prover12.Num
open V2.Sound V2.ProverRefine4
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 4096

def stereoCheck (t x y : FNat) :=
  let sq := fMul t t
  let d := fAdd fOne sq
  fMul x d = fSub fOne sq ∧ fMul y d = fAdd t t

theorem stereo {t x y : FNat} (h : stereoCheck t x y) :
    (evalF x,evalF y) = ((1-evalF t^2)/(1+evalF t^2),2*evalF t/(1+evalF t^2)) := by
  have d : 1 + evalF t ^ 2 ≠ 0 := by rw [add_comm]; exact f_sq_add_one_ne_zero _
  have e := congrArg evalF h.1
  have f := congrArg evalF h.2
  simp only [evalF_fMul,evalF_fAdd,evalF_fSub,oneF,← pow_two] at e f
  apply Prod.ext
  · exact (eq_div_iff d).mpr e
  · rw [two_mul]
    exact (eq_div_iff d).mpr f

theorem circle (i : Fin 3) :
    let t := evalF (parameters i)
    coords fixed.b i = ((1-t^2)/(1+t^2),2*t/(1+t^2)) := by
  have checks : ∀ k : Fin 3, stereoCheck (parameters k) (fixed.b k).1 (fixed.b k).2 := by
    unfold stereoCheck
    decide +kernel
  exact stereo (checks i)

#print axioms circle
end
end V2.Prover12.Num
