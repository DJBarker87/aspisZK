import Priv.P12.Semantic

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.IOP Sound.IOP.Payment Polynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

variable (p : Concrete.Points) {f : Point → F} (hf : Individual f)
local notation "r" => (p.x)
local notation "z" => coefficients r f

theorem polynomial (i : Fin 10) (t : F) :
    (partialPoly hf i (prefixAt i r)).val.eval t = (partialPoly hf i (prefixAt i r)).val.coeff 0 + positive (z) i t := by
  have lt : (partialPoly hf i (prefixAt i r)).val.natDegree < 28 := Nat.lt_succ_of_le (partialPoly hf i _).property
  rw [eval_eq_sum_range' lt,Finset.sum_range_succ',pow_zero,mul_one,add_comm,
    positive,← Fin.sum_univ_eq_sum_range]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [recovers _ hf]
  have eq : roundAt ⟨27*i.val+j.val,by omega⟩ = i := by
    apply Fin.ext; simp only [roundAt]; omega
  simp only [eq,show (27*i.val+j.val)%27 = j.val by omega]

theorem recoverRounds (i : Fin 10) :
    backward p (z) (f r) 10 = ∑ b, f (bitPoint b) ∧
    constantAt p (z) (f r) i = (partialPoly hf i (prefixAt i r)).val.coeff 0 := by
  let run := fun k => remainingSum f k r
  have h := partialChain hf r
  have finish : run 10 = f r := by
    have eq := h.last
    rw [partialEval,Function.update_eq_self] at eq
    exact eq
  have start : run 0 = ∑ b, f (bitPoint b) := by
    have eq := h.first
    rw [IOP.boundary,partialEval,partialEval,sumBoundary] at eq
    exact eq
  have step (j : Fin 10) : run (j.val+1) = (partialPoly hf j (prefixAt j r)).val.coeff 0 + positive (z) j (r j) := by
    rw [← polynomial p hf,partialEval,Function.update_eq_self]
  have before (j : Fin 10) : run j.val = 2*(partialPoly hf j (prefixAt j r)).val.coeff 0 + positive (z) j 1 := by
    unfold run
    rw [← sumBoundary j,← partialEval hf,← partialEval hf,polynomial p hf j 1,
      ← Polynomial.coeff_zero_eq_eval_zero,two_mul,add_assoc]
  rw [← start]
  exact semanticExact p _ _ (fun j => (partialPoly hf j (prefixAt j r)).val.coeff 0) run finish step before i

#print axioms polynomial
#print axioms recoverRounds
end V2.ZK.Campaign.Seeded.Online.Wire
