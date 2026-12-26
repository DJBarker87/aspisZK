import P8.Mask
import P8.Interp

noncomputable section
namespace V2.Sound.IOP.Payment
open Finset Polynomial
open scoped Classical V2.Sound.Concrete
open V2.ZK.Concrete (inactive)

def helperTerm (t : Trace F) (μ : F) (x : Point) :=
  (μ + μ^2*(1-activeAt x))*(openedAt t x 0 27 + μ^2*openedAt t x 0 28)

theorem helperSum (t : Trace F) (μ : F) :
    ∑ b, helperTerm t μ (bitPoint b) =
    sums t 0*μ + sums t 1*μ^2 + sums t 2*μ^3 + sums t 3*μ^4 := by
  rw [← Equiv.sum_comp bitOrder]
  have e (j : Fin 4) : sums t j = ∑ r : Fin 1024,
      if j.val%2 = 0 ∨ inactive (number (rowOrder r)) then
      t (if j.val < 2 then 27 else 28) (rowOrder r) else 0 :=
    (Equiv.sum_comp rowOrder _).symm
  simp only [e,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  change helperTerm t μ (cubePt r) = _
  rw [helperTerm,here,here,actBit]
  by_cases h : inactive (number (rowOrder r)) <;> norm_num [h] <;> ring

variable (s : Statement) (D : Geometry M F G)
local notation "m" => Record.excluded
local notation "A" => completeAir s D
variable (w : Coins D m) (v : Tuple F)

def rowTerm (s : Statement) (t : Trace F) (z : Challenges F) (θ : F) (y x : Point) :=
  (∏ i, ((1-y i)*(1-x i)+y i*x i)) * (ofFn 33 (atPoint s z x (openedAt t x))).eval θ

theorem rowSum :
    ∑ b, rowTerm s (data D v) (w .copy) (w .theta) (w .equality) (bitPoint b) =
    interp D A m w booleanRows v := by
  let z : Challenges F := w .copy
  let θ : F := w .theta
  let y : Point := w .equality
  rw [interp]
  change ∑ b, rowTerm s (data D v) z θ y (bitPoint b) =
    contract y (table D A m w booleanRows v) 10 (fun _ => false)
  rw [interpolation,← Equiv.sum_comp bitOrder,← Equiv.sum_comp bitOrder
    (fun b => (∏ i, ((1-y i)*(1-bitPoint b i)+y i*bitPoint b i)) *
      table D A m w booleanRows v b)]
  apply sum_congr rfl
  intro r _
  have h := funext (rowIdentity s (data D v) r z)
  change rowTerm _ _ _ _ _ (cubePt r) = _
  rw [rowTerm,h,table,rowPoly,show booleanRows (bitOrder r) = rowOrder r by simp [booleanRows]]
  rfl

theorem helperEval :
    (helperPoly D A m w booleanRows v).eval (show F from w .mu) =
    interp D A m w booleanRows v + ∑ b, helperTerm (data D v) (w .mu) (bitPoint b) := by
  let μ : F := w .mu
  change (helperPoly D A m w booleanRows v).eval μ =
    interp D A m w booleanRows v + ∑ b, helperTerm (data D v) μ (bitPoint b)
  rw [helperSum]
  simp [helperPoly,ofFn_eq_sum_monomial,eval_monomial,Fin.sum_univ_succ,completeAir]
  ring

theorem booleanTotal :
    ∑ b, summand s (data D v) (w .copy) (w .theta) (w .equality)
      (w .mu) (w .eta) (bitPoint b) = trueTotal D A m w booleanRows v := by
  let z : Challenges F := w .copy
  let θ : F := w .theta
  let y : Point := w .equality
  let μ : F := w .mu
  let η : F := w .eta
  change ∑ b, (openedAt (data D v) (bitPoint b) 3 29 + η *
    (rowTerm s (data D v) z θ y (bitPoint b) +
     helperTerm (data D v) μ (bitPoint b))) = _
  rw [sum_add_distrib,maskSum,← mul_sum,sum_add_distrib,rowSum,trueTotal,helperEval,mul_comm]
  rfl

#print axioms helperSum
#print axioms rowSum
#print axioms helperEval
#print axioms booleanTotal
end V2.Sound.IOP.Payment
