import Priv.P12.Quintic
import Priv.P12.Folds
import Priv.P11.Minors

noncomputable section
namespace V2.ZK.Packed.Eval.Five
open Sound Concrete Concrete.Fibre Honest.Trial
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
local notation "ι" => algebraMap M F
local notation "p" => Base.sample Packed.vector

def param (i : ℕ) : Q :=
  (x (5*i),x (5*i+1),x (5*i+2),x (5*i+3),x (5*i+4))

theorem field (i : Fin 18) (lt : i.val < 13) :
    Base.vector Packed.vector i = inj (param i) := by
  rw [expansion]
  simp only [Base.vector,Base.variableAt,dif_pos lt,map_sum,map_mul,MvPolynomial.eval_X,
    MvPolynomial.eval_C,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro k _
  have eq : (Sampling.loc.symm (⟨i.val,lt⟩,k)).val = 5*i.val+k.val := by
    simp [Sampling.loc,finProdFinEquiv]; omega
  unfold Packed.vector
  rw [eq]
  fin_cases k <;> simp [param,digitAt,x]

theorem xx (i : Fin 10) : (p).x i = inj (param (i.val+3)) :=
  field ⟨i.val+3,by omega⟩ (by simp; omega)

theorem tt (i : Fin 3) : (p).t i = inj (param i) :=
  field ⟨i.val,by omega⟩ (by simp; omega)

def prodQ (f : ℕ → Q) : ℕ → Q
  | 0 => one
  | n+1 => mul (prodQ f n) (f n)

theorem prod_eq (f : ℕ → Q) (n : ℕ) :
    inj (prodQ f n) = ∏ i ∈ Finset.range n, inj (f i) := by
  induction n with
  | zero => rw [prodQ,unit,Finset.range_zero,Finset.prod_empty]
  | succ n ih => rw [prodQ,times,ih,Finset.prod_range_succ]

def earlyAt (r i : ℕ) :=
  let u := param (i+3)
  let v := prodQ (fun k => if i < k then param (k+3) else one) 10
  if r = 0 then u else if r = 1 then u+v-(mul u v + mul u v)
  else if i = 6 ∨ i = 7 then one-u else u

def earlyQ (r j : ℕ) :=
  prodQ (fun k => if (Concrete.row j).testBit (9-k) then earlyAt r k else one-earlyAt r k) 10

theorem earlyAt_eq (r : ℕ) (i : Fin 10) : shifted p r i = inj (earlyAt r i) := by
  simp only [shifted,earlyAt,xx,apply_ite inj,plus,minus,unit,times,prod_eq,
    ← Fin.prod_univ_eq_prod_range,Fin.lt_def,two_mul,add_mul]

theorem earlyQ_eq (r j : ℕ) (hr : r < 3) : weights p r j = inj (earlyQ r j) := by
  simp only [weights,if_pos hr,earlyQ,prod_eq,← Fin.prod_univ_eq_prod_range,
    earlyAt_eq,apply_ite inj,minus,unit]

def maskQ (j : ℕ) : Q :=
  if j < 1024 ∧ selected j then
    prodQ (fun _ => param (((if j < 320 then j-64 else j-704)/32)+3)) (j%16 + 14*(j/16%2))
  else 0

theorem maskQ_eq (j : ℕ) : weights p 3 j = inj (maskQ j) := by
  change W p 4 j = _
  unfold maskQ
  split
  next hj =>
    simp only [selected,decide_eq_true_eq] at hj
    let u : Fin 10 := ⟨(if j < 320 then j-64 else j-704)/32,by split <;> omega⟩
    let v : Fin 28 := ⟨j%16+14*(j/16%2),by omega⟩
    have eq : j = maskIndex u v := by
      simp only [u,v,maskIndex]
      split_ifs <;> omega
    refine (congrArg (W p 4) eq).trans ((onMask p u v).trans ?_)
    rw [xx,prod_eq,Finset.prod_const,Finset.card_range]
  next hj =>
    have ne (u : Fin 10) (v : Fin 28) : j ≠ maskIndex u v := by
      rintro rfl
      exact hj (position u v).symm
    have iz : inj 0 = 0 := by simp [inj]
    simp only [W,weights,show (4:ℕ) ≠ 0 by decide,show (4:ℕ) < 8 by decide,
      if_false,if_true,show 4-1 = 3 by decide,lt_self_iff_false,ne,Finset.sum_const_zero,iz]

#print axioms field
#print axioms earlyQ_eq
#print axioms maskQ_eq
end V2.ZK.Packed.Eval.Five
