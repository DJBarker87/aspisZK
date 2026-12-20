import P10.Publication

noncomputable section
namespace V2.ZK.Concrete.Fibre.Circle
open Sound MvPolynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

def den (z : F) := 1+z^2
def abscissa (z : F) := (1-z^2)/den z
def next (z : F) := 2*z^2-1

theorem noPole (z : F) : den z ≠ 0 := by
  have h : (quadratic F).natDegree ≠ 1 := by
    rw [quadratic,Polynomial.natDegree_sub_C,Polynomial.natDegree_X_pow]
    decide
  have a := field_tower.1.not_isRoot_of_natDegree_ne_one h (x := z)
  simpa [Polynomial.IsRoot,quadratic_eq,den,add_comm] using a

variable {n : ℕ}
abbrev Input (n : ℕ) := Fin n → F
def Has (f : Input n → F) (d : ℕ) :=
  ∃ g : MvPolynomial (Fin n) F, g.totalDegree ≤ d ∧ ∀ x, eval x g = f x

variable {a b : ℕ} {f g : Input n → F}
theorem Has.const (c : F) : Has (n := n) (fun _ => c) 0 :=
  ⟨C c,by rw [totalDegree_C],fun _ => eval_C _⟩

theorem Has.mono (h : Has f a) (le : a ≤ b) : Has f b := by
  obtain ⟨p,d,e⟩ := h
  exact ⟨p,d.trans le,e⟩

theorem Has.mul (h : Has f a) (k : Has g b) : Has (fun x => f x*g x) (a+b) := by
  obtain ⟨p,d,e⟩ := h
  obtain ⟨q,c,t⟩ := k
  exact ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add d c),fun x => by rw [map_mul,e,t]⟩

theorem Has.sub (h : Has f a) (k : Has g b) : Has (fun x => f x-g x) (max a b) := by
  obtain ⟨p,d,e⟩ := h
  obtain ⟨q,c,t⟩ := k
  exact ⟨p-q,(totalDegree_sub _ _).trans (max_le_max d c),fun x => by rw [map_sub,e,t]⟩

theorem Has.pow (h : Has f a) (m : ℕ) : Has (fun x => f x^m) (a*m) := by
  obtain ⟨p,d,e⟩ := h
  exact ⟨p^m,(totalDegree_pow _ _).trans (by rw [Nat.mul_comm a]; exact Nat.mul_le_mul_left _ d),
    fun x => by rw [map_pow,e]⟩

variable (i : Fin n)
theorem coord : Has (fun x : Input n => x i) 1 := ⟨X i,by simp,fun x => eval_X _⟩

theorem denominator : Has (fun x : Input n => den (x i)) 2 := by
  have h := (coord i).pow 2
  obtain ⟨p,d,e⟩ := h
  exact ⟨1+p,(totalDegree_add _ _).trans (by rw [totalDegree_one]; omega),
    fun x => by rw [map_add,map_one,e]; rfl⟩

theorem iterate (k : ℕ) :
    Has (fun x : Input n => den (x i)^(2^k) * next^[k] (abscissa (x i))) (2*2^k) := by
  induction k with
  | zero =>
    simp only [pow_zero,pow_one,Function.iterate_zero_apply,abscissa,
      mul_div_cancel₀ _ (noPole _)]
    exact (Has.const 1).sub ((coord i).pow 2)
  | succ k ih =>
    have h := ((Has.const 2).mul (ih.pow 2)).sub ((denominator i).pow (2^(k+1)))
    simp only [Function.iterate_succ_apply',next,pow_succ (2:ℕ) k]
    convert h using 1
    · funext x
      rw [pow_succ (2:ℕ) k,pow_mul]
      ring
    · rw [pow_succ]; omega

theorem product (j m : ℕ) :
    Has (fun x : Input n => den (x i)^(2^m-1) * line (abscissa (x i)) j m)
      (2*(2^m-1)) := by
  induction m with
  | zero => simpa [line] using (Has.const (n := n) 1)
  | succ m ih =>
    have step (y : F) : line y j (m+1) =
        line y j m * (if j.testBit m then next^[m] y else 1) := by
      rw [line,Finset.prod_range_succ]; rfl
    have e : 2^(m+1)-1 = 2^m-1+2^m := by
      have : 0 < (2:ℕ)^m := by positivity
      rw [pow_succ]; omega
    simp only [step,e]
    simp only [pow_add,Nat.mul_add,mul_mul_mul_comm (den _ ^ (2^m-1)) (den _ ^ (2^m))]
    apply ih.mul
    split
    · exact iterate i m
    · simp only [mul_one]; exact (denominator i).pow _

theorem numerator (j : ℕ) :
    Has (fun x : Input n => den (x i)^512 * (line (abscissa (x i)) (j/2) 9 *
      (if j%2 = 0 then 1 else 2*x i/den (x i)))) 1024 := by
  have last : Has (fun x : Input n => den (x i) *
      (if j%2 = 0 then 1 else 2*x i/den (x i))) 2 := by
    split
    · simp only [mul_one]; exact denominator i
    · simp only [mul_div_cancel₀ _ (noPole _)]
      exact ((Has.const 2).mul (coord i)).mono (by decide)
  convert (product i (j/2) 9).mul last using 1
  funext x
  rw [show 512 = 2^9-1+1 by decide,pow_succ,mul_mul_mul_comm]
  decide

open Honest.Trial Sound.RO
theorem weight (e : Fin orderF ≃ F) (r j : ℕ) (hr : 4 ≤ r) :
    ∃ g : MvPolynomial (Fin 18) F, g.totalDegree ≤ 1024 ∧
      ∀ w, circleOK e w → eval (Sampling.draw e w) g =
        den ((fixedPoints e w).t ⟨(r-4)%3,by omega⟩)^512 * weights (fixedPoints e w) r j := by
  let k : Fin 3 := ⟨(r-4)%3,by omega⟩
  let l : Fin 18 := ⟨k.val,by omega⟩
  obtain ⟨g,d,v⟩ := numerator l j
  refine ⟨g,d,fun w hw => ?_⟩
  have hc : circles e w.1.1 ≠ none := hw
  obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp hc
  have h : Sampling.draw e w l = (fixedPoints e w).t k := by
    rw [Sampling.draw,dif_pos (show l.val < 3 from k.isLt)]
    simp only [fixedPoints,atNodes,pointsOf,remaining,ht,Option.map_some,Option.getD_some]
    exact Sampling.agreed e w.1.1 t ht k
  simp only [v,h]
  rw [weights,if_neg (by omega : ¬ r < 3),if_neg (by omega : r ≠ 3)]
  rfl

#print axioms weight
#print axioms noPole
#print axioms iterate
#print axioms product
#print axioms numerator
end V2.ZK.Concrete.Fibre.Circle
