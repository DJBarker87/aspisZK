import Priv.P10.Circle

noncomputable section
namespace V2.ZK.Concrete.Fibre
open Sound Sound.RO Honest.Trial MvPolynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
variable (e : Fin orderF ≃ F)

abbrev Inputs := Pool ⊕ (Fin 18 → F)

def good : Inputs → Prop := Sum.elim (circleOK e) (fun _ => True)
def draw : Inputs → Fin 18 → F := Sum.elim (Sampling.draw e) id

def artificial (x : Fin 18 → F) : Points where
  x i := x ⟨i.val+3,by omega⟩
  t i := x ⟨i.val,by omega⟩
  node := fixedNodes
  kappa := x 13
  alpha := algebraMap F G (x 14) + AdjoinRoot.root (quadratic F) * algebraMap F G (x 15)
  beta := algebraMap F G (x 16) + AdjoinRoot.root (quadratic F) * algebraMap F G (x 17)
  g _ := 0

def point : Inputs → Points := Sum.elim (fixedPoints e) artificial

def Form (f : Inputs → F) (d : ℕ) :=
  ∃ g : MvPolynomial (Fin 18) F, g.totalDegree ≤ d ∧
    ∀ w, good e w → eval (draw e w) g = f w

variable {e} {a b : ℕ} {f g : Inputs → F}

theorem Form.const (z : F) : Form e (fun _ => z) a :=
  ⟨C z,by rw [totalDegree_C]; omega,fun _ _ => eval_C _⟩

theorem Form.mono (h : Form e f a) (le : a ≤ b) : Form e f b := by
  obtain ⟨p,d,v⟩ := h
  exact ⟨p,d.trans le,v⟩

theorem Form.add (h : Form e f a) (k : Form e g b) :
    Form e (fun x => f x + g x) (max a b) := by
  obtain ⟨p,d,v⟩ := h
  obtain ⟨q,c,t⟩ := k
  exact ⟨p+q,(totalDegree_add _ _).trans (max_le_max d c),
    fun x hx => by simp only [map_add,v x hx,t x hx]⟩

theorem Form.sub (h : Form e f a) (k : Form e g b) :
    Form e (fun x => f x - g x) (max a b) := by
  obtain ⟨p,d,v⟩ := h
  obtain ⟨q,c,t⟩ := k
  exact ⟨p-q,(totalDegree_sub _ _).trans (max_le_max d c),
    fun x hx => by simp only [map_sub,v x hx,t x hx]⟩

theorem Form.mul (h : Form e f a) (k : Form e g b) :
    Form e (fun x => f x * g x) (a+b) := by
  obtain ⟨p,d,v⟩ := h
  obtain ⟨q,c,t⟩ := k
  exact ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add d c),
    fun x hx => by simp only [map_mul,v x hx,t x hx]⟩

theorem Form.pow (h : Form e f a) (j : ℕ) :
    Form e (fun x => f x ^ j) (j*a) := by
  obtain ⟨p,d,v⟩ := h
  exact ⟨p^j,(totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ d),
    fun x hx => by simp only [map_pow,v x hx]⟩

variable {I : Type} [Fintype I] (u : Inputs → I → F)
theorem Form.sum (h : ∀ i, Form e (fun w => u w i) a) :
    Form e (fun w => ∑ i, u w i) a := by
  choose p d v using h
  exact ⟨∑ i, p i,totalDegree_finsetSum_le fun i _ => d i,
    fun x hx => by simp only [map_sum,fun i => v i x hx]⟩

theorem Form.prod (h : ∀ i, Form e (fun w => u w i) a) :
    Form e (fun w => ∏ i, u w i) (Fintype.card I * a) := by
  choose p d v using h
  refine ⟨∏ i, p i,(totalDegree_finsetProd _ _).trans ?_,
    fun x hx => by simp only [map_prod,fun i => v i x hx]⟩
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => d i)

variable (e)
local notation "p" => point e

theorem coordinate (i : Fin 10) : Form e (fun w => (p w).x i) 1 := by
  let k : Fin 18 := ⟨i.val+3,by omega⟩
  refine ⟨X k,by simp,fun w _ => ?_⟩
  cases w with
  | inr => exact eval_X _
  | inl u =>
    change eval (Sampling.draw e u) (X k) = _
    rw [eval_X,Sampling.draw,dif_neg (show ¬k.val < 3 by change ¬i.val+3 < 3; omega)]
    simp only [k,Nat.add_sub_cancel]
    rfl

theorem circleForm (r j : ℕ) (hr : 4 ≤ r) :
    Form e (fun w => Circle.den ((p w).t ⟨(r-4)%3,by omega⟩)^512 * weights (p w) r j) 1024 := by
  let k : Fin 3 := ⟨(r-4)%3,by omega⟩
  let l : Fin 18 := ⟨k.val,by omega⟩
  obtain ⟨g,d,v⟩ := Circle.numerator l j
  refine ⟨g,d,fun w hw => ?_⟩
  have h : draw e w l = (p w).t k := by
    cases w with
    | inr => rfl
    | inl w =>
      have hc : circles e w.1.1 ≠ none := hw
      obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp hc
      change Sampling.draw e w l = (fixedPoints e w).t k
      rw [Sampling.draw,dif_pos (show l.val < 3 from k.isLt)]
      simp only [fixedPoints,atNodes,pointsOf,remaining,ht,Option.map_some,Option.getD_some]
      exact Sampling.agreed e w.1.1 t ht k
  simp only [v,h]
  rw [weights,if_neg (by omega : ¬ r < 3),if_neg (by omega : r ≠ 3)]
  rfl

theorem nodeFixed (w : Inputs) : (p w).node = fixedNodes := by cases w <;> rfl

theorem shiftDegree (r : ℕ) (i : Fin 10) :
    Form e (fun w => shifted (p w) r i) 11 := by
  have x := coordinate e i
  have y : Form e (fun w => ∏ j : Fin 10, if i < j then (p w).x j else 1) 10 := by
    apply Form.prod (a := 1)
    intro j
    split
    · exact coordinate e j
    · exact Form.const 1
  simp only [shifted]
  split
  · exact x.mono (by decide)
  split
  · exact (x.add y).sub (((Form.const (a := 0) 2).mul x).mul y)
  split
  · exact ((Form.const (a := 0) 1).sub x).mono (by decide)
  · exact x.mono (by decide)

theorem smallWeights (r j : ℕ) (hr : r < 4) :
    Form e (fun w => weights (p w) r j) 110 := by
  simp only [weights]
  split
  · apply Form.prod (a := 11)
    intro i
    split
    · exact shiftDegree e _ _
    · exact (Form.const (a := 0) 1).sub (shiftDegree e _ _)
  rename_i ge
  simp only [if_pos (show r = 3 by omega)]
  apply Form.sum
  intro i
  apply Form.sum
  intro h
  split
  · exact ((coordinate e i).pow h.val).mono (by omega)
  · exact Form.const 0

#print axioms coordinate
#print axioms shiftDegree
#print axioms smallWeights
end V2.ZK.Concrete.Fibre
