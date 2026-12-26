import Priv.P10.Mask

noncomputable section
namespace V2.ZK.Concrete.Fibre
open Sound Sound.RO Honest.Trial MvPolynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
variable (e : Fin orderF ≃ F)

def GForm (f : Inputs → G) (d : ℕ) :=
  ∃ g : MvPolynomial (Fin 18) G, g.totalDegree ≤ d ∧
    ∀ w, good e w → eval (algebraMap F G ∘ draw e w) g = f w

variable {e} {a b : ℕ} {f g : Inputs → G}

theorem GForm.const (z : G) : GForm e (fun _ => z) a :=
  ⟨C z,by rw [totalDegree_C]; omega,fun _ _ => eval_C _⟩

theorem GForm.mono (h : GForm e f a) (le : a ≤ b) : GForm e f b := by
  obtain ⟨p,d,v⟩ := h
  exact ⟨p,d.trans le,v⟩

theorem GForm.add (h : GForm e f a) (k : GForm e g b) :
    GForm e (fun x => f x + g x) (max a b) := by
  obtain ⟨p,d,v⟩ := h
  obtain ⟨q,c,t⟩ := k
  exact ⟨p+q,(totalDegree_add _ _).trans (max_le_max d c),
    fun x hx => by simp only [map_add,v x hx,t x hx]⟩

theorem GForm.mul (h : GForm e f a) (k : GForm e g b) :
    GForm e (fun x => f x * g x) (a+b) := by
  obtain ⟨p,d,v⟩ := h
  obtain ⟨q,c,t⟩ := k
  exact ⟨p*q,(totalDegree_mul _ _).trans (Nat.add_le_add d c),
    fun x hx => by simp only [map_mul,v x hx,t x hx]⟩

theorem GForm.pow (h : GForm e f a) (j : ℕ) :
    GForm e (fun x => f x ^ j) (j*a) := by
  obtain ⟨p,d,v⟩ := h
  exact ⟨p^j,(totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ d),
    fun x hx => by simp only [map_pow,v x hx]⟩

variable {I : Type} [Fintype I] (u : Inputs → I → G)
theorem GForm.sum (h : ∀ i, GForm e (fun w => u w i) a) :
    GForm e (fun w => ∑ i, u w i) a := by
  choose p d v using h
  exact ⟨∑ i, p i,totalDegree_finsetSum_le fun i _ => d i,
    fun x hx => by simp only [map_sum,fun i => v i x hx]⟩

local notation "ι" => algebraMap F G
theorem liftEval {K E : Type} [Field K] [Field E] (φ : K →+* E)
    (p : MvPolynomial (Fin 18) K) (x : Fin 18 → K) :
    eval (φ ∘ x) (MvPolynomial.map φ p) = φ (eval x p) := by
  rw [eval_map,eval₂_comp]

theorem baseChange {K E A : Type} [Field K] [Field E] (φ : K →+* E)
    (x : A → Fin 18 → K) (ok : A → Prop) (z : A → K)
    (h : ∃ p : MvPolynomial (Fin 18) K, p.totalDegree ≤ a ∧ ∀ w, ok w → eval (x w) p = z w) :
    ∃ p : MvPolynomial (Fin 18) E, p.totalDegree ≤ a ∧ ∀ w, ok w →
      eval (φ ∘ x w) p = φ (z w) := by
  obtain ⟨p,d,t⟩ := h
  refine ⟨MvPolynomial.map φ p,?_,fun w hw => by rw [liftEval,t w hw]⟩
  apply Finset.sup_le
  exact fun i hi => (le_totalDegree (MvPolynomial.support_map_subset φ p hi)).trans d

theorem Form.extend {z : Inputs → F} (h : Form e z a) :
    GForm e (fun x => ι (z x)) a := baseChange ι (draw e) (good e) z h

variable (e)
local notation "p" => point e
def denom (u : Points) := scale u 5 * scale u 6 * scale u 7

theorem denomNZ (u : Points) : denom u ≠ 0 :=
  mul_ne_zero (mul_ne_zero (scaleNZ u 5) (scaleNZ u 6)) (scaleNZ u 7)

theorem scaleForm (k : ℕ) : Form e (fun w => scale (p w) k) 1024 := by
  unfold scale
  split
  · let i : Fin 3 := ⟨(k-1-4)%3,by omega⟩
    have t : Form e (fun w => (p w).t i) 1 := by
      let j : Fin 18 := ⟨i.val,by omega⟩
      refine ⟨X j,by simp,fun w hw => ?_⟩
      rw [eval_X]
      cases w with
      | inr => rfl
      | inl w =>
        have hc : circles e w.1.1 ≠ none := hw
        obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hc
        change Sampling.draw e w j = (fixedPoints e w).t i
        rw [Sampling.draw,dif_pos (show j.val < 3 from i.isLt)]
        simp only [fixedPoints,atNodes,pointsOf,remaining,hz,Option.map_some,Option.getD_some]
        exact Sampling.agreed e w.1.1 z hz i
    exact ((Form.const (a := 0) 1).add (t.pow 2)).pow 512
  · exact Form.const _

theorem uniformW (k j : ℕ) (hk : k < 8) :
    Form e (fun w => denom (p w) * W (p w) k j) 3182 := by
  have a := scaleForm e 5
  have b := scaleForm e 6
  have c := scaleForm e 7
  by_cases h : k < 5
  · apply ((a.mul b).mul c).mul (b := 110)
    simp only [W,if_pos hk]
    split
    · exact Form.const _
    · exact smallWeights e _ _ (by omega)
  have m : Form e (fun w => scale (p w) k * W (p w) k j) 1024 :=
    by simpa only [deg,if_pos hk] using wEntry e ⟨k,by omega⟩ j
  unfold denom
  rcases (show k = 5 ∨ k = 6 ∨ k = 7 by omega) with rfl|rfl|rfl
  · convert ((m.mul b).mul c).mono (by decide : 1024+1024+1024 ≤ 3182) using 1
    funext; ring
  · convert ((a.mul m).mul c).mono (by decide : 1024+1024+1024 ≤ 3182) using 1
    funext; ring
  · convert ((a.mul b).mul m).mono (by decide : 1024+1024+1024 ≤ 3182) using 1
    funext; ring

theorem kappaForm : Form e (fun w => (p w).kappa) 1 := by
  refine ⟨X 13,by simp,fun w _ => ?_⟩
  rw [eval_X]
  cases w <;> rfl

theorem pairForm (j l : Fin 18) :
    GForm e (fun w => ι (draw e w j) + AdjoinRoot.root (quadratic F) * ι (draw e w l)) 1 := by
  have t (i : Fin 18) : Form e (fun w => draw e w i) 1 :=
    ⟨X i,by simp,fun _ _ => eval_X _⟩
  exact (t j).extend.add ((GForm.const (a := 0) _).mul (t l).extend)

theorem alphaForm : GForm e (fun w => (p w).alpha) 1 := by
  convert pairForm e 14 15 using 1
  funext w
  cases w <;> rfl

theorem betaForm : GForm e (fun w => (p w).beta) 1 := by
  convert pairForm e 16 17 using 1
  funext w
  cases w <;> rfl

#print axioms uniformW
#print axioms alphaForm
#print axioms betaForm
end V2.ZK.Concrete.Fibre
