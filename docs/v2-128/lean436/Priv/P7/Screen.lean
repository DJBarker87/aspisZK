import Priv.P7.Chain

noncomputable section
namespace V2.ZK.Honest
open MvPolynomial
open scoped Classical

variable {A K : Type} [Fintype A] [Field K] {p : PMF A}
  {n d : ℕ} {a : ℝ}

def Predict (p : PMF A) (x : A → Fin n → K) (a : ℝ) :=
  ∀ j (g : A → K), (∀ u v, (∀ i > j, x u i = x v i) → g u = g v) →
    chance p (fun i => g i = x i j) ≤ a

omit [Field K] in
theorem later {x : A → Fin (n+1) → K} (hx : Predict p x a) :
    Predict p (Fin.tail ∘ x) a := by
  intro j g hg
  exact hx j.succ g fun u v eq => hg u v fun i hi => eq i.succ (Fin.succ_lt_succ_iff.mpr hi)

/-- Store the fibre of the observed tuple. The type of the saved
information stays the same for different fields and different lengths. -/
def fibre (y : A → Fin n → K) (u v : A) := y v = y u

def recoverPoint (y : A → Fin n → K) (e : A → Prop) :=
  if h : ∃ i, e i then y h.choose else 0

theorem saved (y : A → Fin n → K) (u : A) :
    recoverPoint y (fibre y u) = y u := by
  rw [recoverPoint,dif_pos (show ∃ i, fibre y u i from ⟨u,rfl⟩)]
  exact Classical.choose_spec (show ∃ i, fibre y u i from ⟨u,rfl⟩)

theorem construct {x : A → Fin n → K} (hx : Predict p x a)
    (f : MvPolynomial (Fin n) K) (hf : f ≠ 0) (hd : f.totalDegree ≤ d) :
    ∃ s : Screen p K (A → Prop) n d a, ∃ c : Chain s,
      ∀ i, c.state (Fin.last n) i = eval (x i) f := by
  induction n generalizing d with
  | zero =>
    let s : Screen p K (A → Prop) 0 d a :=
      ⟨Fin.elim0,by simp,Fin.elim0,Fin.elim0,Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    refine ⟨s,⟨fun _ i => eval (x i) f,?_,Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩,
      fun _ => rfl⟩
    intro i
    have hi : Function.Injective (aeval (x i) : MvPolynomial (Fin 0) K →ₐ[K] K) :=
      aeval_injective_iff_of_isEmpty.mpr (fun _ _ h => h)
    simpa only [aeval_eq_eval,map_zero] using hi.ne hf
  | succ n ih =>
    let q := finSuccEquiv K n f
    let r := q.natDegree
    have nz : q.coeff r ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
      ((map_ne_zero_iff _ (finSuccEquiv K n).injective).mpr hf)
    have deg := totalDegree_coeff_finSuccEquiv_add_le f r nz
    let y := Fin.tail ∘ x
    obtain ⟨s,c,last⟩ := ih (later hx) (q.coeff r) nz le_rfl
    have fresh (g : (A → Prop) → K) :
        chance p (fun i => g (fibre y i) = x i 0) ≤ a := by
      apply hx 0 (g ∘ fibre y)
      intro u v e
      have same : y u = y v := funext fun j => e j.succ (Fin.succ_pos j)
      apply congrArg g
      funext w; unfold fibre; rw [same]
    let test := fun z => q.map (eval (recoverPoint y z))
    obtain ⟨t,b,endEq⟩ := appendTest s c (fibre y) (fun i => x i 0) test r
      (fun _ => Polynomial.natDegree_map_le) (deg.trans hd) fresh (by
        intro i; unfold test; rw [Polynomial.coeff_map,saved,last])
    refine ⟨t,b,fun i => ?_⟩
    rw [endEq]; unfold test; rw [saved]
    exact specialise f (x i)

#print axioms later
#print axioms saved
#print axioms construct
end V2.ZK.Honest
