import Priv.P9.Lines
import Priv.P9.Minors

noncomputable section
namespace V2.ZK.Honest.Trial.Lines
open PMF V2.Sound V2.Sound.RO MvPolynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
local notation "μ" => uniformOfFintype Pool

theorem rootCost {A K : Type} [Fintype A] [Field K] {p : PMF A}
    {n d : ℕ} {a : ℝ} {x : A → Fin n → K} (hx : Predict p x a)
    (ha : 0 ≤ a) (f : MvPolynomial (Fin n) K) (hf : f ≠ 0) (hd : f.totalDegree ≤ d) :
    chance p (fun i => eval (x i) f = 0) ≤ d*a := by
  obtain ⟨s,c,t⟩ := construct hx f hf hd
  have h := c.bound ha
  have z := subdivide p (bad := fun i => eval (x i) f = 0)
    (fun i (e : eval (x i) f = 0) => Or.inl (show Chain.fails s i by
      by_contra hn
      exact c.survives i (mt (c.firstRoot i).mpr hn) (Fin.last n) ((t i).trans e)))
    h (show chance p (fun _ => False) ≤ 0 by simp [chance,avg])
  rwa [add_zero] at z

theorem rational {A : Type} [Fintype A] [Nonempty A] {P : A → Prop} {c : ℚ}
    (h : chance (uniformOfFintype A) P ≤ (c : ℝ)) : prob (event P) ≤ c := by
  rw [mass_eq]
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_div,Rat.cast_natCast,div_eq_inv_mul,Rat.cast_sum]
  unfold chance avg at h
  simp only [uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,← Finset.mul_sum] at h
  simpa only [apply_ite (fun q : ℚ => (q : ℝ)),Rat.cast_one,Rat.cast_zero] using h

abbrev Other := Triple × Draws 22
def apart : Pool ≃ ScanWords × Other :=
  ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)
def values (v : ScanWords) := Domain.node ∘ pick 64 21 ∅ v

theorem fixed (f : MvPolynomial (Fin 21) M) (hf : f ≠ 0) (hd : f.totalDegree ≤ 128520) :
    prob (event fun v => eval (values v) f = 0) ≤ Rate.line := by
  let P := fun v : ScanWords => eval (values v) f = 0
  rw [← fst (Y := Other) P,← transport apart (fun x => P x.1)]
  apply rational
  change chance μ (fun i => eval (nodes i) f = 0) ≤ _
  have h := rootCost predict21 (by norm_num) f hf hd
  unfold Rate.line
  push_cast at h ⊢
  exact h.trans_eq (by ring)

set_option linter.constructorNameAsVariable false in
/-- The line polynomial may depend on all other draws. In particular
the leading degrees need not coincide across the fibres. -/
theorem varying (bad : Pool → Prop)
    (witness : ∀ y : Other, ∃ f : MvPolynomial (Fin 21) M,
      f ≠ 0 ∧ f.totalDegree ≤ 128520 ∧
      ∀ v, bad (apart.symm (v,y)) → eval (values v) f = 0) :
    chance μ bad ≤ (Rate.line : ℝ) := by
  apply Sampling.toReal
  let D := fun y => event fun v => bad (apart.symm (v,y))
  have h (y) : prob (D y) ≤ Rate.line := by
    obtain ⟨f,hf,hd,e⟩ := witness y
    apply le_trans _ (fixed f hf hd)
    apply prob_mono
    intro v hv
    unfold D at hv
    rw [occurs] at hv ⊢
    exact e v hv
  apply le_trans _ (V2.Sound.sections apart D h)
  apply prob_mono
  intro x hx
  unfold D
  rw [occurs,occurs,Prod.mk.eta,Equiv.symm_apply_apply]
  rwa [occurs] at hx

#print axioms rootCost
#print axioms fixed
#print axioms varying
end V2.ZK.Honest.Trial.Lines
