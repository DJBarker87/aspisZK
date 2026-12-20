import P4.Hybrid

open scoped Classical
noncomputable section
namespace V2.ZK.Hybrid
open PMF

variable {U n a q : ℕ} [NeZero U] {P State View : Type}
  (s : Session U n a q P State View)

theorem guess (i : Fin n) (g : Labels n U → Fin U)
    (blind : ∀ x y : Labels n U, (∀ j, j ≠ i → x j = y j) → g x = g y)
    (E : Labels n U → Prop) (sub : ∀ x, E x → x i = g x) :
    avg (uniformOfFintype (Labels n U)) (fun x => if E x then 1 else 0) ≤ 1 / (U : ℝ) := by
  let e := Equiv.piSplitAt i (fun _ => Fin U)
  let f := fun r => g (e.symm (0,r))
  have h := V2.Sound.sections e (fun r => V2.Sound.event (fun v => v = f r))
    (fun r => (V2.Sound.single_mass (f r)).le)
  have b : V2.Sound.prob (V2.Sound.event E) ≤ 1 / (U : ℚ) := by
    rw [Fintype.card_fin] at h
    apply le_trans _ h
    apply V2.Sound.prob_mono
    intro x hx
    rw [V2.Sound.occurs] at hx ⊢
    rw [V2.Sound.occurs]
    apply (sub x hx).trans
    apply blind
    intro j hj
    simp [e,Equiv.piSplitAt,hj]
  rw [V2.Sound.mass_eq] at b
  have cast := Rat.cast_le (K := ℝ) |>.mpr b
  push_cast at cast
  unfold avg
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum]
  rw [div_eq_inv_mul] at cast
  simpa only [apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_one, Rat.cast_zero] using cast

theorem rare (r : Site n a q) :
    avg (uniformOfFintype (Labels n U)) (fun x => if hit s r x then 1 else 0) ≤
      1 / (U : ℝ) := by
  rcases r with ⟨i,j|(j|j)⟩
  · by_cases h : i = j
    · simp [avg,hit,h]
    exact guess i (fun x => x j) (fun _ _ e => e j (Ne.symm h)) _ (fun _ hx => hx.2)
  · exact guess i (fun _ => (s.prior j).1) (fun _ _ _ => rfl) _ (fun _ hx => hx)
  · by_cases h : s.hide i
    · refine guess i (fun x => query s (showLabels s x) j) ?_ _ (fun _ hx => hx.2)
      intro x y he
      have same : showLabels s x = showLabels s y := by
        funext k
        by_cases hk : k = i
        · subst k; simp [showLabels,h]
        · simp [showLabels,he k hk]
      rw [same]
    · simp [avg,hit,h]

def calls (n a q : ℕ) := n*(n+a+q)
def experiment (f : Labels n U → PMF View) := (uniformOfFintype _).bind f

theorem compare :
    Close (experiment (full s)) (experiment (erased s)) (calls n a q / (U : ℝ)) ∧
    Close (experiment (erased s)) (experiment (programmed s)) (calls n a q / (U : ℝ)) := by
  have card : Fintype.card (Site n a q) = calls n a q := by
    simp [Site,calls,add_assoc]
  rw [← card]
  exact ⟨sites _ _ _ (hit s) (fun x h => (agreement s x h).1) (rare s),
    sites _ _ _ (hit s) (fun x h => (agreement s x h).2) (rare s)⟩

def internal : ℕ := 8*(9*2^21 - 3 + 2*21345 + 2*8250 + 2*3072 + 245 + 64)

theorem count {Q : ℕ} (hn : n ≤ internal) (budget : a + q ≤ Q+1) :
    (calls n a q : ℝ) + calls n a q ≤ cap^2 + 2*cap*(Q+1) := by
  have h : (n : ℝ) ≤ 151520064 := by
    exact_mod_cast hn.trans (show internal ≤ 151520064 by decide)
  have h1 : (n : ℝ) ≤ cap := h.trans (by unfold cap; norm_num)
  have h2 : (n : ℝ)^2 + n^2 ≤ cap^2 := by
    have u := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    unfold cap
    linarith only [u]
  have ext : (a : ℝ) + q ≤ (Q : ℝ)+1 := by exact_mod_cast budget
  have linear := mul_le_mul h1 ext (by positivity) (by unfold cap; positivity)
  unfold calls
  push_cast
  linarith only [h2,linear]

#print axioms guess
#print axioms rare
#print axioms compare
#print axioms count
end V2.ZK.Hybrid
