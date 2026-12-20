import Priv.P9.Folds

noncomputable section
namespace V2.ZK.Concrete.Dependence
open Sound Finset LinearMap Module
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

variable (p : Points)

/-- Retain three nonconstant channels at each query, all 64 final entries,
the eight weights, six coefficients of C and five of E. -/
def keep (k : ℕ) :=
  if k < 8 then k
  else if k < 71 then 8+4*((k-8)/3)+(k-8)%3+1
  else if k < 135 then 92+(k-71)
  else if k < 198 then 156+4*((k-135)/3)+(k-135)%3+1
  else if k < 204 then C (if k < 202 then k-198 else k-197)
  else if k < 208 then E (if k < 206 then k-202 else k-201)
  else E (if p.beta = 0 then 1 else 0)

def project : U p →ₗ[G] (Fin 209 → G) :=
  LinearMap.pi fun k => (read (keep p k.val)).domRestrict (U p)

variable {p} {y : U p} (h : project p y = 0)
include h

theorem kept (k : ℕ) (hk : k < 209) : read (keep p k) y.val = 0 :=
  congrFun h ⟨k,hk⟩

theorem fixed (n : ℕ) (hn : n < 8 ∨ 92 ≤ n ∧ n < 156) : read n y.val = 0 := by
  rcases hn with h₀|h₁
  · simpa only [keep,if_pos h₀] using kept h n (by omega)
  · have eq : keep p (71+(n-92)) = n := by unfold keep; split_ifs <;> omega
    rw [← eq]; exact kept h _ (by omega)

theorem nonconstant (q : Fin 21) (s : ℕ) (lo : 0 < s) (hi : s < 4) :
    read (orig q s) y.val = 0 ∧ read (chan q s) y.val = 0 := by
  have eq₁ : keep p (8+3*q.val+(s-1)) = orig q s := by
    unfold keep orig
    rw [if_neg (by omega),if_pos (by omega)]
    omega
  have eq₂ : keep p (135+3*q.val+(s-1)) = chan q s := by
    unfold keep chan
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    omega
  rw [← eq₁,← eq₂]
  exact ⟨kept h _ (by omega),kept h _ (by omega)⟩

omit h in
theorem concentrated {n : ℕ} {f : ℕ → G} {r : ℕ → ℕ} {z : Y} (a : ℕ) (ha : a < n)
    (hz : ∀ i < n, i ≠ a → read (r i) z = 0) :
    dot n f r z = f a * read (r a) z := by
  rw [applyDot,sum_eq_single_of_mem a (mem_range.mpr ha)]
  intro i hi ne
  rw [hz i (mem_range.mp hi) ne,mul_zero]

omit h in
theorem zeroDot (n : ℕ) (f : ℕ → G) (r : ℕ → ℕ) (hz : ∀ i < n, read (r i) y.val = 0) :
    dot n f r y.val = 0 := by
  rw [applyDot]
  exact sum_eq_zero fun i hi => by rw [hz i (mem_range.mp hi),mul_zero]

theorem channels (q : Fin 21) (s : ℕ) (hs : s < 4) :
    read (orig q s) y.val = 0 ∧ read (chan q s) y.val = 0 := by
  by_cases h₀ : s = 0
  · subst s
    have b := secondLine p q y
    rw [zeroDot (y := y) 64 _ msg (fun i hi => fixed h _ (.inr (by unfold msg; omega))),
        concentrated 0 (by decide) (fun i hi ne => (nonconstant h q i (by omega) hi).2),
        pow_zero,one_mul] at b
    have a := firstLine p q y
    rw [concentrated 0 (by decide) (fun i hi ne => (nonconstant h q i (by omega) hi).1),
        pow_zero,one_mul,zeroDot (y := y) _ _ _ (by
          intro i hi
          by_cases he : i = 0
          · subst i; exact b
          · exact (nonconstant h q i (by omega) hi).2)] at a
    exact ⟨a,b⟩
  exact nonconstant h _ _ (by omega) hs

theorem firstZero (d : ℕ) (hd : d < 7) :
    read (C d) y.val = 0 := by
  have others (i : ℕ) (hi : i < 7) (ne : i ≠ 4) : read (C i) y.val = 0 := by
    let k := if i < 4 then 198+i else 197+i
    have eq : keep p k = C i := by
      unfold keep
      have range : 198 ≤ k ∧ k < 204 := by unfold k; split <;> omega
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega)]
      apply congrArg C
      unfold k; split_ifs <;> omega
    rw [← eq]; apply kept h; unfold k; split <;> omega
  by_cases he : d = 4
  · subst d
    have eq := firstBoundary p y
    rw [others 0 (by decide) (by decide),zero_add,
      zeroDot (y := y) 8 _ _root_.id (fun i hi => fixed h _ (.inl hi)),zero_div] at eq
    exact eq
  exact others _ hd he

omit h in
theorem twoFree (b x y z : G) (hx : x+z = 0) (ev : x+b*y+b^4*z = 0)
    (saved : (if b = 0 then y else x) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  by_cases e : b = 0
  · subst b
    simp only [zero_mul,add_zero,zero_pow (by decide : 4 ≠ 0)] at ev
    exact ⟨ev,by simpa using saved,by rw [ev,zero_add] at hx; exact hx⟩
  rw [if_neg e] at saved
  rw [saved,zero_add] at hx
  rw [saved,hx,mul_zero,zero_add,add_zero] at ev
  exact ⟨saved,(mul_eq_zero.mp ev).resolve_left e,hx⟩

theorem secondZero (d : ℕ) (hd : d < 7) :
    read (E d) y.val = 0 := by
  have b := secondBoundary p y
  rw [zeroDot (y := y) _ _ _ (firstZero h),zero_div] at b
  have f := finalEvaluation p y
  rw [zeroDot (y := y) 64 _ msg (fun i hi => fixed h _ (.inr (by unfold msg; omega)))] at f
  have e2 : read (E 2) y.val = 0 := kept h 204 (by decide)
  have e3 : read (E 3) y.val = 0 := kept h 205 (by decide)
  have e5 : read (E 5) y.val = 0 := kept h 206 (by decide)
  have e6 : read (E 6) y.val = 0 := kept h 207 (by decide)
  simp only [applyDot,sum_range_succ,sum_range_zero,zero_add,pow_zero,one_mul,pow_one,
    e2,e3,e5,e6,mul_zero,add_zero] at f
  have s : (if p.beta = 0 then read (E 1) y.val else read (E 0) y.val) = 0 := by
    have t := kept h 208 (by decide)
    change read (E (if p.beta = 0 then 1 else 0)) y.val = 0 at t
    split_ifs at t ⊢ <;> assumption
  obtain ⟨e0,e1,e4⟩ := twoFree _ _ _ _ b f s
  interval_cases d <;> assumption

end V2.ZK.Concrete.Dependence
