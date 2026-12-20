import Priv.P9.Predict

noncomputable section
namespace V2.ZK.Honest.Trial.Sampling
open PMF V2.Sound V2.Sound.RO Exchange.Payload
open scoped Classical V2.Sound.Concrete
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false
local notation "a" => V2.Sound.atom

theorem density : base^4 * accepted ≤ Rate.density / base := by
  have hb : 0 < base := (by norm_num : (0:ℚ) < 200).trans_le base_lower
  have v : 1 ≤ a * base^5 := by
    unfold V2.Sound.atom
    have l := Nat.le_ceil ((2:ℚ)^256 / base^5)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    exact (div_le_iff₀ (by positivity)).mp l
  have w := v.trans (mul_le_mul_of_nonneg_right atomCost (pow_pos hb _).le)
  rw [le_div_iff₀ hb,Rate.density]
  calc
    _ = 1 * (accepted * base^5) := by ring
    _ ≤ _ := mul_le_mul (one_le_pow₀ v) (le_self_pow₀ w (by decide))
      (zero_le_one.trans w) (zero_le_one.trans (one_le_pow₀ v))

variable (e : Fin orderF ≃ F)
def loc : Fin 65 ≃ Fin 13 × Fin 5 := (finProdFinEquiv (m := 13) (n := 5)).symm
def groupAt (j : Fin 65) : Fin 18 := Fin.castAdd 5 (loc j).1
def coords (x : Pool) (j : Fin 65) := quinticBasis (draw e x (groupAt j)) (loc j).2

def omitOne (j : Fin 65) := Equiv.piSplitAt (loc j).2 (fun _ => M)

set_option linter.constructorNameAsVariable false in
theorem guessBase (j : Fin 65) (f : Pool → M)
    (blind : ∀ u v, (∀ i > j, coords e u i = coords e v i) → f u = f v) :
    prob (event fun x => f x = coords e x j) ≤ base^4 * accepted := by
  let I := {i : Fin 5 // i ≠ (loc j).2} → M
  let s := quinticBasis.trans (omitOne j)
  let k := groupAt j
  let rest := fun x => (s (draw e x k)).2
  let hit := fun (t : I) (x : Pool) => f x = coords e x j ∧ rest x = t
  let same := fun (x y : Pool) => ∀ l, l ≠ k → draw e x l = draw e y l
  let choose := fun t x => if h : ∃ y, same x y ∧ hit t y then draw e h.choose k else 0
  have stable (t : I) (x y : Pool) (eq : same x y) : choose t x = choose t y := by
    have hs : same x = same y := by
      funext z
      apply propext
      exact ⟨fun b l ne => (eq l ne).symm.trans (b l ne),
        fun b l ne => (eq l ne).trans (b l ne)⟩
    unfold choose
    simp only [hs]
  have good (t : I) (x : Pool) (hx : hit t x) : choose t x = draw e x k := by
    have ok : ∃ y, same x y ∧ hit t y := ⟨x,fun _ _ => rfl,hx⟩
    rw [show choose t x = _ from dif_pos ok]
    obtain ⟨hs,hf,hr⟩ := ok.choose_spec
    have eq : rest ok.choose = rest x := hr.trans hx.2.symm
    have he : f ok.choose = f x := by
      apply blind
      intro i hi
      by_cases h : groupAt i = k
      · have ne : (loc i).2 ≠ (loc j).2 := by
          intro he
          exact hi.ne' (loc.injective (Prod.ext (Fin.ext (congrArg (fun x : Fin 18 => x.val) h)) he))
        rw [coords,coords,h]
        exact congrFun eq ⟨(loc i).2,ne⟩
      · rw [coords,coords,hs _ h]
    apply s.injective
    exact Prod.ext (hf.symm.trans (he.trans hx.1)) eq
  have ht : ∀ q : Fin 5, Fintype.card {i : Fin 5 // i ≠ q} = 4 := by decide
  have cardZ (n : ℕ) [NeZero n] : Fintype.card (ZMod n) = n := ZMod.card n
  have count : (Fintype.card I : ℚ) = base^4 := by
    have hI : Fintype.card I = p ^ 4 := by
      rw [show Fintype.card I = Fintype.card M ^ Fintype.card {i : Fin 5 // i ≠ (loc j).2}
        from Fintype.card_fun, cardZ p, ht (loc j).2]
    rw [hI, Nat.cast_pow, p, Nat.cast_sub (by decide), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rfl
  rw [← count,← Finset.card_univ]
  refine V2.Sound.charge Finset.univ (fun t => event (fun x => choose t x = draw e x k))
    ?_ (fun t _ => whole e k (choose t) (stable t))
  intro x hx
  refine ⟨rest x,Finset.mem_univ _,?_⟩
  rw [occurs] at hx ⊢
  exact good (rest x) x ⟨hx,rfl⟩

theorem predict65 : Predict (uniformOfFintype Pool) (coords e)
    ((Rate.density : ℝ)/(base : ℝ)) := by
  intro j f hf
  rw [← Rat.cast_div]
  exact toReal ((guessBase e j f hf).trans density)

#print axioms density
#print axioms guessBase
#print axioms predict65
end V2.ZK.Honest.Trial.Sampling
