import P5.Liveness
import P5.Privacy

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.ZK.Honest
open PMF V2.Sound.RO
local notation "F" => V2.Sound.F
set_option autoImplicit false

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

theorem castAtom : (V2.Sound.atom : ℝ) = atom radix orderF := by
  have ceil (x : ℚ) : ⌈(x : ℝ)⌉₊ = ⌈x⌉₊ := by
    apply le_antisymm
    · rw [Nat.ceil_le]
      exact_mod_cast (Nat.le_ceil x)
    · rw [Nat.ceil_le,← Rat.cast_le (K := ℝ),Rat.cast_natCast]
      exact Nat.le_ceil _
  unfold V2.Sound.atom atom
  rw [← f_size,← ceil,radix,Nat.cast_pow,Nat.cast_ofNat]
  push_cast
  rfl

variable {n : ℕ} (e : Fin orderF ≃ F)
abbrev Draws (n : ℕ) := Fin n → Digest
def value (i : Fin n) (x : Draws n) := reduce e (x i)

theorem predict (i : Fin n) (g : Draws n → F)
    (blind : ∀ x y, (∀ j, j ≠ i → x j = y j) → g x = g y) :
    chance (uniformOfFintype (Draws n)) (fun x => value e i x = g x) ≤
      (V2.Sound.atom : ℝ) := by
  let s := Equiv.piSplitAt i (fun _ => Digest)
  let f := fun r => g (s.symm (0,r))
  have h := V2.Sound.sections s
    (fun r => V2.Sound.event (fun v => reduce e v = f r))
    (fun r => reduction e f_size (f r))
  have b : V2.Sound.prob (V2.Sound.event fun x => value e i x = g x) ≤ V2.Sound.atom := by
    apply le_trans _ h
    apply V2.Sound.prob_mono
    intro x hx
    rw [V2.Sound.occurs] at hx ⊢
    rw [V2.Sound.occurs]
    apply hx.trans
    apply blind
    intro j hj
    simp [s,Equiv.piSplitAt,hj]
  rw [V2.Sound.mass_eq] at b
  have cast := Rat.cast_le (K := ℝ) |>.mpr b
  rw [Rat.cast_div,Rat.cast_natCast,div_eq_inv_mul,Rat.cast_sum] at cast
  unfold chance avg
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Finset.mul_sum]
  simpa only [apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_one, Rat.cast_zero] using cast

def other (i : Fin n) (x : Draws n) := fun j : {j : Fin n // j ≠ i} => x j

theorem fresh (i : Fin n) (g : ({j : Fin n // j ≠ i} → Digest) → F) :
    chance (uniformOfFintype (Draws n)) (fun x => g (other i x) = value e i x) ≤
      atom radix orderF := by
  rw [← castAtom]
  simp_rw [eq_comm (a := g _)]
  exact predict e i _ (fun x y he => congrArg g (funext fun j => he j.val j.property))

variable (j : Fin 4 ↪ Fin n)

def pairDraws : Helpers (uniformOfFintype (Draws n)) F (V2.Sound.atom : ℝ) where
  x := value e (j 0)
  y := value e (j 1)
  z := value e (j 2)
  w := value e (j 3)
  first := predict e _ (fun _ => 0) (fun _ _ _ => rfl)
  last g := predict e _ (fun x => g (value e (j 0) x) (value e (j 1) x) (value e (j 2) x))
    (fun x y h => by
      have eq (k : Fin 4) (hk : k ≠ 3) : value e (j k) x = value e (j k) y :=
        congrArg (reduce e) (h _ (j.injective.ne hk))
      rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide)])

theorem basis :
    chance (uniformOfFintype (Draws n)) (Helpers.singular _ (pairDraws e j)) ≤
      2 * atom radix orderF := by
  rw [← castAtom]
  exact determinant _ _

/-- Coordinates of the two helper multipliers in the power basis
of the quadratic extension. -/
theorem represent (x : Draws n) (ok : ¬Helpers.singular _ (pairDraws e j) x)
    (a b : F) : ∃ u v : F, u * value e (j 0) x + v * value e (j 2) x = a ∧
      u * value e (j 1) x + v * value e (j 3) x = b := by
  let r := value e (j 0) x
  let s := value e (j 1) x
  let t := value e (j 2) x
  let w := value e (j 3) x
  have nz : r*w-s*t ≠ 0 := sub_ne_zero.mpr ok
  refine ⟨(a*w-b*t)/(r*w-s*t),(r*b-s*a)/(r*w-s*t),?_⟩
  change _ * r + _ * t = a ∧ _ * s + _ * w = b
  constructor <;> rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff nz] <;> ring

#print axioms castAtom
#print axioms predict
#print axioms fresh
#print axioms basis
#print axioms represent
end V2.ZK.Honest
