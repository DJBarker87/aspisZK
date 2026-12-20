import ZK.Retry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace V2.ZK
open PMF

variable {U f : ℕ} [NeZero U] [NeZero f] {K V : Type}

/-- U counts words. For a w-bit source U = 2^w. The enumeration decodes
    a residue to the corresponding field element. -/
def draw (decode : Fin f ≃ K) (x : Fin U) : Option K :=
  if x.val < U - U % f then some (decode ⟨x.val % f, Nat.mod_lt _ (NeZero.pos f)⟩)
  else none

def rejected (U f : ℕ) : ℝ := (U % f : ℕ) / (U : ℝ)

omit [NeZero U] in
theorem blocks (decode : Fin f ≃ K) (g : Option K → ℝ) :
    ∑ x : Fin U, g (draw decode x) =
    (U / f : ℕ) * (∑ i : Fin f, g (some (decode i))) + (U % f : ℕ) * g none := by
  have split : U / f * f + U % f = U := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have cut : U - U % f = U / f * f := by omega
  let e : (Fin (U / f) × Fin f) ⊕ Fin (U % f) ≃ Fin U :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr split))
  have low (i : Fin (U / f) × Fin f) : draw decode (e (.inl i)) = some (decode i.2) := by
    have val : (e (.inl i)).val = i.2.val + f * i.1.val := rfl
    have lt : (e (.inl i)).val < U - U % f := by
      rw [cut]
      exact (finProdFinEquiv i).isLt
    unfold draw
    rw [if_pos lt]
    congr 2
    apply Fin.ext
    simp [val, Nat.mod_eq_of_lt i.2.isLt]
  have high (j : Fin (U % f)) : draw decode (e (.inr j)) = none := by
    have val : (e (.inr j)).val = U / f * f + j.val := rfl
    unfold draw
    rw [if_neg (by rw [cut, val]; omega)]
  rw [← e.sum_comp (fun x => g (draw decode x)), Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp only [low, high, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable [Fintype K] [Nonempty K]

def sample (decode : Fin f ≃ K) (U : ℕ) [NeZero U] :=
  (uniformOfFintype (Fin U)).map (draw decode)

theorem once (decode : Fin f ≃ K) (k : Option K → PMF Bool) :
    yes ((sample decode U).bind k) =
      (1 - rejected U f) * yes ((uniformOfFintype K).bind (fun y => k (some y))) +
        rejected U f * yes (k none) := by
  unfold sample
  rw [PMF.bind_map, yes_bind, yes_bind]
  simp only [avg, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_fin, Function.comp_apply, ← Finset.mul_sum]
  rw [blocks (U := U) decode (fun t => yes (k t)), ← decode.sum_comp (fun y => yes (k (some y))),
    ← Fintype.card_congr decode, Fintype.card_fin]
  have h : ((U / f : ℕ) : ℝ) * f = U - ((U % f : ℕ) : ℝ) := by
    apply eq_sub_iff_add_eq.mpr
    exact_mod_cast (by rw [Nat.mul_comm, Nat.div_add_mod] : U / f * f + U % f = U)
  unfold rejected
  have hf : (f : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne f
  have hu : (U : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne U
  rw [(eq_div_iff hf).mpr h]
  linear_combination (∑ i : Fin f, yes (k (some (decode i)))) * (f : ℝ)⁻¹ *
    (mul_inv_cancel₀ hu)

/-- On two failures the prover reports an error. The first rejection is hidden. -/
def twice (decode : Fin f ≃ K) (U : ℕ) [NeZero U] :=
  (sample decode U).bind fun y => if y.isSome then PMF.pure y else sample decode U

/-- Equality for all tests specifies both the exact mass at the error
    and the uniform conditional law on success. -/
theorem twice_law (decode : Fin f ≃ K) (k : Option K → PMF Bool) :
    yes ((twice decode U).bind k) =
      (1 - rejected U f ^ 2) * yes ((uniformOfFintype K).bind (fun y => k (some y))) +
        rejected U f ^ 2 * yes (k none) := by
  unfold twice
  rw [bind_bind, once]
  simp only [Option.isSome_some, if_true, pure_bind, Option.isSome_none, Bool.false_eq_true,
    if_false]
  rw [once]
  ring

theorem double_failure (decode : Fin f ≃ K) :
    yes ((twice decode U).bind (fun t => PMF.pure t.isNone)) = rejected U f ^ 2 := by
  rw [twice_law]
  simp [bind_const, yes]

theorem fallback (decode : Fin f ≃ K) (success : K → PMF V) (error : PMF V) :
    Close ((twice decode U).bind (fun t => t.elim error success))
      ((uniformOfFintype K).bind success) (rejected U f ^ 2) := by
  intro k
  rw [bind_bind, twice_law, bind_bind]
  change |(1 - rejected U f ^ 2) * yes ((uniformOfFintype K).bind (fun y => (success y).bind k)) +
    rejected U f ^ 2 * yes (error.bind k) -
    yes ((uniformOfFintype K).bind (fun y => (success y).bind k))| ≤ _
  rw [← bind_bind]
  rw [show ∀ a b r : ℝ, (1-r)*a + r*b - a = r*(b-a) from fun a b r => by ring,
    abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (Close.one _ _ k)

/-- Reserve an independent pair for every potential row, even for rows
    that will be overwritten. A public continuation can ignore unused rows. -/
def rows (p : PMF (Option K)) (finish : List (Option K) → PMF V) :
    ℕ → List (Option K) → PMF V
  | 0, xs => finish xs
  | n+1, xs => p.bind fun t => rows p finish n (t :: xs)

theorem rows_bound (decode : Fin f ≃ K) (finish : List (Option K) → PMF V)
    (n : ℕ) (xs : List (Option K)) :
    Close (rows (twice decode U) finish n xs)
      (rows ((uniformOfFintype K).map some) finish n xs) (n * rejected U f ^ 2) := by
  induction n generalizing xs with
  | zero => simpa [rows] using Close.same (finish xs)
  | succ n ih =>
    let more := fun t => rows (twice decode U) finish n (t :: xs)
    have first : Close ((twice decode U).bind more)
        ((uniformOfFintype K).bind (fun y => more (some y))) (rejected U f ^ 2) := by
      have eq : (fun t : Option K => t.elim (more none) (fun y => more (some y))) = more :=
        funext (fun t => by cases t <;> rfl)
      have h := fallback (U := U) decode (fun y => more (some y)) (more none)
      rw [eq] at h
      exact h
    have rest := mixture (uniformOfFintype K) (fun y => more (some y))
      (fun y => rows ((uniformOfFintype K).map some) finish n (some y :: xs))
      (fun _ => n * rejected U f ^ 2) (fun y => ih _)
    rw [rows, rows, PMF.bind_map]
    apply (first.trans rest).mono
    rw [avg, ← Finset.sum_mul, mass, one_mul, Nat.cast_succ, add_mul, one_mul, add_comm]

#print axioms blocks
#print axioms once
#print axioms twice_law
#print axioms double_failure
#print axioms fallback
#print axioms rows_bound
end V2.ZK
