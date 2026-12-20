import Priv.P12.Fast

namespace V2.ZK.Packed.Eval
open Sound
set_option autoImplicit false

private theorem timesReal {u v : Pair} (hu : u.2 = 0) (hv : v.2 = 0) :
    (times u v).2 = 0 := by
  simp only [times, hu, hv, mul_zero, zero_mul, add_zero]

private theorem powReal (x : M) (k : ℕ) : (power (x, 0) k).2 = 0 := by
  induction k with
  | zero => exact rfl
  | succ k ih => exact timesReal ih rfl

private theorem sumReal (f : ℕ → Pair) (hf : ∀ i, (f i).2 = 0) (n : ℕ) :
    (sum f n).2 = 0 := by
  induction n with
  | zero => exact rfl
  | succ n ih => exact (congrArg₂ (· + ·) ih (hf n)).trans (zero_add _)

private theorem dualReal (j : ℕ) : (dualAt j).2 = 0 :=
  sumReal _ (fun _ => rfl) _

private theorem contractionReal (i : ℕ) : (dualPair (23,0) i).2 = 0 :=
  timesReal (sumReal _ (fun _ => timesReal (dualReal _) (powReal _ _)) _) rfl

theorem foldReal (r j : ℕ) : (fold (23,0) (31,0) r j).2 = 0 := by
  unfold fold
  dsimp only
  split
  · split
    · exact timesReal (powReal _ _) (powReal _ _)
    · exact rfl
  split
  · split
    · exact timesReal (powReal _ _) rfl
    · exact rfl
  split
  · split
    · exact timesReal (dualReal _) rfl
    · exact rfl
  split
  · exact timesReal (timesReal (powReal _ _) (contractionReal _)) rfl
  · exact rfl

/-- Both fold challenges for the helper specialisation lie in the base field. -/
theorem highZero (i j : ℕ) : (fastH i j).2 = 0 := by
  rw [fastH_eq]
  unfold hPair
  dsimp only
  split
  · exact rfl
  · exact foldReal _ _

#print axioms foldReal
#print axioms highZero
end V2.ZK.Packed.Eval
