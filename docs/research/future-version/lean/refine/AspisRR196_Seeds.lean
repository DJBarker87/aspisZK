import AspisRR196_193Marginal

/-! Round 196, item 2 (seed collisions): the `n` per-call secret seeds are drawn
independently and uniformly from the 256-bit carrier. The mass of the tapes in
which two calls draw the same seed is at most `C(n,2) / 2^256`
(`seeds_not_injective`), for every `n`. This is the only place the number of
honest calls enters the injectivity of the derivation addresses; nothing
restricts what the adversary submits or queries. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round196
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

/-- Two fixed calls draw equal seeds with mass at most `1/2^256`. -/
theorem pair_collision {n : Nat} (a b : Fin n) (hab : a ≠ b) :
    mean (fun t : Fin n → State => if t a = t b then (1 : ℚ) else 0) ≤ 1 / (2 : ℚ)^256 := by
  have split := mean_split_coord (A := State) b (fun t : Fin n → State => t a)
    (fun t s => Function.update_of_ne hab s t)
    (fun v s => if v = s then (1 : ℚ) else 0)
  refine le_trans (le_of_eq split) ?_
  have inner : ∀ t : Fin n → State,
      mean (fun s : State => if t a = s then (1 : ℚ) else 0) ≤ 1 / (2 : ℚ)^256 := by
    intro t
    have u := AspisRR.Round123.uniform_seed_guess (bytes (t a))
    refine le_trans (le_of_eq ?_) u
    apply mean_congr
    intro s
    have iff : bytes s = bytes (t a) ↔ t a = s := by
      constructor
      · intro h; exact (ReadScope.bytes_injective h).symm
      · intro h; rw [h]
    simp only [iff]
  calc _ ≤ mean (fun _ : Fin n → State => 1 / (2 : ℚ)^256) := FS.mean_mono inner
    _ = _ := mean_const _

/-- The seeds of `n` calls are pairwise distinct except with mass at most
`C(n,2) / 2^256`. -/
theorem seeds_not_injective (n : Nat) :
    mean (fun t : Fin n → State => if Function.Injective t then (0 : ℚ) else 1) ≤
      (n.choose 2 : ℚ) / (2 : ℚ)^256 := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun u : Fin n × Fin n => u.1 < u.2)
  have pt : ∀ t : Fin n → State, (if Function.Injective t then (0 : ℚ) else 1) ≤
      ∑ u ∈ S, (if t u.1 = t u.2 then (1 : ℚ) else 0) := by
    intro t
    by_cases hi : Function.Injective t
    · rw [if_pos hi]
      exact Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
    · rw [if_neg hi]
      unfold Function.Injective at hi
      push_neg at hi
      obtain ⟨x, y, hxy, hne⟩ := hi
      have one : ∀ u : Fin n × Fin n, u ∈ S → t u.1 = t u.2 → (1 : ℚ) ≤
          ∑ v ∈ S, (if t v.1 = t v.2 then (1 : ℚ) else 0) := by
        intro u hu he
        have := Finset.single_le_sum (f := fun v : Fin n × Fin n =>
          (if t v.1 = t v.2 then (1 : ℚ) else 0)) (fun _ _ => by split <;> norm_num) hu
        simpa only [if_pos he] using this
      rcases lt_or_gt_of_ne hne with h | h
      · exact one (x, y) (by simp [S, h]) hxy
      · exact one (y, x) (by simp [S, h]) hxy.symm
  have card : S.card = n.choose 2 := by
    have := Fintype.card_product_filter_lt (α := Fin n)
    simpa [S] using this
  calc mean (fun t : Fin n → State => if Function.Injective t then (0 : ℚ) else 1)
      ≤ mean (fun t : Fin n → State => ∑ u ∈ S, (if t u.1 = t u.2 then (1 : ℚ) else 0)) :=
        FS.mean_mono pt
    _ = ∑ u ∈ S, mean (fun t : Fin n → State => if t u.1 = t u.2 then (1 : ℚ) else 0) := by
        simp only [mean, Finset.sum_div]
        rw [Finset.sum_comm]
    _ ≤ ∑ u ∈ S, 1 / (2 : ℚ)^256 :=
        Finset.sum_le_sum (fun u hu => pair_collision u.1 u.2
          (ne_of_lt (Finset.mem_filter.mp hu).2))
    _ = (n.choose 2 : ℚ) / (2 : ℚ)^256 := by
        rw [Finset.sum_const, nsmul_eq_mul, card]
        ring

#print axioms pair_collision
#print axioms seeds_not_injective
end AspisRR.Round196
end
