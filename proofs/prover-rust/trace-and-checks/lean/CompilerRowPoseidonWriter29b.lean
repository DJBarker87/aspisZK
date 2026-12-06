import CompilerRowPoseidonWriter29
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem iterR_add29 (s : Nat → Nat) (a n m : Nat) :
    ∀ j, j < 16 → iterR29 (iterR29 s a n) (a + n) m j = iterR29 s a (n + m) j := by
  induction m with
  | zero => intro j hj; rfl
  | succ m ih =>
    intro j hj
    rw [iterR_succ29 _ _ _ _ hj, show n + (m + 1) = (n + m) + 1 by omega, iterR_succ29 _ _ _ _ hj,
      show a + n + m = a + (n + m) by omega]
    exact applyRound_congr25 _ _ ih _ j hj

theorem permModel_eq_iter29 (s : Nat → Nat) (j : Nat) (hj : j < 16) :
    permModel29 s j = iterR29 (extLin25 s) 0 22 j := by
  unfold permModel29
  have e1 : ∀ k, k < 16 → iterR29 (iterR29 (extLin25 s) 0 4) 4 14 k = iterR29 (extLin25 s) 0 18 k := by
    intro k hk
    have := iterR_add29 (extLin25 s) 0 4 14 k hk
    simpa using this
  have e2 : iterR29 (iterR29 (iterR29 (extLin25 s) 0 4) 4 14) 18 4 j =
      iterR29 (iterR29 (extLin25 s) 0 18) 18 4 j := by
    apply iterR_congr29 _ _ _ 18 4 j hj
    exact e1
  rw [e2]
  have := iterR_add29 (extLin25 s) 0 18 4 j hj
  simpa using this

theorem iter2_29 (s : Nat → Nat) (a n i : Nat) (hi : i < 16) :
    iterR29 s a (n + 2) i = applyRound25 (fun j => applyRound25 (iterR29 s a n) (a + n) j) (a + n + 1) i := by
  rw [show n + 2 = (n + 1) + 1 from rfl, iterR_succ29 _ _ _ _ hi]
  apply applyRound_congr25 _ _ _ _ i hi
  intro j hj
  exact iterR_succ29 _ _ _ _ hj

/-- The eleven row-pair states of the writer's permutation are the pure model's, round pair by round pair. -/
theorem perm_rounds_model29 (platform : I1.PlatformWord64) (pre ab : Array U32 16#usize)
    (rounds : Array (Array U32 16#usize) 11#usize)
    (h : aspis_r0_poseidon_copy.perm_rounds pre ab = ok rounds) :
    ∀ t, t < 11 → ∀ i, i < 16 →
      ((rounds[t]!)[i]!).val = iterR29 (extLin25 (absIn25 (st25 pre) (st25 ab))) 0 (2 * t + 2) i := by
  have pv := perm_rounds_val25 platform pre ab rounds h
  intro t
  induction t with
  | zero =>
    intro _ i hi
    rw [pv.1 i hi]
    unfold leadPair25
    rw [show 2 * 0 + 2 = 0 + 2 from rfl, iter2_29 _ 0 0 i hi]
    have h1 : ∀ (u : Nat → Nat) j, applyRound25 u 0 j =
        fullRound25 u (st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[0]!)) j := by
      intro u j; unfold applyRound25; rw [if_pos (by omega)]
    have h2 : ∀ (u : Nat → Nat) j, applyRound25 u 1 j =
        fullRound25 u (st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[1]!)) j := by
      intro u j; unfold applyRound25; rw [if_pos (by omega)]
    rw [show (0 + 0 + 1 : Nat) = 1 from rfl, h2]
    refine fullRound_congr25 _ _ _ ?_ i hi
    intro j hj
    rw [show (0 + 0 : Nat) = 0 from rfl, h1]
    rfl
  | succ t ih =>
    intro ht i hi
    have hprev := ih (by omega)
    rw [pv.2 (t + 1) (by omega) ht i hi]
    unfold rpair25
    rw [show 2 * (t + 1) + 2 = (2 * t + 2) + 2 by omega, iter2_29 _ 0 (2 * t + 2) i hi,
      show 0 + (2 * t + 2) = 2 * (t + 1) by omega, show 2 * (t + 1) + 1 = 0 + (2 * t + 2) + 1 by omega]
    rw [show 0 + (2 * t + 2) = 2 * (t + 1) by omega]
    apply applyRound_congr25 _ _ _ _ i hi
    intro j hj
    apply applyRound_congr25 _ _ _ _ j hj
    intro k hk
    simp only [Nat.add_sub_cancel]
    exact hprev k hk

#print axioms perm_rounds_model29
end I2
