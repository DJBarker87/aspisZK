import CompilerRowPoseidonRound25
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem sumFrom_congr25 (s t : Nat → Nat) (n : Nat) (h : ∀ j, 1 ≤ j → j ≤ n → s j = t j) :
    sumFrom25 s n = sumFrom25 t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFrom25
    rw [ih (fun j h1 h2 => h j h1 (by omega)), h (n + 1) (by omega) le_rfl]

theorem intRound_congr25 (s t : Nat → Nat) (h : ∀ j, j < 16 → s j = t j) (c0 : Nat) (sh : Nat → Nat)
    (i : Nat) (hi : i < 16) : intRound25 s c0 sh i = intRound25 t c0 sh i := by
  unfold intRound25 intLin25 intFull25 intPart25
  have h15 : sumFrom25 (fun j => if j = 0 then pow5Nat25 ((s 0 + c0) % pM25) else s j) 15 =
      sumFrom25 (fun j => if j = 0 then pow5Nat25 ((t 0 + c0) % pM25) else t j) 15 := by
    apply sumFrom_congr25
    intro j h1 h2
    rw [if_neg (by omega), if_neg (by omega), h j (by omega)]
  rw [h15, h 0 (by omega)]
  by_cases hi0 : i = 0
  · subst hi0; simp
  · simp [hi0, h i hi]

def applyRound25 (s : Nat → Nat) (r : Nat) (i : Nat) : Nat :=
  if r < 4 then fullRound25 s (st25 (aspis_r0_poseidon_copy.EXTERNAL_INITIAL[r]!)) i
  else if r < 18 then intRound25 s ((aspis_r0_poseidon_copy.INTERNAL[r - 4]!).val)
    (fun k => (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val) i
  else fullRound25 s (st25 (aspis_r0_poseidon_copy.EXTERNAL_FINAL[r - 18]!)) i

theorem applyRound_congr25 (s t : Nat → Nat) (h : ∀ j, j < 16 → s j = t j) (r i : Nat) (hi : i < 16) :
    applyRound25 s r i = applyRound25 t r i := by
  unfold applyRound25
  split_ifs
  · exact fullRound_congr25 _ _ _ h i hi
  · exact intRound_congr25 _ _ h _ _ i hi
  · exact fullRound_congr25 _ _ _ h i hi

theorem shifts_le25 : ∀ k, k < 15 → (aspis_r0_poseidon_copy.INTERNAL_SHIFTS[k]!).val ≤ 16 := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide | (simp [aspis_r0_poseidon_copy.INTERNAL_SHIFTS, Array.getElem!_Nat_eq]) | (unfold aspis_r0_poseidon_copy.INTERNAL_SHIFTS; decide)

theorem apply_round_val25 (platform : I1.PlatformWord64) (state res : Array U32 16#usize) (round : Usize)
    (h : aspis_r0_poseidon_copy.apply_round state round = ok res) :
    ∀ i, i < 16 → (res[i]!).val = applyRound25 (st25 state) round.val i := by
  unfold aspis_r0_poseidon_copy.apply_round at h
  by_cases h4 : round < 4#usize
  · have h4' : round.val < 4 := h4
    simp only [h4, ↓reduceIte] at h
    obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
    have ra := index_read _ _ _ ha
    have v := full_round_val25 platform state a res h
    intro i hi
    rw [v i hi, ra]
    unfold applyRound25
    rw [if_pos h4']
  · have h4' : ¬ round.val < 4 := h4
    simp only [h4, ↓reduceIte] at h
    by_cases h18 : round < 18#usize
    · have h18' : round.val < 18 := h18
      simp only [h18, ↓reduceIte, lift, bind_ok] at h
      obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
      have ra := index_read _ _ _ ha
      have e : (Usize.wrapping_sub round 4#usize).val = round.val - 4 :=
        wrap_sub_small platform round 4#usize (by simp only [show (4#usize).val = 4 from rfl]; omega)
      rw [e] at ra
      have v := internal_round_val25 platform state a _ res shifts_le25 h
      intro i hi
      rw [v i hi, ra]
      unfold applyRound25
      rw [if_neg h4', if_pos h18']
    · have h18' : ¬ round.val < 18 := h18
      simp only [h18, ↓reduceIte, lift, bind_ok] at h
      obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
      have ra := index_read _ _ _ ha
      have e : (Usize.wrapping_sub round 18#usize).val = round.val - 18 :=
        wrap_sub_small platform round 18#usize (by simp only [show (18#usize).val = 18 from rfl]; omega)
      rw [e] at ra
      have v := full_round_val25 platform state a res h
      intro i hi
      rw [v i hi, ra]
      unfold applyRound25
      rw [if_neg h4', if_neg h18']

end I2
