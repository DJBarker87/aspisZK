import CompilerRowPoseidonHigh26
import I3PreweightedReadback
import I3SemanticScheduleModel
import I3PackedLinearPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem owner_const26 : baseToQ (absM31 aspis_statement.spend.DOMAIN_OWNER_KEY) = ((1095958529 : Nat) : QM31Exact) := by
  rw [baseToQ_word]
  congr 1
  first | (unfold aspis_statement.spend.DOMAIN_OWNER_KEY; rfl) | simp [aspis_statement.spend.DOMAIN_OWNER_KEY]

theorem note_const26 : baseToQ (absM31 aspis_statement.spend.DOMAIN_NOTE) = ((1095958531 : Nat) : QM31Exact) := by
  rw [baseToQ_word]
  congr 1
  first | (unfold aspis_statement.spend.DOMAIN_NOTE; rfl) | simp [aspis_statement.spend.DOMAIN_NOTE]

theorem nul_const26 : baseToQ (absM31 aspis_statement.spend.DOMAIN_NULLIFIER) = ((1095958530 : Nat) : QM31Exact) := by
  rw [baseToQ_word]
  congr 1
  first | (unfold aspis_statement.spend.DOMAIN_NULLIFIER; rfl) | simp [aspis_statement.spend.DOMAIN_NULLIFIER]

/-- Evaluation of a block-range sum at a Boolean row. -/
theorem highRange_eval26 (high : Nat → Polynomial QM31Exact) (x : QM31Exact) (n : Nat)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0) (lo count : Nat) (hlc : lo + count ≤ 64) :
    (highRangePolynomial high lo count).eval x = if lo ≤ n ∧ n < lo + count then 1 else 0 := by
  induction count with
  | zero => simp [highRangePolynomial]
  | succ m ih =>
    rw [highRangePolynomial_succ, Polynomial.eval_add, ih (by omega), hh (lo + m) (by omega)]
    by_cases h1 : lo ≤ n ∧ n < lo + m
    · have : ¬ (lo + m = n) := by omega
      simp [h1, this, show lo ≤ n ∧ n < lo + (m + 1) by omega]
    · by_cases h2 : lo + m = n
      · have h3 : lo ≤ n ∧ n < lo + (m + 1) := by omega
        simp [h1, h2, h3]
      · have : ¬ (lo ≤ n ∧ n < lo + (m + 1)) := by omega
        simp [h1, h2, this]


theorem n_cases26 (n : Nat) (hn : n < 64) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ (4 ≤ n ∧ n ≤ 24) ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨
      n = 31 ∨ n = 32 ∨ (33 ≤ n ∧ n ≤ 56) ∨ (57 ≤ n ∧ n < 64) := by omega

theorem small8_26 : baseToQ (absM31 (8#u32)) = 8 := by
  rw [baseToQ_word]; norm_num [show (8#u32).val = 8 from by decide]

theorem small18_26 : baseToQ (absM31 (18#u32)) = 18 := by
  rw [baseToQ_word]; norm_num [show (18#u32).val = 18 from by decide]

theorem small16_26 : baseToQ (absM31 (16#u32)) = 16 := by
  rw [baseToQ_word]; norm_num [show (16#u32).val = 16 from by decide]

theorem init_lt8_PT26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : k < 8)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa2 : t = 12 → (n = 3 ∨ n = 32 ∨ n = 29) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ n = 27 ∨ n = 28 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .PrivateTransfer high low opening).1 k).eval x = 0 := by
  
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, show k ≠ 8 by omega, show k ≠ 9 by omega, hk, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz k (by omega), hl 0 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 0
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

theorem init_8_PT26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : k = 8)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa2 : t = 12 → (n = 3 ∨ n = 32 ∨ n = 29) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ n = 27 ∨ n = 28 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .PrivateTransfer high low opening).1 k).eval x = 0 := by
  subst hk
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, show (8:Nat) ≠ 9 by omega, show ¬ (8:Nat) < 8 by omega, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz 8 (by omega), hl 0 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 0
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

theorem init_9_PT26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : k = 9)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa2 : t = 12 → (n = 3 ∨ n = 32 ∨ n = 29) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ n = 27 ∨ n = 28 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .PrivateTransfer high low opening).1 k).eval x = 0 := by
  subst hk
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, show (9:Nat) ≠ 8 by omega, show ¬ (9:Nat) < 8 by omega, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz 9 (by omega), hl 0 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 0
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

theorem init_hi_PT26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : 10 ≤ k) (hk2 : k < 16)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa2 : t = 12 → (n = 3 ∨ n = 32 ∨ n = 29) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ n = 27 ∨ n = 28 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .PrivateTransfer high low opening).1 k).eval x = 0 := by
  
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, show k ≠ 8 by omega, show k ≠ 9 by omega, show ¬ k < 8 by omega, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz k (by omega), hl 0 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 0
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

theorem abs_lt2_PT26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : k < 2)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa2 : t = 12 → (n = 3 ∨ n = 32 ∨ n = 29) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ n = 27 ∨ n = 28 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .PrivateTransfer high low opening).2 k).eval x = 0 := by
  
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, hk, show k < 8 by omega, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz k (by omega), hl 12 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 12
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

theorem abs_mid_PT26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : 2 ≤ k) (hk2 : k < 8)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa2 : t = 12 → (n = 3 ∨ n = 32 ∨ n = 29) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ n = 27 ∨ n = 28 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .PrivateTransfer high low opening).2 k).eval x = 0 := by
  
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, show ¬ k < 2 by omega, hk2, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz k (by omega), hl 12 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 12
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

theorem abs_hi_PT26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : 8 ≤ k) (hk2 : k < 16)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30 ∨ n = 27) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ n = 27) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa2 : t = 12 → (n = 3 ∨ n = 32 ∨ n = 29) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ n = 27 ∨ n = 28 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .PrivateTransfer high low opening).2 k).eval x = 0 := by
  
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, show ¬ k < 2 by omega, show ¬ k < 8 by omega, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz k (by omega), hl 12 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 12
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, fhi, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

theorem init_lt8_W26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : k < 8)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29) ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (f8z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 8 = 0)
    (f9z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 9 = 0)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29)) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa0 : t = 12 → (27 ≤ n ∧ n ≤ 29) → ∀ k, k < 2 → Z k = 0)
    (fa2 : t = 12 → ((27 ≤ n ∧ n ≤ 29) ∨ n = 3 ∨ n = 32) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .Withdrawal high low opening).1 k).eval x = 0 := by
  
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, show k ≠ 8 by omega, show k ≠ 9 by omega, hk, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz k (by omega), hl 0 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 0
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

theorem init_8_W26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : k = 8)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29) ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (f8z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 8 = 0)
    (f9z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 9 = 0)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29)) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa0 : t = 12 → (27 ≤ n ∧ n ≤ 29) → ∀ k, k < 2 → Z k = 0)
    (fa2 : t = 12 → ((27 ≤ n ∧ n ≤ 29) ∨ n = 3 ∨ n = 32) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .Withdrawal high low opening).1 k).eval x = 0 := by
  subst hk
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, show (8:Nat) ≠ 9 by omega, show ¬ (8:Nat) < 8 by omega, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz 8 (by omega), hl 0 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 0
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

theorem init_9_W26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : k = 9)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29) ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (f8z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 8 = 0)
    (f9z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 9 = 0)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29)) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa0 : t = 12 → (27 ≤ n ∧ n ≤ 29) → ∀ k, k < 2 → Z k = 0)
    (fa2 : t = 12 → ((27 ≤ n ∧ n ≤ 29) ∨ n = 3 ∨ n = 32) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .Withdrawal high low opening).1 k).eval x = 0 := by
  subst hk
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, show (9:Nat) ≠ 8 by omega, show ¬ (9:Nat) < 8 by omega, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz 9 (by omega), hl 0 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 0
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

theorem init_hi_W26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : 10 ≤ k) (hk2 : k < 16)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29) ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (f8z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 8 = 0)
    (f9z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 9 = 0)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29)) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa0 : t = 12 → (27 ≤ n ∧ n ≤ 29) → ∀ k, k < 2 → Z k = 0)
    (fa2 : t = 12 → ((27 ≤ n ∧ n ≤ 29) ∨ n = 3 ∨ n = 32) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .Withdrawal high low opening).1 k).eval x = 0 := by
  
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, show k ≠ 8 by omega, show k ≠ 9 by omega, show ¬ k < 8 by omega, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz k (by omega), hl 0 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 0
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

theorem abs_lt2_W26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : k < 2)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29) ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (f8z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 8 = 0)
    (f9z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 9 = 0)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29)) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa0 : t = 12 → (27 ≤ n ∧ n ≤ 29) → ∀ k, k < 2 → Z k = 0)
    (fa2 : t = 12 → ((27 ≤ n ∧ n ≤ 29) ∨ n = 3 ∨ n = 32) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .Withdrawal high low opening).2 k).eval x = 0 := by
  
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, hk, show k < 8 by omega, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz k (by omega), hl 12 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 12
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

theorem abs_mid_W26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : 2 ≤ k) (hk2 : k < 8)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29) ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (f8z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 8 = 0)
    (f9z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 9 = 0)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29)) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa0 : t = 12 → (27 ≤ n ∧ n ≤ 29) → ∀ k, k < 2 → Z k = 0)
    (fa2 : t = 12 → ((27 ≤ n ∧ n ≤ 29) ∨ n = 3 ∨ n = 32) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .Withdrawal high low opening).2 k).eval x = 0 := by
  
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, show ¬ k < 2 by omega, hk2, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz k (by omega), hl 12 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 12
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

theorem abs_hi_W26 (high low opening : Nat → Polynomial QM31Exact) (x : QM31Exact) (n t : Nat) (hn : n < 64)
    (hh : ∀ j, j < 64 → (high j).eval x = if j = n then 1 else 0)
    (hl : ∀ j, j < 16 → (low j).eval x = if j = t then 1 else 0)
    (Z : Nat → QM31Exact) (hz : ∀ i, i < 16 → (opening i).eval x = Z i) (k : Nat) (hk : 8 ≤ k) (hk2 : k < 16)
    (fr : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29) ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, k < 8 → Z k = 0)
    (f8o : t = 0 → n = 0 → Z 8 = ((1095958529 : Nat) : QM31Exact))
    (f8n : t = 0 → (n = 1 ∨ n = 30) → Z 8 = ((1095958531 : Nat) : QM31Exact))
    (f8u : t = 0 → n = 25 → Z 8 = ((1095958530 : Nat) : QM31Exact))
    (f9o : t = 0 → n = 0 → Z 9 = 8)
    (f9n : t = 0 → (n = 1 ∨ n = 30) → Z 9 = 18)
    (f9u : t = 0 → n = 25 → Z 9 = 16)
    (f8z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 8 = 0)
    (f9z : t = 0 → (27 ≤ n ∧ n ≤ 29) → Z 9 = 0)
    (fhi : t = 0 → (n = 0 ∨ n = 1 ∨ n = 25 ∨ n = 30 ∨ (27 ≤ n ∧ n ≤ 29)) → ∀ k, 10 ≤ k → k < 16 → Z k = 0)
    (fa0 : t = 12 → (27 ≤ n ∧ n ≤ 29) → ∀ k, k < 2 → Z k = 0)
    (fa2 : t = 12 → ((27 ≤ n ∧ n ≤ 29) ∨ n = 3 ∨ n = 32) → ∀ k, 2 ≤ k → k < 16 → Z k = 0)
    (fa8 : t = 12 → (n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 25 ∨ n = 26 ∨ n = 30 ∨ n = 31 ∨ (4 ≤ n ∧ n ≤ 24) ∨ (33 ≤ n ∧ n ≤ 56)) → ∀ k, 8 ≤ k → k < 16 → Z k = 0) :
    ((semanticSchedulePolynomial .Withdrawal high low opening).2 k).eval x = 0 := by
  
  have hr := highRange_eval26 high x n hh
  simp only [semanticSchedulePolynomial, initialVariantPolynomial, initialLanePolynomial, updatePolynomial,
    absorptionLanePolynomial, absorptionBlocksPolynomial, show ¬ k < 2 by omega, show ¬ k < 8 by omega, ite_false, ite_true, eq_self, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, Polynomial.eval_one,
    hz k (by omega), hl 12 (by omega), hr 4 21 (by omega), hr 33 24 (by omega), hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 25 (by omega), hh 26 (by omega), hh 27 (by omega), hh 28 (by omega), hh 29 (by omega), hh 30 (by omega), hh 31 (by omega), hh 32 (by omega),
    owner_const26, note_const26, nul_const26, small8_26, small18_26, small16_26]
  by_cases ht : t = 12
  · subst ht
    rcases n_cases26 n hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals first
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos]; done)
      | (simp (disch := omega) [fr, f8o, f8n, f8u, f9o, f9n, f9u, f8z, f9z, fhi, fa0, fa2, fa8, if_neg, if_pos, mul_comm, mul_left_comm]; done)
  · simp [Ne.symm ht]

end I3
