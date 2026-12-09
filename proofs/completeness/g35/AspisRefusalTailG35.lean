import AspisRefusalTailPolyG35

/-!
# G35 Guard 3 (Part 2): Witness Nonvanishing, SZ Transport, and `G4eTailPass` Closure

Completes the unconditional closure of `G4eTailPass` (`≤ 7 / 1000`) on `AttemptChallenge` and
publishes `real_perAttempt_refusal_bound_of_two_open_guards` (`≤ 90 / 1000 + pGuard3 + pG4d`).
-/

set_option autoImplicit false

namespace AspisG35.Tail

open scoped BigOperators
open FieldInstance54
open PTOP.GuardModel
open PTOP.QuickObligations
open AspisG33.Generic
open AspisG33.Pin3
open AspisG34.Generic
open AspisG34.RankGeneric
open AspisG34.Pin3
open AspisG34.G4a
open AspisG35.QRingGeneric
open AspisG35.G4b
open AspisG35.Raw112
open AspisG35.TraceGeneric
open AspisG35.Trace
open AspisG35.TailGeneric
open AspisG35.TailCert

attribute [local instance] Classical.propDecidable Classical.decEq

/-! ## 5. Pure-`M31` Witness Nonvanishing from `AspisRefusalTailCertG35` -/

section WitnessCheck

private def witU22 : Fin 22 → WideE := fun q => ((2 + q.val : ℕ) : WideE)

private def witC15 : Fin 15 → WideE := fun i =>
  if i.val < 10 then ((2 + i.val : ℕ) : WideE)
  else match i.val with
  | 10 => (witT0 : WideE)
  | 11 => (witT1 : WideE)
  | 12 => (witKappa : WideE)
  | 13 => (witAlpha0 : WideE)
  | _ => (witAlpha1 : WideE)

private theorem witT0_den_ne_zero : (1 : WideE) + (witT0 : WideE) * (witT0 : WideE) ≠ 0 := by
  intro h0
  have h1 : (((1 + witT0 * witT0) % 2147483647 : ℕ) : M31) = 0 := by
    apply (map_eq_zero_iff m31ToW (RingHom.injective m31ToW)).mp
    rw [← natCast_wideE_eq_m31, modP_wideE, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    exact h0
  have hval := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_mod] at hval
  exact witT0_den_modP hval

private theorem witT1_den_ne_zero : (1 : WideE) + (witT1 : WideE) * (witT1 : WideE) ≠ 0 := by
  intro h0
  have h1 : (((1 + witT1 * witT1) % 2147483647 : ℕ) : M31) = 0 := by
    apply (map_eq_zero_iff m31ToW (RingHom.injective m31ToW)).mp
    rw [← natCast_wideE_eq_m31, modP_wideE, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    exact h0
  have hval := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_mod] at hval
  exact witT1_den_modP hval

private theorem witCircle0_wideE :
    (witZx0 : WideE) = (1 - (witT0 : WideE) * (witT0 : WideE)) / (1 + (witT0 : WideE) * (witT0 : WideE)) ∧
    (witZy0 : WideE) = (2 * (witT0 : WideE)) / (1 + (witT0 : WideE) * (witT0 : WideE)) ∧
    (witCu0 : WideE) = 2 * (witZx0 : WideE) * (witZx0 : WideE) - 1 := by
  rcases witCircle0_ok with ⟨h1, h2, h3⟩
  rw [beq_iff_eq] at h1 h2 h3
  have hzx : (1 + (witT0 : WideE) * (witT0 : WideE)) * (witZx0 : WideE) = 1 - (witT0 : WideE) * (witT0 : WideE) := by
    have := congrArg (fun n : ℕ => (n : WideE)) h1
    simpa [mulP_wideE, addP_wideE, subP_wideE] using this
  have hzy : (1 + (witT0 : WideE) * (witT0 : WideE)) * (witZy0 : WideE) = 2 * (witT0 : WideE) := by
    have := congrArg (fun n : ℕ => (n : WideE)) h2
    simpa [mulP_wideE, addP_wideE] using this
  have hcu : (witCu0 : WideE) = 2 * (witZx0 : WideE) * (witZx0 : WideE) - 1 := by
    have := congrArg (fun n : ℕ => (n : WideE)) h3
    simp only [subP_wideE, mulP_wideE, Nat.cast_ofNat, Nat.cast_one] at this
    rw [this, mul_assoc]
  refine ⟨?_, ?_, hcu⟩
  · rw [← hzx, mul_div_cancel_left₀ _ witT0_den_ne_zero]
  · rw [← hzy, mul_div_cancel_left₀ _ witT0_den_ne_zero]

private theorem witCircle1_wideE :
    (witZx1 : WideE) = (1 - (witT1 : WideE) * (witT1 : WideE)) / (1 + (witT1 : WideE) * (witT1 : WideE)) ∧
    (witZy1 : WideE) = (2 * (witT1 : WideE)) / (1 + (witT1 : WideE) * (witT1 : WideE)) ∧
    (witCu1 : WideE) = 2 * (witZx1 : WideE) * (witZx1 : WideE) - 1 := by
  rcases witCircle1_ok with ⟨h1, h2, h3⟩
  rw [beq_iff_eq] at h1 h2 h3
  have hzx : (1 + (witT1 : WideE) * (witT1 : WideE)) * (witZx1 : WideE) = 1 - (witT1 : WideE) * (witT1 : WideE) := by
    have := congrArg (fun n : ℕ => (n : WideE)) h1
    simpa [mulP_wideE, addP_wideE, subP_wideE] using this
  have hzy : (1 + (witT1 : WideE) * (witT1 : WideE)) * (witZy1 : WideE) = 2 * (witT1 : WideE) := by
    have := congrArg (fun n : ℕ => (n : WideE)) h2
    simpa [mulP_wideE, addP_wideE] using this
  have hcu : (witCu1 : WideE) = 2 * (witZx1 : WideE) * (witZx1 : WideE) - 1 := by
    have := congrArg (fun n : ℕ => (n : WideE)) h3
    simp only [subP_wideE, mulP_wideE, Nat.cast_ofNat, Nat.cast_one] at this
    rw [this, mul_assoc]
  refine ⟨?_, ?_, hcu⟩
  · rw [← hzx, mul_div_cancel_left₀ _ witT1_den_ne_zero]
  · rw [← hzy, mul_div_cancel_left₀ _ witT1_den_ne_zero]

private theorem eqNat_wideE (r : ℕ) (pts : List ℕ) (ptsW : Fin 10 → MvPolynomial (Fin 15) WideE)
    (hlen : pts.length = 10)
    (hpts : ∀ c : Fin 10, MvPolynomial.eval witC15 (ptsW c) = ((pts.getD c.val 0 : ℕ) : WideE)) :
    MvPolynomial.eval witC15 (eqPolyW r ptsW) = ((eqNat r pts : ℕ) : WideE) := by
  have haux : ∀ (l : List ℕ) (idx acc : ℕ), idx + l.length = 10 →
      ((eqNatAux r l idx acc : ℕ) : WideE) =
        (acc : WideE) * ∏ k : Fin l.length,
          (if r.testBit (9 - (idx + k.val)) then ((l.getD k.val 0 : ℕ) : WideE)
           else 1 - ((l.getD k.val 0 : ℕ) : WideE)) := by
    intro l
    induction l with
    | nil => intro idx acc _; simp [eqNatAux]
    | cons p ps ih =>
      intro idx acc hlen'
      unfold eqNatAux
      rw [ih (idx + 1) _ (by simp at hlen'; omega), mulP_wideE]
      simp only [List.length_cons]
      rw [Fin.prod_univ_succ]
      have hbit : (((r >>> (9 - idx)) &&& 1) == 1) = r.testBit (9 - idx) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        exact Bool.eq_iff_iff.mpr (by simp)
      have hfac : ((if (((r >>> (9 - idx)) &&& 1) == 1) = true then p else TailCert.subP 1 p : ℕ) : WideE) =
          if r.testBit (9 - idx) then (p : WideE) else 1 - (p : WideE) := by
        rw [hbit]; split_ifs <;> simp [subP_wideE]
      rw [hfac, mul_assoc]
      refine congrArg ((acc : WideE) * ·) (congrArg₂ (· * ·) (by simp only [Fin.val_zero, Nat.add_zero, List.getD_cons_zero]) ?_)
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Fin.val_succ, List.getD_cons_succ, show idx + 1 + k.val = idx + (k.val + 1) by omega]
  have h0 := haux pts 0 1 (by omega)
  rw [Nat.cast_one, one_mul] at h0
  unfold eqNat eqPolyW
  rw [h0, map_prod]
  have hprod : (∏ c : Fin 10, MvPolynomial.eval witC15
        (if r.testBit (9 - c.val) then ptsW c else 1 - ptsW c)) =
      ∏ k : Fin pts.length, (if r.testBit (9 - (0 + k.val)) then ((pts.getD k.val 0 : ℕ) : WideE)
        else 1 - ((pts.getD k.val 0 : ℕ) : WideE)) := by
    refine Fintype.prod_equiv (finCongr hlen.symm) _ _ fun c => ?_
    simp only [finCongr_apply, Fin.val_cast, Nat.zero_add]
    split_ifs
    · exact hpts c
    · rw [map_sub, map_one, hpts c]
  exact hprod

private theorem witC15_a (c : Fin 10) :
    MvPolynomial.eval witC15 (aVarW c) = ((2 + c.val : ℕ) : WideE) := by
  simp [aVarW, witC15, c.isLt]

private theorem witSuccAlpha_eval (c : Fin 10) :
    MvPolynomial.eval witC15 (succPointW c) = ((witSuccAlpha.getD c.val 0 : ℕ) : WideE) := by
  have hcarry : ∀ k : ℕ, k < 10 →
      MvPolynomial.eval witC15 (succCarryW k) =
        ((([1, 11, 110, 990, 7920, 55440, 332640, 1663200, 6652800, 19958400] : List ℕ).getD k 0 : ℕ) : WideE) := by
    intro k hk
    interval_cases k <;>
      simp only [succCarryW, map_one, map_mul, witC15_a, Nat.cast_one, mul_one, ← Nat.cast_mul] <;>
      exact congrArg (Nat.cast : ℕ → WideE) (by decide)
  have hcheck : ∀ (a cy v : ℕ),
      (a + cy + (2147483647 - (2 * a * cy) % 2147483647)) % 2147483647 = v →
      (a : WideE) + (cy : WideE) - ((a : WideE) + (a : WideE)) * (cy : WideE) = (v : WideE) := by
    intro a cy v h
    rw [← h, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_mul, show a + a = 2 * a by omega]
    exact (subP_wideE (a + cy) (2 * a * cy)).symm
  have hstep : ∀ (i : Fin 10) (cy : ℕ),
      ([1, 11, 110, 990, 7920, 55440, 332640, 1663200, 6652800, 19958400] : List ℕ).getD (9 - i.val) 0 = cy →
      ((2 + i.val) + cy + (2147483647 - (2 * (2 + i.val) * cy) % 2147483647)) % 2147483647 =
        witSuccAlpha.getD i.val 0 →
      MvPolynomial.eval witC15 (succPointW i) = ((witSuccAlpha.getD i.val 0 : ℕ) : WideE) := by
    intro i cy hcy hmod
    unfold succPointW
    dsimp only
    rw [two_mul (aVarW i), map_sub, map_add, map_mul, map_add, witC15_a i, hcarry (9 - i.val) (by omega), hcy]
    exact hcheck (2 + i.val) cy (witSuccAlpha.getD i.val 0) hmod
  fin_cases c
  · exact hstep ⟨0, by decide⟩ 19958400 (by decide) (by decide)
  · exact hstep ⟨1, by decide⟩ 6652800 (by decide) (by decide)
  · exact hstep ⟨2, by decide⟩ 1663200 (by decide) (by decide)
  · exact hstep ⟨3, by decide⟩ 332640 (by decide) (by decide)
  · exact hstep ⟨4, by decide⟩ 55440 (by decide) (by decide)
  · exact hstep ⟨5, by decide⟩ 7920 (by decide) (by decide)
  · exact hstep ⟨6, by decide⟩ 990 (by decide) (by decide)
  · exact hstep ⟨7, by decide⟩ 110 (by decide) (by decide)
  · exact hstep ⟨8, by decide⟩ 11 (by decide) (by decide)
  · exact hstep ⟨9, by decide⟩ 1 (by decide) (by decide)

private theorem witXor12Alpha_eval (c : Fin 10) :
    MvPolynomial.eval witC15 (xor12PointW c) = ((witXor12Alpha.getD c.val 0 : ℕ) : WideE) := by
  have hsub : ∀ (a v : ℕ), TailCert.subP 1 a = v → (1 : WideE) - (a : WideE) = (v : WideE) := by
    intro a v h; rw [← h, subP_wideE, Nat.cast_one]
  fin_cases c
  · simp [xor12PointW, aVarW, witC15, witXor12Alpha]
  · simp [xor12PointW, aVarW, witC15, witXor12Alpha]
  · simp [xor12PointW, aVarW, witC15, witXor12Alpha]
  · simp [xor12PointW, aVarW, witC15, witXor12Alpha]
  · simp [xor12PointW, aVarW, witC15, witXor12Alpha]
  · simp [xor12PointW, aVarW, witC15, witXor12Alpha]
  · simp only [xor12PointW, aVarW, witC15, true_or, or_true, ↓reduceIte, map_sub, map_one,
      MvPolynomial.eval_X, Nat.reduceAdd]
    exact hsub 8 (witXor12Alpha.getD 6 0) (by decide)
  · simp only [xor12PointW, aVarW, witC15, true_or, or_true, ↓reduceIte, map_sub, map_one,
      MvPolynomial.eval_X, Nat.reduceAdd]
    exact hsub 9 (witXor12Alpha.getD 7 0) (by decide)
  · simp [xor12PointW, aVarW, witC15, witXor12Alpha]
  · simp [xor12PointW, aVarW, witC15, witXor12Alpha]

private theorem weightClearedW_eval_wit (maxK : ℕ) (kind : Fin 7) (j : ℕ) (hj1024 : j < 1024)
    (hj : j / 4 ≤ maxK) :
    MvPolynomial.eval witC15 (weightClearedW maxK kind j) =
      (1 + (witT0 : WideE) * (witT0 : WideE)) ^ (2 * maxK + 2) *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ (2 * maxK + 2) *
      ((weightFixedNat kind.val j : ℕ) : WideE) := by
  set D0 : WideE := (1 + (witT0 : WideE) * (witT0 : WideE)) ^ (2 * maxK + 2)
  set D1 : WideE := (1 + (witT1 : WideE) * (witT1 : WideE)) ^ (2 * maxK + 2)
  have hD0 : MvPolynomial.eval witC15 (commonDen0W maxK) = D0 := by
    simp only [commonDen0W, denPolyW, denPolyK, t0VarW, witC15, map_pow, map_add, map_one, map_mul,
      MvPolynomial.eval_X, show ¬ (10 < 10) by omega, ↓reduceIte, D0]
  have hD1 : MvPolynomial.eval witC15 (commonDen1W maxK) = D1 := by
    simp only [commonDen1W, denPolyW, denPolyK, t1VarW, witC15, map_pow, map_add, map_one, map_mul,
      MvPolynomial.eval_X, show ¬ (11 < 10) by omega, ↓reduceIte, D1]
  have htau : tauNat j = tau j :=
    beq_iff_eq.mp (allRangeAuxG_mem 11 0 1024 _ (by decide) tauNat_matches_tau j (Nat.zero_le _) hj1024)
  unfold weightClearedW weightFixedNat
  dsimp only
  rw [htau]
  fin_cases kind
  · simp only [Fin.val_zero, map_mul, MvPolynomial.eval_C, hD0, hD1]
    split_ifs <;> simp
  · simp only [Fin.val_one, map_mul, hD0, hD1]
    rw [eqNat_wideE (tau j) witAlpha aVarW rfl (fun c => by fin_cases c <;> simp [aVarW, witC15, witAlpha]),
        mul_assoc, mul_comm _ (D0 * D1)]
  · simp only [Fin.val_two, map_mul, hD0, hD1]
    rw [eqNat_wideE (tau j) witSuccAlpha succPointW rfl witSuccAlpha_eval,
        mul_assoc, mul_comm _ (D0 * D1)]
  · simp only [show (⟨3, by omega⟩ : Fin 7).val = 3 from rfl, map_mul, hD0, hD1]
    rw [eqNat_wideE (tau j) witXor12Alpha xor12PointW rfl witXor12Alpha_eval,
        mul_assoc, mul_comm _ (D0 * D1)]
  · simp only [show (⟨4, by omega⟩ : Fin 7).val = 4 from rfl, map_mul, hD0, hD1]
    have hex : MvPolynomial.eval witC15 (extraPolyW j) =
        ((if j < 28 then TailCert.powP 10 j else if j < 56 then TailCert.powP 11 (j - 28) else 0 : ℕ) : WideE) := by
      unfold extraPolyW
      split_ifs <;> simp [aVarW, witC15, powP_wideE]
    rw [hex, mul_assoc, mul_comm _ (D0 * D1)]
  · simp only [show (⟨5, by omega⟩ : Fin 7).val = 5 from rfl, map_mul, hD1]
    rw [circleClearedW_eval maxK t0VarW witC15 j hj (by simp [t0VarW, witC15]; exact witT0_den_ne_zero)]
    simp only [t0VarW, MvPolynomial.eval_X, witC15, show ¬ (10 < 10) by omega, ↓reduceIte]
    rcases witCircle0_wideE with ⟨hzx, hzy, hcu⟩
    rw [← hzx, ← hzy, ← hcu, mulP_wideE, lineBasisNat_wideE (j / 4) witCu0 (by omega)]
    have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hm with h | h | h | h <;> simp only [h, mulP_wideE, Nat.cast_one] <;> rw [mul_right_comm]
  · simp only [show (⟨6, by omega⟩ : Fin 7).val = 6 from rfl, map_mul, hD0]
    rw [circleClearedW_eval maxK t1VarW witC15 j hj (by simp [t1VarW, witC15]; exact witT1_den_ne_zero)]
    simp only [t1VarW, MvPolynomial.eval_X, witC15, show ¬ (11 < 10) by omega, ↓reduceIte]
    rcases witCircle1_wideE with ⟨hzx, hzy, hcu⟩
    rw [← hzx, ← hzy, ← hcu, mulP_wideE, lineBasisNat_wideE (j / 4) witCu1 (by omega)]
    have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hm with h | h | h | h <;> simp only [h, mulP_wideE, Nat.cast_one] <;> rw [mul_right_comm, mul_comm D1 D0]

private theorem pubWClearedW_eval_wit (maxK : ℕ) (j : ℕ) (hj1024 : j < 1024) (hj : j / 4 ≤ maxK) :
    MvPolynomial.eval witC15 (pubWClearedW maxK j) =
      (1 + (witT0 : WideE) * (witT0 : WideE)) ^ (2 * maxK + 2) *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ (2 * maxK + 2) *
      ((pubWNat j : ℕ) : WideE) := by
  set D := (1 + (witT0 : WideE) * (witT0 : WideE)) ^ (2 * maxK + 2) *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ (2 * maxK + 2)
  have hw : ∀ kind : Fin 7, MvPolynomial.eval witC15 (weightClearedW maxK kind j) =
      D * ((weightFixedNat kind.val j : ℕ) : WideE) :=
    fun kind => weightClearedW_eval_wit maxK kind j hj1024 hj
  have hkap : MvPolynomial.eval witC15 kapVarW = (witKappa : WideE) := by
    simp [kapVarW, witC15]
  unfold pubWClearedW pubWNat
  rw [map_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [map_mul, map_pow, hkap, hw, Fin.val_zero, Fin.val_succ, Nat.zero_add, Nat.reduceAdd,
    pow_zero, one_mul, addP_wideE, mulP_wideE, powP_wideE]
  simp only [mul_left_comm _ D, ← mul_add, add_assoc]

private theorem perm4_vals :
    (![0, 3, 2, 1] : Fin 4 → ℕ) 0 = 0 ∧
    (![0, 3, 2, 1] : Fin 4 → ℕ) 1 = 3 ∧
    (![0, 3, 2, 1] : Fin 4 → ℕ) 2 = 2 ∧
    (![0, 3, 2, 1] : Fin 4 → ℕ) 3 = 1 := by decide

private theorem foldWClearedW_eval_wit (maxK : ℕ) (j : ℕ) (hj256 : j < 256) (hj : j ≤ maxK) :
    MvPolynomial.eval witC15 (foldWClearedW maxK j) =
      (1 + (witT0 : WideE) * (witT0 : WideE)) ^ (2 * maxK + 2) *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ (2 * maxK + 2) *
      ((foldWNat j : ℕ) : WideE) := by
  have ha0 : MvPolynomial.eval witC15 a0VarW = (witAlpha0 : WideE) := by simp [a0VarW, witC15]
  unfold foldWClearedW foldWNat
  rw [map_mul, MvPolynomial.eval_C, map_sum, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    perm4_vals.1, perm4_vals.2.1, perm4_vals.2.2.1, perm4_vals.2.2.2,
    map_mul, map_pow, ha0,
    pubWClearedW_eval_wit maxK (4 * j + 0) (by omega) (by omega),
    pubWClearedW_eval_wit maxK (4 * j + 1) (by omega) (by omega),
    pubWClearedW_eval_wit maxK (4 * j + 2) (by omega) (by omega),
    pubWClearedW_eval_wit maxK (4 * j + 3) (by omega) (by omega),
    mulP_wideE, addP_wideE, powP_wideE, inv4_wideE]
  simp only [mul_assoc ((1 + (witT0 : WideE) * (witT0 : WideE)) ^ (2 * maxK + 2) *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ (2 * maxK + 2)),
    ← mul_add, mul_left_comm (4 : WideE)⁻¹, mul_comm (4 : WideE)⁻¹, add_assoc]

private theorem tailColClearedW_eval_wit_lt14 (maxK : ℕ) (j : ℕ) (hj1024 : j < 1024)
    (hj : j / 4 ≤ maxK) (k : Fin 21) (hk : k.val < 14) :
    MvPolynomial.eval witC15 (tailColClearedW maxK j k) =
      (1 + (witT0 : WideE) * (witT0 : WideE)) ^ (2 * maxK + 2) *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ (2 * maxK + 2) *
      ((tailColNat j k.val : ℕ) : WideE) := by
  set D := (1 + (witT0 : WideE) * (witT0 : WideE)) ^ (2 * maxK + 2) *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ (2 * maxK + 2)
  unfold tailColClearedW tailColNat
  by_cases h7 : k.val < 7
  · rw [dite_eq_left h7, ite_eq_left h7]
    exact weightClearedW_eval_wit maxK ⟨k.val, h7⟩ j hj1024 hj
  · rw [dite_eq_right h7, ite_eq_left hk, ite_eq_right h7, ite_eq_left hk]
    rw [map_mul, MvPolynomial.eval_C, map_sum, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      perm4_vals.1, perm4_vals.2.1, perm4_vals.2.2.1, perm4_vals.2.2.2, addP_wideE]
    have hterm : ∀ (t : ℕ) (ht : t < 4) (p : ℕ),
        (4 : WideE)⁻¹ * MvPolynomial.eval witC15 (if k.val = 7 + j % 4 + p then pubWClearedW maxK (4 * (j / 4) + t) else 0) =
          D * ((if (k.val == 7 + j % 4 + p) = true then TailCert.mulP (pubWNat (4 * (j / 4) + t)) inv4Nat else 0 : ℕ) : WideE) := by
      intro t ht p
      by_cases he : k.val = 7 + j % 4 + p
      · have hbe : (k.val == 7 + j % 4 + p) = true := beq_iff_eq.mpr he
        rw [ite_eq_left he, ite_eq_left hbe, pubWClearedW_eval_wit maxK (4 * (j / 4) + t) (by omega) (by omega),
            mulP_wideE, inv4_wideE, mul_left_comm (4 : WideE)⁻¹ D, mul_comm (4 : WideE)⁻¹]
      · have hbe : ¬ (k.val == 7 + j % 4 + p) = true := by rw [beq_iff_eq]; exact he
        rw [ite_eq_right he, ite_eq_right hbe, map_zero, mul_zero, Nat.cast_zero, mul_zero]
    rw [mul_add, mul_add, mul_add,
        hterm 0 (by decide) 0, hterm 1 (by decide) 3, hterm 2 (by decide) 2, hterm 3 (by decide) 1]
    simp only [permNat, ← mul_add, add_assoc]

private theorem tailColClearedW_eval_wit_all (maxK : ℕ) (j : ℕ) (hj1024 : j < 1024)
    (hj : 4 * (j / 16) + 3 ≤ maxK) (k : Fin 21) :
    MvPolynomial.eval witC15 (tailColClearedW maxK j k) =
      (1 + (witT0 : WideE) * (witT0 : WideE)) ^ (2 * maxK + 2) *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ (2 * maxK + 2) *
      ((tailColNat j k.val : ℕ) : WideE) := by
  by_cases hk : k.val < 14
  · exact tailColClearedW_eval_wit_lt14 maxK j hj1024 (by omega) k hk
  · set D := (1 + (witT0 : WideE) * (witT0 : WideE)) ^ (2 * maxK + 2) *
        (1 + (witT1 : WideE) * (witT1 : WideE)) ^ (2 * maxK + 2)
    have ha0 : MvPolynomial.eval witC15 a0VarW = (witAlpha0 : WideE) := by simp [a0VarW, witC15]
    unfold tailColClearedW tailColNat
    have h7 : ¬ k.val < 7 := by omega
    rw [dite_eq_right h7, ite_eq_right hk, ite_eq_right h7, ite_eq_right hk]
    rw [map_mul, MvPolynomial.eval_C, map_sum, Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      perm4_vals.1, perm4_vals.2.1, perm4_vals.2.2.1, perm4_vals.2.2.2, addP_wideE]
    have hterm : ∀ (t : ℕ) (ht : t < 4) (p : ℕ),
        (4 : WideE)⁻¹ * MvPolynomial.eval witC15 (if k.val = 14 + (j / 4) % 4 + p then
            foldWClearedW maxK (4 * (j / 16) + t) * a0VarW ^ (j % 4) else 0) =
          D * ((if (k.val == 14 + (j / 4) % 4 + p) = true then
              TailCert.mulP (TailCert.mulP (foldWNat (4 * (j / 16) + t)) (TailCert.powP witAlpha0 (j % 4))) inv4Nat
            else 0 : ℕ) : WideE) := by
      intro t ht p
      by_cases he : k.val = 14 + (j / 4) % 4 + p
      · have hbe : (k.val == 14 + (j / 4) % 4 + p) = true := beq_iff_eq.mpr he
        rw [ite_eq_left he, ite_eq_left hbe, map_mul, map_pow, ha0,
            foldWClearedW_eval_wit maxK (4 * (j / 16) + t) (by omega) (by omega),
            mulP_wideE, mulP_wideE, powP_wideE, inv4_wideE,
            mul_assoc D, mul_left_comm (4 : WideE)⁻¹ D, mul_comm (4 : WideE)⁻¹]
      · have hbe : ¬ (k.val == 14 + (j / 4) % 4 + p) = true := by rw [beq_iff_eq]; exact he
        rw [ite_eq_right he, ite_eq_right hbe, map_zero, mul_zero, Nat.cast_zero, mul_zero]
    rw [mul_add, mul_add, mul_add,
        hterm 0 (by decide) 0, hterm 1 (by decide) 3, hterm 2 (by decide) 2, hterm 3 (by decide) 1]
    simp only [permNat, ← mul_add, add_assoc]

private theorem famTailClearedW_fam0_eval_wit (channel : Fin 3) (d : ℕ) (hd : d ≤ 64)
    (k : Fin 21) (hk : k.val < 14) :
    MvPolynomial.eval witC15 (famTailClearedW 64 0 channel d k) =
      (1 + (witT0 : WideE) * (witT0 : WideE)) ^ 130 *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ 130 *
      ((famTailNat 0 channel.val d k.val : ℕ) : WideE) := by
  unfold famTailClearedW famTailNat
  dsimp only
  simp only [↓reduceIte, beq_self_eq_true, map_sub, map_mul, map_pow, subP_wideE, mulP_wideE, powP_wideE]
  have ha0 : MvPolynomial.eval witC15 a0VarW = (witAlpha0 : WideE) := by simp [a0VarW, witC15]
  rw [ha0,
      tailColClearedW_eval_wit_lt14 64 ((4 * d + (channel.val + 1)) % 1024) (by omega) (by omega) k hk,
      tailColClearedW_eval_wit_lt14 64 ((4 * d) % 1024) (by omega) (by omega) k hk,
      mul_left_comm ((witAlpha0 : WideE) ^ (channel.val + 1)), ← mul_sub]

private theorem famTailClearedW_fam1_eval_wit (channel : Fin 3) (d : ℕ) (hd : d ≤ 23) (k : Fin 21) :
    MvPolynomial.eval witC15 (famTailClearedW 95 1 channel d k) =
      (1 + (witT0 : WideE) * (witT0 : WideE)) ^ 192 *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ 192 *
      ((famTailNat 1 channel.val d k.val : ℕ) : WideE) := by
  unfold famTailClearedW famTailNat
  dsimp only
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, show ((1 : ℕ) == 0) = false by decide,
    Bool.false_eq_true, map_sub, map_mul, map_pow, subP_wideE, mulP_wideE, powP_wideE]
  have ha1 : MvPolynomial.eval witC15 a1VarW = (witAlpha1 : WideE) := by simp [a1VarW, witC15]
  rw [ha1,
      tailColClearedW_eval_wit_all 95 ((16 * d + 4 * (channel.val + 1)) % 1024) (by omega) (by omega) k,
      tailColClearedW_eval_wit_all 95 ((16 * d) % 1024) (by omega) (by omega) k,
      mul_left_comm ((witAlpha1 : WideE) ^ (channel.val + 1)), ← mul_sub]

/-- `remLineCoeff WideE 22 c22InvW d` evaluated at `witU22` equals `coeffList d` for `d ∈ {22,23,24,25,64}`. -/
private theorem remLineCoeff_eval_witU22 (d : ℕ)
    (hd : d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 ∨ d = 64) (i : Fin 22) :
    MvPolynomial.eval witU22 (remLineCoeff WideE 22 c22InvW d i) =
      (((coeffList d).getD i.val 0 : ℕ) : WideE) := by
  let M0W : Matrix (Fin 22) (Fin 22) WideE :=
    Matrix.of fun q j => (((m0Row q.val).getD j.val 0 : ℕ) : WideE)
  let M0InvW : Matrix (Fin 22) (Fin 22) WideE :=
    Matrix.of fun j q => (((m0InvRow j.val).getD q.val 0 : ℕ) : WideE)
  have hM0_mul : M0W * M0InvW = 1 := by
    apply Matrix.ext; intro q j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hq := tailAllRange_mem 22 _ m0_mul_inv_ok q.val q.isLt
    have hj := beq_iff_eq.mp (tailAllRange_mem 22 _ hq j.val j.isLt)
    have hTj := tailAllRange_mem 22 _ m0_invT_ok j.val j.isLt
    have hlen_q := decide_eq_true_eq.mp (allRangeAuxG_mem 6 0 22 _ (by decide) m0_lens_ok q.val (Nat.zero_le _) q.isLt)
    have hlen_j := decide_eq_true_eq.mp (allRangeAuxG_mem 6 0 22 _ (by decide) m0_lens_ok j.val (Nat.zero_le _) j.isLt)
    have hdot := dotMod_wideE (m0Row q.val) (m0InvTRow j.val) hlen_q.1 hlen_j.2.2
    rw [hj] at hdot
    have hsum_eq : ∑ k : Fin 22, M0W q k * M0InvW k j =
        ∑ k : Fin 22, (((m0Row q.val).getD k.val 0 : ℕ) : WideE) * (((m0InvTRow j.val).getD k.val 0 : ℕ) : WideE) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hTk := beq_iff_eq.mp (tailAllRange_mem 22 _ hTj k.val k.isLt)
      simp only [M0W, M0InvW, Matrix.of_apply, ← hTk]
    rw [hsum_eq, ← hdot]
    by_cases hqj : q = j
    · subst hqj; simp
    · have hne : (q.val == j.val) = false := by rw [beq_eq_false_iff_ne]; exact fun h => hqj (Fin.ext h)
      simp [hqj, hne]
  have hM0_det : M0W.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hM0_mul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hM0_eq : ∀ q j : Fin 22, M0W q j = (lineBasisPoly WideE j.val).eval (witU22 q) := by
    intro q j
    have hq := tailAllRange_mem 22 _ m0_matches_lineBasis_ok q.val q.isLt
    have hj := beq_iff_eq.mp (tailAllRange_mem 22 _ hq j.val j.isLt)
    simp only [M0W, Matrix.of_apply, hj, lineBasisPoly_eval, witU22]
    exact lineBasisNat_wideE j.val (2 + q.val) (by omega)
  have hrem := remLineCoeff_interp_eq (K := WideE) 22 (by decide) c22InvW c22InvW_right_inv
    witU22 d M0W hM0_eq hM0_det
  have hcl_ok : TailCert.allRange 22 (fun q =>
      TailCert.dotMod (m0Row q) (coeffList d) == TailCert.lineBasisNat d (2 + q)) = true ∧
      (coeffList d).length = 22 := by
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨coeffList_22_ok, coeffList_lens_ok.1⟩
    · exact ⟨coeffList_23_ok, coeffList_lens_ok.2.1⟩
    · exact ⟨coeffList_24_ok, coeffList_lens_ok.2.2.1⟩
    · exact ⟨coeffList_25_ok, coeffList_lens_ok.2.2.2.1⟩
    · exact ⟨coeffList_64_ok, coeffList_lens_ok.2.2.2.2⟩
  have hmul_cl : M0W.mulVec (fun k : Fin 22 => (((coeffList d).getD k.val 0 : ℕ) : WideE)) =
      fun q : Fin 22 => (lineBasisPoly WideE d).eval (witU22 q) := by
    funext q
    have hq := beq_iff_eq.mp (tailAllRange_mem 22 _ hcl_ok.1 q.val q.isLt)
    have hlen_q := decide_eq_true_eq.mp (allRangeAuxG_mem 6 0 22 _ (by decide) m0_lens_ok q.val (Nat.zero_le _) q.isLt)
    have hdot := dotMod_wideE (m0Row q.val) (coeffList d) hlen_q.1 hcl_ok.2
    rw [hq, lineBasisNat_wideE d (2 + q.val) (by omega)] at hdot
    rw [lineBasisPoly_eval]
    simpa [M0W, Matrix.mulVec, dotProduct, witU22] using hdot.symm
  have hcl_eq : (fun k : Fin 22 => (((coeffList d).getD k.val 0 : ℕ) : WideE)) =
      M0W⁻¹.mulVec (fun q => (lineBasisPoly WideE d).eval (witU22 q)) := by
    rw [← hmul_cl, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM0_det),
        Matrix.one_mulVec]
  rw [← congrFun hrem i, ← congrFun hcl_eq i]

private theorem redTailNat_wideE (fam chIdx d k : ℕ) (hlen : (coeffList d).length = 22) :
    ((redTailNat fam chIdx d k : ℕ) : WideE) =
      ((famTailNat fam chIdx d k : ℕ) : WideE) -
        ∑ i : Fin 22, (((coeffList d).getD i.val 0 : ℕ) : WideE) * ((famTailNat fam chIdx i.val k : ℕ) : WideE) := by
  have haux : ∀ (cs : List ℕ) (idx acc : ℕ),
      ((redTailNatAux fam chIdx d k cs idx acc : ℕ) : WideE) =
        (acc : WideE) - ∑ j : Fin cs.length,
          (((cs.getD j.val 0 : ℕ) : WideE) * ((famTailNat fam chIdx (idx + j.val) k : ℕ) : WideE)) := by
    intro cs
    induction cs with
    | nil => intro idx acc; simp [redTailNatAux]
    | cons c cs ih =>
      intro idx acc
      unfold redTailNatAux
      rw [ih (idx + 1) _, subP_wideE, mulP_wideE]
      simp only [List.length_cons]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
      have hshift : ∀ j : Fin cs.length, idx + 1 + j.val = idx + (j.val + 1) := fun j => by omega
      simp_rw [hshift]
      abel
  unfold redTailNat
  rw [haux (coeffList d) 0 (famTailNat fam chIdx d k)]
  refine congrArg (((famTailNat fam chIdx d k : ℕ) : WideE) - ·) ?_
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
  simp only [Nat.zero_add]
  rfl

private theorem v0Entry0Poly_ne_zero : v0Entry0Poly ≠ 0 := by
  intro h0
  have hev : MvPolynomial.eval (Sum.elim witU22 witC15) v0Entry0Poly = 0 := by
    rw [h0, map_zero]
  have hfam0 : ∀ d : ℕ, d < 256 →
      MvPolynomial.eval witC15 (fam0Row0Poly d) = ((famTailNat 0 0 d 0 : ℕ) : WideE) := by
    intro d hd
    have htau1 : tauNat ((4 * d + 1) % 1024) = tau ((4 * d + 1) % 1024) :=
      beq_iff_eq.mp (allRangeAuxG_mem 11 0 1024 _ (by decide) tauNat_matches_tau _ (Nat.zero_le _) (by omega))
    have htau0 : tauNat ((4 * d) % 1024) = tau ((4 * d) % 1024) :=
      beq_iff_eq.mp (allRangeAuxG_mem 11 0 1024 _ (by decide) tauNat_matches_tau _ (Nat.zero_le _) (by omega))
    unfold fam0Row0Poly famTailNat tailColNat weightFixedNat
    dsimp only
    simp only [↓reduceIte, beq_self_eq_true, show (0 : ℕ) < 7 by decide, Nat.zero_add,
      map_sub, map_mul, MvPolynomial.eval_C, a0VarW, MvPolynomial.eval_X, witC15,
      show ¬ (13 < 10) by omega, subP_wideE, mulP_wideE, powP_wideE, pow_one, htau1, htau0]
    by_cases h1 : isInactiveNat (tau ((4 * d + 1) % 1024)) = true <;>
    by_cases h2 : isInactiveNat (tau ((4 * d) % 1024)) = true <;>
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Nat.cast_one, Nat.cast_zero]
  have heval_eq : MvPolynomial.eval (Sum.elim witU22 witC15) v0Entry0Poly =
      ((redTailNat 0 0 22 0 : ℕ) : WideE) := by
    unfold v0Entry0Poly
    simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_rename]
    have hL : Sum.elim witU22 witC15 ∘ Sum.inl = witU22 := rfl
    have hR : Sum.elim witU22 witC15 ∘ Sum.inr = witC15 := rfl
    rw [hL, hR, hfam0 22 (by decide), redTailNat_wideE 0 0 22 0 coeffList_lens_ok.1]
    refine congrArg (((famTailNat 0 0 22 0 : ℕ) : WideE) - ·) ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [remLineCoeff_eval_witU22 22 (Or.inl rfl) i, hfam0 i.val (by omega)]
  rw [heval_eq, v0_entry0_ok] at hev
  have h1 : ((1475049695 : ℕ) : M31) = 0 :=
    (map_eq_zero_iff m31ToW (RingHom.injective m31ToW)).mp (by rw [← natCast_wideE_eq_m31]; exact hev)
  have hval := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_zero] at hval
  exact v0_entry0_ne_zero hval

private theorem a0Poly_det_ne_zero : a0Poly.det ≠ 0 := by
  intro h0
  have hev : MvPolynomial.eval (Sum.elim witU22 witC15) a0Poly.det = 0 := by
    rw [h0, map_zero]
  set D : WideE := (1 + (witT0 : WideE) * (witT0 : WideE)) ^ 130 *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ 130
  let A0W : Matrix (Fin 12) (Fin 12) WideE :=
    Matrix.of fun i j => (((a0Row i.val).getD j.val 0 : ℕ) : WideE)
  let A0InvW : Matrix (Fin 12) (Fin 12) WideE :=
    Matrix.of fun i j => (((a0InvRow i.val).getD j.val 0 : ℕ) : WideE)
  have hmul : A0W * A0InvW = 1 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hi := tailAllRange_mem 12 _ a0_mul_inv_ok i.val i.isLt
    have hj := beq_iff_eq.mp (tailAllRange_mem 12 _ hi j.val j.isLt)
    have hTj := tailAllRange_mem 12 _ a0_invT_ok j.val j.isLt
    have hlen_i := decide_eq_true_eq.mp (allRangeAuxG_mem 5 0 12 _ (by decide) a0_lens_ok i.val (Nat.zero_le _) i.isLt)
    have hlen_j := decide_eq_true_eq.mp (allRangeAuxG_mem 5 0 12 _ (by decide) a0_lens_ok j.val (Nat.zero_le _) j.isLt)
    have hdot := dotMod_wideE (a0Row i.val) (a0InvTRow j.val) hlen_i.1 hlen_j.2.2
    rw [hj] at hdot
    have hsum_eq : ∑ k : Fin 12, A0W i k * A0InvW k j =
        ∑ k : Fin 12, (((a0Row i.val).getD k.val 0 : ℕ) : WideE) * (((a0InvTRow j.val).getD k.val 0 : ℕ) : WideE) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hTk := beq_iff_eq.mp (tailAllRange_mem 12 _ hTj k.val k.isLt)
      simp only [A0W, A0InvW, Matrix.of_apply, ← hTk]
    rw [hsum_eq, ← hdot]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i.val == j.val) = false := by rw [beq_eq_false_iff_ne]; exact fun h => hij (Fin.ext h)
      simp [hij, hne]
  have hA0_det : A0W.det ≠ 0 := by
    intro hd
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hd, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hmatch : ∀ (i j : Fin 12),
      (a0Row i.val).getD j.val 0 = redTailNat 0 (cols0Ch j.val) (cols0D j.val) (row0Fin i).val := by
    intro i j
    have hi : TailCert.allRange 12 (fun jj =>
        (a0Row i.val).getD jj 0 == redTailNat 0 (cols0Ch jj) (cols0D jj) (row0Fin i).val) = true := by
      fin_cases i
      · exact a0_match_row_0
      · exact a0_match_row_1
      · exact a0_match_row_2
      · exact a0_match_row_3
      · exact a0_match_row_4
      · exact a0_match_row_5
      · exact a0_match_row_6
      · exact a0_match_row_7
      · exact a0_match_row_8
      · exact a0_match_row_9
      · exact a0_match_row_10
      · exact a0_match_row_11
    exact beq_iff_eq.mp (tailAllRange_mem 12 _ hi j.val j.isLt)
  have hmat : a0Poly.map (MvPolynomial.eval (Sum.elim witU22 witC15)) =
      ((1 + (witT0 : WideE) * (witT0 : WideE)) ^ 130 *
       (1 + (witT1 : WideE) * (witT1 : WideE)) ^ 130) • A0W := by
    apply Matrix.ext; intro i j
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [a0Poly, A0W, Matrix.of_apply, hmatch i j]
    have hd_cases := decide_eq_true_eq.mp
      (allRangeAuxG_mem 5 0 12 _ (by decide) tailCert_d_cases_0 j.val (Nat.zero_le _) j.isLt)
    have hcl_len : (coeffList (cols0D j.val)).length = 22 := by
      rcases hd_cases with h | h | h | h | h <;> rw [h]
      · exact coeffList_lens_ok.1
      · exact coeffList_lens_ok.2.1
      · exact coeffList_lens_ok.2.2.1
      · exact coeffList_lens_ok.2.2.2.1
      · exact coeffList_lens_ok.2.2.2.2
    unfold redTailClearedPoly
    simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_rename]
    have hL : Sum.elim witU22 witC15 ∘ Sum.inl = witU22 := rfl
    have hR : Sum.elim witU22 witC15 ∘ Sum.inr = witC15 := rfl
    have hterm0 := famTailClearedW_fam0_eval_wit (col0ChFin j) (cols0D j.val) (col0D_le64 j) (row0Fin i) (row0Fin_lt14 i)
    have hsum : ∑ idx : Fin 22,
        MvPolynomial.eval witU22 (remLineCoeff WideE 22 c22InvW (cols0D j.val) idx) *
          MvPolynomial.eval witC15 (famTailClearedW 64 0 (col0ChFin j) idx.val (row0Fin i)) =
        ((1 + (witT0 : WideE) * (witT0 : WideE)) ^ 130 *
         (1 + (witT1 : WideE) * (witT1 : WideE)) ^ 130) *
        ∑ idx : Fin 22,
          (((coeffList (cols0D j.val)).getD idx.val 0 : ℕ) : WideE) *
            ((famTailNat 0 (cols0Ch j.val) idx.val (row0Fin i).val : ℕ) : WideE) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [remLineCoeff_eval_witU22 (cols0D j.val) hd_cases idx,
          famTailClearedW_fam0_eval_wit (col0ChFin j) idx.val (by omega) (row0Fin i) (row0Fin_lt14 i),
          mul_left_comm]
      rfl
    rw [hL, hR, redTailNat_wideE 0 (cols0Ch j.val) (cols0D j.val) (row0Fin i).val hcl_len,
        hterm0, hsum, ← mul_sub]
    rfl
  rw [RingHom.map_det (MvPolynomial.eval (Sum.elim witU22 witC15)) a0Poly,
      show (MvPolynomial.eval (Sum.elim witU22 witC15)).mapMatrix a0Poly =
        a0Poly.map (MvPolynomial.eval (Sum.elim witU22 witC15)) from rfl,
      hmat, Matrix.det_smul, Fintype.card_fin] at hev
  have hDne : (1 + (witT0 : WideE) * (witT0 : WideE)) ^ 130 *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ 130 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 130 witT0_den_ne_zero) (pow_ne_zero 130 witT1_den_ne_zero)
  have hpowne : ((1 + (witT0 : WideE) * (witT0 : WideE)) ^ 130 *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ 130) ^ 12 ≠ 0 := pow_ne_zero 12 hDne
  rcases mul_eq_zero.mp hev with h1 | h2
  · exact hpowne h1
  · exact hA0_det h2

private theorem a1Poly_det_ne_zero : a1Poly.det ≠ 0 := by
  intro h0
  have hev : MvPolynomial.eval (Sum.elim witU22 witC15) a1Poly.det = 0 := by
    rw [h0, map_zero]
  set D : WideE := (1 + (witT0 : WideE) * (witT0 : WideE)) ^ 192 *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ 192
  let A1W : Matrix (Fin 6) (Fin 6) WideE :=
    Matrix.of fun i j => (((a1Row i.val).getD j.val 0 : ℕ) : WideE)
  let A1InvW : Matrix (Fin 6) (Fin 6) WideE :=
    Matrix.of fun i j => (((a1InvRow i.val).getD j.val 0 : ℕ) : WideE)
  have hmul : A1W * A1InvW = 1 := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hi := tailAllRange_mem 6 _ a1_mul_inv_ok i.val i.isLt
    have hj := beq_iff_eq.mp (tailAllRange_mem 6 _ hi j.val j.isLt)
    have hTj := tailAllRange_mem 6 _ a1_invT_ok j.val j.isLt
    have hlen_i := decide_eq_true_eq.mp (allRangeAuxG_mem 4 0 6 _ (by decide) a1_lens_ok i.val (Nat.zero_le _) i.isLt)
    have hlen_j := decide_eq_true_eq.mp (allRangeAuxG_mem 4 0 6 _ (by decide) a1_lens_ok j.val (Nat.zero_le _) j.isLt)
    have hdot := dotMod_wideE (a1Row i.val) (a1InvTRow j.val) hlen_i.1 hlen_j.2.2
    rw [hj] at hdot
    have hsum_eq : ∑ k : Fin 6, A1W i k * A1InvW k j =
        ∑ k : Fin 6, (((a1Row i.val).getD k.val 0 : ℕ) : WideE) * (((a1InvTRow j.val).getD k.val 0 : ℕ) : WideE) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hTk := beq_iff_eq.mp (tailAllRange_mem 6 _ hTj k.val k.isLt)
      simp only [A1W, A1InvW, Matrix.of_apply, ← hTk]
    rw [hsum_eq, ← hdot]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i.val == j.val) = false := by rw [beq_eq_false_iff_ne]; exact fun h => hij (Fin.ext h)
      simp [hij, hne]
  have hA1_det : A1W.det ≠ 0 := by
    intro hd
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hd, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hmatch : ∀ (i j : Fin 6),
      (a1Row i.val).getD j.val 0 = redTailNat 1 (cols1Ch j.val) (cols1D j.val) (row1Fin i).val := by
    intro i j
    have hi : TailCert.allRange 6 (fun jj =>
        (a1Row i.val).getD jj 0 == redTailNat 1 (cols1Ch jj) (cols1D jj) (row1Fin i).val) = true := by
      fin_cases i
      · exact a1_match_row_0
      · exact a1_match_row_1
      · exact a1_match_row_2
      · exact a1_match_row_3
      · exact a1_match_row_4
      · exact a1_match_row_5
    exact beq_iff_eq.mp (tailAllRange_mem 6 _ hi j.val j.isLt)
  have hmat : a1Poly.map (MvPolynomial.eval (Sum.elim witU22 witC15)) =
      ((1 + (witT0 : WideE) * (witT0 : WideE)) ^ 192 *
       (1 + (witT1 : WideE) * (witT1 : WideE)) ^ 192) • A1W := by
    apply Matrix.ext; intro i j
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [a1Poly, A1W, Matrix.of_apply, hmatch i j]
    have hd_cases := decide_eq_true_eq.mp
      (allRangeAuxG_mem 4 0 6 _ (by decide) tailCert_d_cases_1 j.val (Nat.zero_le _) j.isLt)
    have hd5 : cols1D j.val = 22 ∨ cols1D j.val = 23 ∨ cols1D j.val = 24 ∨ cols1D j.val = 25 ∨ cols1D j.val = 64 := by
      rcases hd_cases with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hcl_len : (coeffList (cols1D j.val)).length = 22 := by
      rcases hd_cases with h | h <;> rw [h]
      · exact coeffList_lens_ok.1
      · exact coeffList_lens_ok.2.1
    unfold redTailClearedPoly
    simp only [map_sub, map_sum, map_mul, MvPolynomial.eval_rename]
    have hL : Sum.elim witU22 witC15 ∘ Sum.inl = witU22 := rfl
    have hR : Sum.elim witU22 witC15 ∘ Sum.inr = witC15 := rfl
    have hterm0 := famTailClearedW_fam1_eval_wit (col1ChFin j) (cols1D j.val) (col1D_le23 j) (row1Fin i)
    have hsum : ∑ idx : Fin 22,
        MvPolynomial.eval witU22 (remLineCoeff WideE 22 c22InvW (cols1D j.val) idx) *
          MvPolynomial.eval witC15 (famTailClearedW 95 1 (col1ChFin j) idx.val (row1Fin i)) =
        ((1 + (witT0 : WideE) * (witT0 : WideE)) ^ 192 *
         (1 + (witT1 : WideE) * (witT1 : WideE)) ^ 192) *
        ∑ idx : Fin 22,
          (((coeffList (cols1D j.val)).getD idx.val 0 : ℕ) : WideE) *
            ((famTailNat 1 (cols1Ch j.val) idx.val (row1Fin i).val : ℕ) : WideE) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [remLineCoeff_eval_witU22 (cols1D j.val) hd5 idx,
          famTailClearedW_fam1_eval_wit (col1ChFin j) idx.val (by omega) (row1Fin i),
          mul_left_comm]
      rfl
    rw [hL, hR, redTailNat_wideE 1 (cols1Ch j.val) (cols1D j.val) (row1Fin i).val hcl_len,
        hterm0, hsum, ← mul_sub]
    rfl
  rw [RingHom.map_det (MvPolynomial.eval (Sum.elim witU22 witC15)) a1Poly,
      show (MvPolynomial.eval (Sum.elim witU22 witC15)).mapMatrix a1Poly =
        a1Poly.map (MvPolynomial.eval (Sum.elim witU22 witC15)) from rfl,
      hmat, Matrix.det_smul, Fintype.card_fin] at hev
  have hDne : (1 + (witT0 : WideE) * (witT0 : WideE)) ^ 192 *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ 192 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 192 witT0_den_ne_zero) (pow_ne_zero 192 witT1_den_ne_zero)
  have hpowne : ((1 + (witT0 : WideE) * (witT0 : WideE)) ^ 192 *
      (1 + (witT1 : WideE) * (witT1 : WideE)) ^ 192) ^ 6 ≠ 0 := pow_ne_zero 6 hDne
  rcases mul_eq_zero.mp hev with h1 | h2
  · exact hpowne h1
  · exact hA1_det h2

end WitnessCheck

/-! ## 6. Heterogeneous 2-Block Schwartz-Zippel Transport to `AttemptChallenge` -/

section TailSZ

private abbrev Chal15Carrier :=
  (Fin 10 → QM31) × (QM31 × QM31) × (WideE × WideE) × WideE

private abbrev UnusedTailCarrier := (QM31 × QM31) × WideE

private def attemptEquivTail :
    _root_.Equiv AttemptChallenge (UnusedTailCarrier × (Fin 22 ↪ Fin (4 * 65536)) × Chal15Carrier) where
  toFun x := (((x.lam, x.chi), x.gamma), x.queries, (x.alpha, (x.t0, x.t1), (x.kappa, x.alpha0), x.alpha1))
  invFun p :=
    { lam := p.1.1.1
      chi := p.1.1.2
      gamma := p.1.2
      queries := p.2.1
      alpha := p.2.2.1
      t0 := p.2.2.2.1.1
      t1 := p.2.2.2.1.2
      kappa := p.2.2.2.2.1.1
      alpha0 := p.2.2.2.2.1.2
      alpha1 := p.2.2.2.2.2 }
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨⟨⟨_, _⟩, _⟩, _, ⟨_, ⟨_, _⟩, ⟨_, _⟩, _⟩⟩; rfl

private def chal15ToVecGen {α β : Type*} (emb : α → β)
    (c : (Fin 10 → α) × (α × α) × (β × β) × β) : Fin 15 → β := fun i =>
  if h : i.val < 10 then emb (c.1 ⟨i.val, h⟩)
  else match i.val with
  | 10 => emb c.2.1.1
  | 11 => emb c.2.1.2
  | 12 => c.2.2.1.1
  | 13 => c.2.2.1.2
  | _ => c.2.2.2

private noncomputable def tailS2Gen {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (emb : α → β) : Fin 15 → Finset β := fun i =>
  if i.val < 12 then Finset.univ.image emb else Finset.univ

private abbrev chal15ToVec : Chal15Carrier → Fin 15 → WideE := chal15ToVecGen qm31ToW

private noncomputable abbrev tailS2 : Fin 15 → Finset WideE := tailS2Gen qm31ToW

private theorem chal15ToVecGen_injective {α β : Type*} (emb : α → β) (hemb : Function.Injective emb) :
    Function.Injective (chal15ToVecGen emb) := by
  intro c₁ c₂ h
  rcases c₁ with ⟨a1, ⟨t01, t11⟩, ⟨k1, a01⟩, a11⟩
  rcases c₂ with ⟨a2, ⟨t02, t12⟩, ⟨k2, a02⟩, a12⟩
  have ha : a1 = a2 := funext fun i => hemb (by simpa [chal15ToVecGen, i.isLt] using congrFun h ⟨i.val, by omega⟩)
  have ht0 : t01 = t02 := hemb (by simpa [chal15ToVecGen] using congrFun h ⟨10, by omega⟩)
  have ht1 : t11 = t12 := hemb (by simpa [chal15ToVecGen] using congrFun h ⟨11, by omega⟩)
  have hk : k1 = k2 := by simpa [chal15ToVecGen] using congrFun h ⟨12, by omega⟩
  have ha0 : a01 = a02 := by simpa [chal15ToVecGen] using congrFun h ⟨13, by omega⟩
  have ha1 : a11 = a12 := by simpa [chal15ToVecGen] using congrFun h ⟨14, by omega⟩
  subst ha ht0 ht1 hk ha0 ha1; rfl

private theorem card_filter_dec_irrel {α : Type*} [Fintype α] (P : α → Prop)
    (d₁ d₂ : DecidablePred P) :
    (@Finset.filter _ P d₁ Finset.univ).card = (@Finset.filter _ P d₂ Finset.univ).card := by
  congr 1; ext x; simp

private theorem card_filter_chal15_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β]
    (emb : α → β) (hemb : Function.Injective emb)
    (S1 : Finset β) (u : γ → Fin 22 → β) (hu : Function.Injective u)
    (hu_mem : ∀ q, u q ∈ Fintype.piFinset (fun _ : Fin 22 => S1))
    (Q : (Fin 22 → β) → (Fin 15 → β) → Prop)
    [DecidablePred (fun p : γ × ((Fin 10 → α) × (α × α) × (β × β) × β) => Q (u p.1) (chal15ToVecGen emb p.2))]
    [DecidablePred (fun p : (Fin 22 → β) × (Fin 15 → β) => Q p.1 p.2)] :
    (Finset.univ.filter (fun p : γ × ((Fin 10 → α) × (α × α) × (β × β) × β) =>
      Q (u p.1) (chal15ToVecGen emb p.2))).card ≤
      (((Fintype.piFinset (fun _ : Fin 22 => S1)) ×ˢ (Fintype.piFinset (tailS2Gen emb))).filter
        (fun p => Q p.1 p.2)).card := by
  have hmem : ∀ c : (Fin 10 → α) × (α × α) × (β × β) × β,
      chal15ToVecGen emb c ∈ Fintype.piFinset (tailS2Gen emb) := by
    intro c
    rw [Fintype.mem_piFinset]
    intro i
    unfold tailS2Gen chal15ToVecGen
    by_cases h10 : i.val < 10
    · rw [dite_eq_left h10, ite_eq_left (by omega)]
      exact Finset.mem_image_of_mem emb (Finset.mem_univ _)
    · rw [dite_eq_right h10]
      by_cases h12 : i.val < 12
      · rw [ite_eq_left h12]
        have hcases : i.val = 10 ∨ i.val = 11 := by omega
        rcases hcases with h | h <;> rw [h]
        · exact Finset.mem_image_of_mem emb (Finset.mem_univ _)
        · exact Finset.mem_image_of_mem emb (Finset.mem_univ _)
      · rw [ite_eq_right h12]
        exact Finset.mem_univ _
  let g : γ × ((Fin 10 → α) × (α × α) × (β × β) × β) → (Fin 22 → β) × (Fin 15 → β) :=
    fun p => (u p.1, chal15ToVecGen emb p.2)
  have hg : Function.Injective g := fun p₁ p₂ h =>
    Prod.ext (hu (congrArg Prod.fst h)) (chal15ToVecGen_injective emb hemb (congrArg Prod.snd h))
  calc (Finset.univ.filter (fun p : γ × ((Fin 10 → α) × (α × α) × (β × β) × β) =>
          Q (u p.1) (chal15ToVecGen emb p.2))).card
      = ((Finset.univ.filter (fun p : γ × ((Fin 10 → α) × (α × α) × (β × β) × β) =>
          Q (u p.1) (chal15ToVecGen emb p.2))).image g).card :=
        (Finset.card_image_of_injective _ hg).symm
    _ ≤ (((Fintype.piFinset (fun _ : Fin 22 => S1)) ×ˢ (Fintype.piFinset (tailS2Gen emb))).filter
          (fun p => Q p.1 p.2)).card := by
        refine Finset.card_le_card fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_product.mpr ⟨hu_mem p.1, hmem p.2⟩, hp.2⟩

private theorem sum_chal15_le_piFinset {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (emb : α → β) (hemb : Function.Injective emb) (f : (Fin 15 → β) → ℕ) :
    ∑ ch : (Fin 10 → α) × (α × α) × (β × β) × β, f (chal15ToVecGen emb ch) ≤
      ∑ b ∈ Fintype.piFinset (tailS2Gen emb), f b := by
  have hmem : ∀ c : (Fin 10 → α) × (α × α) × (β × β) × β,
      chal15ToVecGen emb c ∈ Fintype.piFinset (tailS2Gen emb) := by
    intro c
    rw [Fintype.mem_piFinset]
    intro i
    unfold tailS2Gen chal15ToVecGen
    by_cases h10 : i.val < 10
    · rw [dite_eq_left h10, ite_eq_left (by omega)]
      exact Finset.mem_image_of_mem emb (Finset.mem_univ _)
    · rw [dite_eq_right h10]
      by_cases h12 : i.val < 12
      · rw [ite_eq_left h12]
        have hcases : i.val = 10 ∨ i.val = 11 := by omega
        rcases hcases with h | h <;> rw [h]
        · exact Finset.mem_image_of_mem emb (Finset.mem_univ _)
        · exact Finset.mem_image_of_mem emb (Finset.mem_univ _)
      · rw [ite_eq_right h12]
        exact Finset.mem_univ _
  rw [← Finset.sum_image (f := f) (s := Finset.univ) (g := chal15ToVecGen emb)
      (fun _ _ _ _ h => chal15ToVecGen_injective emb hemb h)]
  exact Finset.sum_le_sum_of_subset fun b hb => by
    rcases Finset.mem_image.mp hb with ⟨ch, _, rfl⟩; exact hmem ch

private theorem tailS2_card_ge (i : Fin 15) : FieldInstance54.P ^ 4 ≤ (tailS2 i).card := by
  unfold tailS2 tailS2Gen
  split_ifs
  · rw [Finset.card_image_of_injective _ (RingHom.injective qm31ToW),
        Finset.card_univ, FieldInstance54.qm31_card]
  · rw [Finset.card_univ, FieldInstance54.wide_card]
    exact Nat.pow_le_pow_right (by decide : 0 < FieldInstance54.P) (by omega)

private theorem card_piFinset_tailS2 :
    (Fintype.piFinset tailS2).card = Fintype.card Chal15Carrier := by
  rw [Fintype.card_piFinset]
  have hL : ∏ i : Fin 15, (tailS2 i).card = (FieldInstance54.P ^ 4) ^ 12 * (FieldInstance54.P ^ 8) ^ 3 := by
    have hcard : ∀ i : Fin 15, (tailS2 i).card =
        if i.val < 12 then FieldInstance54.P ^ 4 else FieldInstance54.P ^ 8 := by
      intro i; unfold tailS2 tailS2Gen
      split_ifs
      · rw [Finset.card_image_of_injective _ (RingHom.injective qm31ToW),
            Finset.card_univ, FieldInstance54.qm31_card]
      · rw [Finset.card_univ, FieldInstance54.wide_card]
    simp_rw [hcard]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
    simp only [Fin.val_zero, Fin.val_succ, show (0 : ℕ) < 12 by decide, show (1 : ℕ) < 12 by decide,
      show (2 : ℕ) < 12 by decide, show (3 : ℕ) < 12 by decide, show (4 : ℕ) < 12 by decide,
      show (5 : ℕ) < 12 by decide, show (6 : ℕ) < 12 by decide, show (7 : ℕ) < 12 by decide,
      show (8 : ℕ) < 12 by decide, show (9 : ℕ) < 12 by decide, show (10 : ℕ) < 12 by decide,
      show (11 : ℕ) < 12 by decide, show ¬ (12 < 12) by decide, show ¬ (13 < 12) by decide,
      show ¬ (14 < 12) by decide, ↓reduceIte]
    ring
  rw [hL]
  simp only [Chal15Carrier, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    FieldInstance54.qm31_card, FieldInstance54.wide_card]
  ring

private theorem failFrac_of_queries_chal15
    (P : (Fin 22 ↪ Fin (4 * 65536)) → Chal15Carrier → Prop) :
    failFrac (fun x : AttemptChallenge =>
      P x.queries (x.alpha, (x.t0, x.t1), (x.kappa, x.alpha0), x.alpha1)) =
    failFrac (fun p : (Fin 22 ↪ Fin (4 * 65536)) × Chal15Carrier => P p.1 p.2) := by
  rw [← failFrac_equiv attemptEquivTail.symm]
  have h1 : failFrac (fun z : UnusedTailCarrier × (Fin 22 ↪ Fin (4 * 65536)) × Chal15Carrier =>
      P (attemptEquivTail.symm z).queries
        ((attemptEquivTail.symm z).alpha, ((attemptEquivTail.symm z).t0, (attemptEquivTail.symm z).t1),
         ((attemptEquivTail.symm z).kappa, (attemptEquivTail.symm z).alpha0), (attemptEquivTail.symm z).alpha1)) =
      failFrac (fun z : UnusedTailCarrier × (Fin 22 ↪ Fin (4 * 65536)) × Chal15Carrier => P z.2.1 z.2.2) :=
    failFrac_congr _ _ fun _ => Iff.rfl
  rw [h1]
  have : Nonempty UnusedTailCarrier := ⟨((0, 0), 0)⟩
  exact failFrac_prod_snd (A := UnusedTailCarrier) (B := (Fin 22 ↪ Fin (4 * 65536)) × Chal15Carrier)
    (fun p => P p.1 p.2)

private theorem chalVec15Of_eq (x : AttemptChallenge) :
    chalVec15Of x = chal15ToVec (x.alpha, (x.t0, x.t1), (x.kappa, x.alpha0), x.alpha1) := by
  funext i; unfold chalVec15Of chal15ToVec chal15ToVecGen PTOP.GuardModel.embed; rfl

private theorem failFrac_two_block_f0_gen
    {K L Q : Type*} [Fintype K] [Fintype L] [Fintype Q] [Field L] [DecidableEq L]
    (M N2 : ℕ) (hM : 22 ≤ M)
    (hQcard : Fintype.card Q = Nat.descFactorial M 22)
    (hKcard : Fintype.card K = N2) (hLcard : N2 ≤ Fintype.card L) (hN2pos_nat : 0 < N2)
    (hRatio : ((M : NNRat) ^ 22) / ((Nat.descFactorial M 22 : ℕ) : NNRat) ≤ (1001 : NNRat) / 1000)
    (emb : K → L) (hemb : Function.Injective emb)
    (f : Fin M → L) (hf : Function.Injective f)
    (qmap : Q → Fin 22 → Fin M) (hqmap : Function.Injective qmap)
    (P : MvPolynomial (Fin 22 ⊕ Fin 15) L) (d₁ d₂ : ℕ)
    (hd₁ : LeftDegLe d₁ P) (hd₂ : RightDegLe d₂ P) (hne : P ≠ 0)
    [d : DecidablePred (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
      MvPolynomial.eval (Sum.elim (fun i => f (qmap p.1 i)) (chal15ToVecGen emb p.2)) P = 0)] :
    @failFrac _ _ (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
      MvPolynomial.eval (Sum.elim (fun i => f (qmap p.1 i)) (chal15ToVecGen emb p.2)) P = 0) d ≤
      ((1001 : NNRat) / 1000) * ((d₁ : NNRat) / (M : NNRat) + (d₂ : NNRat) / (N2 : NNRat)) := by
  rw [failFrac_dec_irrel _ d (fun _ => inferInstance)]
  let S1 : Finset L := Finset.univ.image f
  have hS1 : S1.card = M := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hS2_ge : ∀ i : Fin 15, N2 ≤ (tailS2Gen emb i).card := by
    intro i; unfold tailS2Gen; split_ifs
    · rw [Finset.card_image_of_injective _ hemb, Finset.card_univ, hKcard]
    · rw [Finset.card_univ]; exact hLcard
  have hC2_eq : (Fintype.piFinset (tailS2Gen emb)).card =
      Fintype.card ((Fin 10 → K) × (K × K) × (L × L) × L) := by
    rw [Fintype.card_piFinset]
    have hcard : ∀ i : Fin 15, (tailS2Gen emb i).card =
        if i.val < 12 then Fintype.card K else Fintype.card L := by
      intro i; unfold tailS2Gen; split_ifs
      · rw [Finset.card_image_of_injective _ hemb, Finset.card_univ]
      · rw [Finset.card_univ]
    simp_rw [hcard]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
    simp only [Fin.val_zero, Fin.val_succ, show (0 : ℕ) < 12 by decide, show (1 : ℕ) < 12 by decide,
      show (2 : ℕ) < 12 by decide, show (3 : ℕ) < 12 by decide, show (4 : ℕ) < 12 by decide,
      show (5 : ℕ) < 12 by decide, show (6 : ℕ) < 12 by decide, show (7 : ℕ) < 12 by decide,
      show (8 : ℕ) < 12 by decide, show (9 : ℕ) < 12 by decide, show (10 : ℕ) < 12 by decide,
      show (11 : ℕ) < 12 by decide, show ¬ (12 < 12) by decide, show ¬ (13 < 12) by decide,
      show ¬ (14 < 12) by decide, ↓reduceIte,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hsz := sz_two_block_deg P hne d₁ d₂ hd₁ hd₂ (fun _ => S1) (tailS2Gen emb) M N2
    (fun _ => by rw [hS1]) hS2_ge
  have hcard_le : (Finset.univ.filter (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
      MvPolynomial.eval (Sum.elim (fun i => f (qmap p.1 i)) (chal15ToVecGen emb p.2)) P = 0)).card ≤
      (((Fintype.piFinset (fun _ : Fin 22 => S1)) ×ˢ (Fintype.piFinset (tailS2Gen emb))).filter
        (fun p => MvPolynomial.eval (Sum.elim p.1 p.2) P = 0)).card :=
    card_filter_chal15_le emb hemb S1 (fun q i => f (qmap q i))
      (fun q₁ q₂ h => hqmap (funext fun i => hf (congrFun h i)))
      (fun q => Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ⟨qmap q i, Finset.mem_univ _, rfl⟩)
      (fun a b => MvPolynomial.eval (Sum.elim a b) P = 0)
  unfold failFrac
  have hbox1 : (Fintype.piFinset (fun _ : Fin 22 => S1)).card = M ^ 22 := by
    rw [Fintype.card_piFinset]; simp [hS1]
  have htot : Fintype.card (Q × ((Fin 10 → K) × (K × K) × (L × L) × L)) =
      Nat.descFactorial M 22 * (Fintype.piFinset (tailS2Gen emb)).card := by
    rw [Fintype.card_prod, hQcard, hC2_eq]
  rw [htot]
  set N1 : NNRat := (M : NNRat)
  set N2Q : NNRat := (N2 : NNRat)
  set D22 : NNRat := (Nat.descFactorial M 22 : NNRat)
  set C2 : NNRat := ((Fintype.piFinset (tailS2Gen emb)).card : NNRat)
  have hN1pos : (0 : NNRat) < N1 := Nat.cast_pos.mpr (by omega)
  have hN2pos : (0 : NNRat) < N2Q := Nat.cast_pos.mpr hN2pos_nat
  have hDpos : (0 : NNRat) < D22 := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hM)
  have hC2pos : (0 : NNRat) < C2 := by
    have hKp : 0 < Fintype.card K := by omega
    have hLp : 0 < Fintype.card L := by omega
    have hcp : 0 < (Fintype.piFinset (tailS2Gen emb)).card := by
      rw [hC2_eq]; simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; positivity
    exact Nat.cast_pos.mpr hcp
  have hcomb : ((Finset.univ.filter (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
      MvPolynomial.eval (Sum.elim (fun i => f (qmap p.1 i)) (chal15ToVecGen emb p.2)) P = 0)).card : NNRat) * (N1 * N2Q) ≤
      ((d₁ : NNRat) * N2Q + (d₂ : NNRat) * N1) * (N1 ^ 22 * C2) := by
    have hnat := (Nat.mul_le_mul_right (M * N2) hcard_le).trans hsz
    rw [hbox1] at hnat
    have hq : (((Finset.univ.filter (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
        MvPolynomial.eval (Sum.elim (fun i => f (qmap p.1 i)) (chal15ToVecGen emb p.2)) P = 0)).card *
        (M * N2) : ℕ) : NNRat) ≤
        (((d₁ * N2 + d₂ * M) * (M ^ 22 * (Fintype.piFinset (tailS2Gen emb)).card) : ℕ) : NNRat) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, N1, N2Q, C2] using hq
  have hdiv : ((Finset.univ.filter (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
      MvPolynomial.eval (Sum.elim (fun i => f (qmap p.1 i)) (chal15ToVecGen emb p.2)) P = 0)).card : NNRat) /
      (D22 * C2) ≤
      (N1 ^ 22 / D22) * ((d₁ : NNRat) / N1 + (d₂ : NNRat) / N2Q) := by
    rw [div_le_iff₀ (mul_pos hDpos hC2pos)]
    have h1 := (le_div_iff₀ (mul_pos hN1pos hN2pos)).mpr hcomb
    have heq : (((d₁ : NNRat) * N2Q + (d₂ : NNRat) * N1) * (N1 ^ 22 * C2)) / (N1 * N2Q) =
        (N1 ^ 22 / D22) * ((d₁ : NNRat) / N1 + (d₂ : NNRat) / N2Q) * (D22 * C2) := by
      field_simp [ne_of_gt hN1pos, ne_of_gt hN2pos, ne_of_gt hDpos, ne_of_gt hC2pos]
    exact h1.trans (le_of_eq heq)
  simpa only [Nat.cast_mul] using hdiv.trans
    (mul_le_mul_of_nonneg_right hRatio (by positivity))

private theorem failFrac_two_block_f1_gen
    {K L Q : Type*} [Fintype K] [Fintype L] [Fintype Q] [Field L] [DecidableEq L]
    (M4 N2 : ℕ) (hM4 : 22 ≤ 4 * M4)
    (hQcard : Fintype.card Q = Nat.descFactorial (4 * M4) 22)
    (hKcard : Fintype.card K = N2) (hLcard : N2 ≤ Fintype.card L) (hN2pos_nat : 0 < N2)
    (hRatio : (((4 * M4 : ℕ) : NNRat) ^ 22) / ((Nat.descFactorial (4 * M4) 22 : ℕ) : NNRat) ≤
      (1001 : NNRat) / 1000)
    (emb : K → L) (hemb : Function.Injective emb)
    (u1 : Fin M4 → L) (hu1 : Function.Injective u1)
    (coset : Q → Fin 22 → Fin M4)
    (hcoset_card : ∀ (R : (Fin 22 → Fin M4) → Prop),
      (@Finset.filter _ (fun q : Q => R (coset q)) (fun _ => Classical.propDecidable _) Finset.univ).card ≤
        4 ^ 22 * (@Finset.filter _ R (fun _ => Classical.propDecidable _) Finset.univ).card)
    (goodQ : Q → Prop)
    (P : MvPolynomial (Fin 22 ⊕ Fin 15) L) (d₁ d₂ : ℕ)
    (hd₁ : LeftDegLe d₁ P) (hd₂ : RightDegLe d₂ P) (hne : P ≠ 0)
    [d : DecidablePred (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
      goodQ p.1 ∧
        MvPolynomial.eval (Sum.elim (fun i => u1 (coset p.1 i)) (chal15ToVecGen emb p.2)) P = 0)] :
    @failFrac _ _ (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
      goodQ p.1 ∧
        MvPolynomial.eval (Sum.elim (fun i => u1 (coset p.1 i)) (chal15ToVecGen emb p.2)) P = 0) d ≤
      ((1001 : NNRat) / 1000) * ((d₁ : NNRat) / (M4 : NNRat) + (d₂ : NNRat) / (N2 : NNRat)) := by
  rw [failFrac_dec_irrel _ d (fun _ => inferInstance)]
  let S4 : Finset L := Finset.univ.image u1
  have hS4 : S4.card = M4 := by
    rw [Finset.card_image_of_injective _ hu1, Finset.card_univ, Fintype.card_fin]
  have hS2_ge : ∀ i : Fin 15, N2 ≤ (tailS2Gen emb i).card := by
    intro i; unfold tailS2Gen; split_ifs
    · rw [Finset.card_image_of_injective _ hemb, Finset.card_univ, hKcard]
    · rw [Finset.card_univ]; exact hLcard
  have hC2_eq : (Fintype.piFinset (tailS2Gen emb)).card =
      Fintype.card ((Fin 10 → K) × (K × K) × (L × L) × L) := by
    rw [Fintype.card_piFinset]
    have hcard : ∀ i : Fin 15, (tailS2Gen emb i).card =
        if i.val < 12 then Fintype.card K else Fintype.card L := by
      intro i; unfold tailS2Gen; split_ifs
      · rw [Finset.card_image_of_injective _ hemb, Finset.card_univ]
      · rw [Finset.card_univ]
    simp_rw [hcard]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
    simp only [Fin.val_zero, Fin.val_succ, show (0 : ℕ) < 12 by decide, show (1 : ℕ) < 12 by decide,
      show (2 : ℕ) < 12 by decide, show (3 : ℕ) < 12 by decide, show (4 : ℕ) < 12 by decide,
      show (5 : ℕ) < 12 by decide, show (6 : ℕ) < 12 by decide, show (7 : ℕ) < 12 by decide,
      show (8 : ℕ) < 12 by decide, show (9 : ℕ) < 12 by decide, show (10 : ℕ) < 12 by decide,
      show (11 : ℕ) < 12 by decide, show ¬ (12 < 12) by decide, show ¬ (13 < 12) by decide,
      show ¬ (14 < 12) by decide, ↓reduceIte,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hsz := sz_two_block_deg P hne d₁ d₂ hd₁ hd₂ (fun _ => S4) (tailS2Gen emb) M4 N2
    (fun _ => by rw [hS4]) hS2_ge
  have hcard_le : (Finset.univ.filter (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
      goodQ p.1 ∧
        MvPolynomial.eval (Sum.elim (fun i => u1 (coset p.1 i)) (chal15ToVecGen emb p.2)) P = 0)).card ≤
      4 ^ 22 * (((Fintype.piFinset (fun _ : Fin 22 => S4)) ×ˢ (Fintype.piFinset (tailS2Gen emb))).filter
        (fun p => MvPolynomial.eval (Sum.elim p.1 p.2) P = 0)).card := by
    have hsplit : (Finset.univ.filter (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
        goodQ p.1 ∧
          MvPolynomial.eval (Sum.elim (fun i => u1 (coset p.1 i)) (chal15ToVecGen emb p.2)) P = 0)).card =
        ∑ ch : (Fin 10 → K) × (K × K) × (L × L) × L,
          (Finset.univ.filter (fun q : Q =>
            goodQ q ∧
              MvPolynomial.eval (Sum.elim (fun i => u1 (coset q i)) (chal15ToVecGen emb ch)) P = 0)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun ch _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : goodQ q ∧
          MvPolynomial.eval (Sum.elim (fun i => u1 (coset q i)) (chal15ToVecGen emb ch)) P = 0 <;>
        simp [hq]
    have hbox_split : (((Fintype.piFinset (fun _ : Fin 22 => S4)) ×ˢ (Fintype.piFinset (tailS2Gen emb))).filter
        (fun p => MvPolynomial.eval (Sum.elim p.1 p.2) P = 0)).card =
        ∑ b ∈ Fintype.piFinset (tailS2Gen emb),
          ((Fintype.piFinset (fun _ : Fin 22 => S4)).filter
            (fun a => MvPolynomial.eval (Sum.elim a b) P = 0)).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b _ => by rw [Finset.card_filter]
    rw [hsplit, hbox_split, Finset.mul_sum]
    have hterm : ∀ ch : (Fin 10 → K) × (K × K) × (L × L) × L,
        (Finset.univ.filter (fun q : Q =>
          goodQ q ∧
            MvPolynomial.eval (Sum.elim (fun i => u1 (coset q i)) (chal15ToVecGen emb ch)) P = 0)).card ≤
        4 ^ 22 * ((Fintype.piFinset (fun _ : Fin 22 => S4)).filter
          (fun a => MvPolynomial.eval (Sum.elim a (chal15ToVecGen emb ch)) P = 0)).card := by
      intro ch
      have h1 : (Finset.univ.filter (fun q : Q =>
          goodQ q ∧
            MvPolynomial.eval (Sum.elim (fun i => u1 (coset q i)) (chal15ToVecGen emb ch)) P = 0)).card ≤
          (@Finset.filter _ (fun q : Q =>
            MvPolynomial.eval (Sum.elim (fun i => u1 (coset q i)) (chal15ToVecGen emb ch)) P = 0)
            (fun _ => Classical.propDecidable _) Finset.univ).card := by
        rw [← card_filter_dec_irrel _ _ (fun _ => Classical.propDecidable _)]
        exact Finset.card_le_card fun q hq => by
          rw [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.2⟩
      have h2 := hcoset_card (fun c : Fin 22 → Fin M4 =>
        MvPolynomial.eval (Sum.elim (fun i => u1 (c i)) (chal15ToVecGen emb ch)) P = 0)
      have h3 : (@Finset.filter _ (fun c : Fin 22 → Fin M4 =>
          MvPolynomial.eval (Sum.elim (fun i => u1 (c i)) (chal15ToVecGen emb ch)) P = 0)
          (fun _ => Classical.propDecidable _) Finset.univ).card ≤
          ((Fintype.piFinset (fun _ : Fin 22 => S4)).filter
            (fun a => MvPolynomial.eval (Sum.elim a (chal15ToVecGen emb ch)) P = 0)).card := by
        rw [← card_filter_dec_irrel _ _ (fun _ => Classical.propDecidable _)]
        let g : (Fin 22 → Fin M4) → (Fin 22 → L) := fun c i => u1 (c i)
        have hg : Function.Injective g := fun c₁ c₂ h => funext fun i => hu1 (congrFun h i)
        rw [← Finset.card_image_of_injective _ hg]
        refine Finset.card_le_card fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
        rw [Finset.mem_filter] at hc ⊢
        refine ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ⟨c i, Finset.mem_univ _, rfl⟩, hc.2⟩
      exact h1.trans (h2.trans (Nat.mul_le_mul_left _ h3))
    calc ∑ ch : (Fin 10 → K) × (K × K) × (L × L) × L,
            (Finset.univ.filter (fun q : Q =>
              goodQ q ∧
                MvPolynomial.eval (Sum.elim (fun i => u1 (coset q i)) (chal15ToVecGen emb ch)) P = 0)).card
        ≤ ∑ ch : (Fin 10 → K) × (K × K) × (L × L) × L,
            4 ^ 22 * ((Fintype.piFinset (fun _ : Fin 22 => S4)).filter
              (fun a => MvPolynomial.eval (Sum.elim a (chal15ToVecGen emb ch)) P = 0)).card :=
          Finset.sum_le_sum fun ch _ => hterm ch
      _ ≤ ∑ b ∈ Fintype.piFinset (tailS2Gen emb),
            4 ^ 22 * ((Fintype.piFinset (fun _ : Fin 22 => S4)).filter
              (fun a => MvPolynomial.eval (Sum.elim a b) P = 0)).card :=
          sum_chal15_le_piFinset emb hemb
            (fun b => 4 ^ 22 * ((Fintype.piFinset (fun _ : Fin 22 => S4)).filter
              (fun a => MvPolynomial.eval (Sum.elim a b) P = 0)).card)
  unfold failFrac
  have hbox4 : (Fintype.piFinset (fun _ : Fin 22 => S4)).card = M4 ^ 22 := by
    rw [Fintype.card_piFinset]; simp [hS4]
  have htot : Fintype.card (Q × ((Fin 10 → K) × (K × K) × (L × L) × L)) =
      Nat.descFactorial (4 * M4) 22 * (Fintype.piFinset (tailS2Gen emb)).card := by
    rw [Fintype.card_prod, hQcard, hC2_eq]
  rw [htot]
  set N1 : NNRat := (M4 : NNRat)
  set N2Q : NNRat := (N2 : NNRat)
  set D22 : NNRat := (Nat.descFactorial (4 * M4) 22 : NNRat)
  set C2 : NNRat := ((Fintype.piFinset (tailS2Gen emb)).card : NNRat)
  have hN1pos : (0 : NNRat) < N1 := Nat.cast_pos.mpr (by omega)
  have hN2pos : (0 : NNRat) < N2Q := Nat.cast_pos.mpr hN2pos_nat
  have hDpos : (0 : NNRat) < D22 := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hM4)
  have hC2pos : (0 : NNRat) < C2 := by
    have hKp : 0 < Fintype.card K := by omega
    have hLp : 0 < Fintype.card L := by omega
    have hcp : 0 < (Fintype.piFinset (tailS2Gen emb)).card := by
      rw [hC2_eq]; simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; positivity
    exact Nat.cast_pos.mpr hcp
  have hcomb : ((Finset.univ.filter (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
      goodQ p.1 ∧
        MvPolynomial.eval (Sum.elim (fun i => u1 (coset p.1 i)) (chal15ToVecGen emb p.2)) P = 0)).card : NNRat) *
      (N1 * N2Q) ≤ ((d₁ : NNRat) * N2Q + (d₂ : NNRat) * N1) * ((((4 * M4 : ℕ) : NNRat) ^ 22) * C2) := by
    have hnat1 := Nat.mul_le_mul_right (M4 * N2) hcard_le
    have hnat2 := Nat.mul_le_mul_left (4 ^ 22) hsz
    rw [hbox4] at hnat2
    have hnat : (Finset.univ.filter (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
        goodQ p.1 ∧
          MvPolynomial.eval (Sum.elim (fun i => u1 (coset p.1 i)) (chal15ToVecGen emb p.2)) P = 0)).card *
        (M4 * N2) ≤
        (d₁ * N2 + d₂ * M4) * ((4 * M4) ^ 22 * (Fintype.piFinset (tailS2Gen emb)).card) := by
      have hpow : 4 ^ 22 * M4 ^ 22 = (4 * M4) ^ 22 := (mul_pow 4 M4 22).symm
      calc _ ≤ (4 ^ 22 * _) * (M4 * N2) := hnat1
        _ = 4 ^ 22 * (_ * (M4 * N2)) := by ring
        _ ≤ 4 ^ 22 * ((d₁ * N2 + d₂ * M4) * (M4 ^ 22 * (Fintype.piFinset (tailS2Gen emb)).card)) := hnat2
        _ = (d₁ * N2 + d₂ * M4) * ((4 ^ 22 * M4 ^ 22) * (Fintype.piFinset (tailS2Gen emb)).card) := by ring
        _ = (d₁ * N2 + d₂ * M4) * ((4 * M4) ^ 22 * (Fintype.piFinset (tailS2Gen emb)).card) := by rw [hpow]
    have hq : (((Finset.univ.filter (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
        goodQ p.1 ∧
          MvPolynomial.eval (Sum.elim (fun i => u1 (coset p.1 i)) (chal15ToVecGen emb p.2)) P = 0)).card *
        (M4 * N2) : ℕ) : NNRat) ≤
        (((d₁ * N2 + d₂ * M4) * ((4 * M4) ^ 22 * (Fintype.piFinset (tailS2Gen emb)).card) : ℕ) : NNRat) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, N1, N2Q, C2] using hq
  have hdiv : ((Finset.univ.filter (fun p : Q × ((Fin 10 → K) × (K × K) × (L × L) × L) =>
      goodQ p.1 ∧
        MvPolynomial.eval (Sum.elim (fun i => u1 (coset p.1 i)) (chal15ToVecGen emb p.2)) P = 0)).card : NNRat) /
      (D22 * C2) ≤
      ((((4 * M4 : ℕ) : NNRat) ^ 22) / D22) * ((d₁ : NNRat) / N1 + (d₂ : NNRat) / N2Q) := by
    rw [div_le_iff₀ (mul_pos hDpos hC2pos)]
    have h1 := (le_div_iff₀ (mul_pos hN1pos hN2pos)).mpr hcomb
    have heq : (((d₁ : NNRat) * N2Q + (d₂ : NNRat) * N1) * ((((4 * M4 : ℕ) : NNRat) ^ 22) * C2)) / (N1 * N2Q) =
        ((((4 * M4 : ℕ) : NNRat) ^ 22) / D22) * ((d₁ : NNRat) / N1 + (d₂ : NNRat) / N2Q) * (D22 * C2) := by
      field_simp [ne_of_gt hN1pos, ne_of_gt hN2pos, ne_of_gt hDpos, ne_of_gt hC2pos]
    exact h1.trans (le_of_eq heq)
  simpa only [Nat.cast_mul] using hdiv.trans
    (mul_le_mul_of_nonneg_right hRatio (by positivity))

private theorem failFrac_wideE_f0_sz_le
    (P : MvPolynomial (Fin 22 ⊕ Fin 15) WideE) (d₁ d₂ : ℕ)
    (hd₁ : LeftDegLe d₁ P) (hd₂ : RightDegLe d₂ P) (hne : P ≠ 0) :
    failFrac (fun x : AttemptChallenge =>
      MvPolynomial.eval (Sum.elim (u0VecOf x.queries) (chalVec15Of x)) P = 0) ≤
      ((1001 : NNRat) / 1000) * ((d₁ : NNRat) / 262144 + (d₂ : NNRat) / ((FieldInstance54.P : NNRat) ^ 4)) := by
  have hcongr := failFrac_congr
    (fun x : AttemptChallenge => MvPolynomial.eval (Sum.elim (u0VecOf x.queries) (chalVec15Of x)) P = 0)
    (fun x : AttemptChallenge => MvPolynomial.eval (Sum.elim (u0VecOf x.queries)
      (chal15ToVec (x.alpha, (x.t0, x.t1), (x.kappa, x.alpha0), x.alpha1))) P = 0)
    (fun x => by rw [chalVec15Of_eq x])
  have hproj := failFrac_of_queries_chal15
    (fun q c => MvPolynomial.eval (Sum.elim (u0VecOf q) (chal15ToVec c)) P = 0)
  have hres := failFrac_two_block_f0_gen (K := QM31) (L := WideE) (Q := Fin 22 ↪ Fin (4 * 65536))
    (4 * 65536) (FieldInstance54.P ^ 4) (by decide)
    (by rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin])
    FieldInstance54.qm31_card
    (by rw [FieldInstance54.wide_card]; exact Nat.pow_le_pow_right (by decide : 0 < FieldInstance54.P) (by omega))
    (pow_pos (by decide : 0 < FieldInstance54.P) 4)
    (by simpa only [show (4 * 65536 : ℕ) = 262144 by decide, Nat.cast_ofNat] using emb_prod_ratio_262144_22)
    qm31ToW (RingHom.injective qm31ToW)
    (fun n => m31ToW (nativeLineNode n.val))
    ((RingHom.injective m31ToW).comp nativeLineNode_injective_fin262144)
    (fun q i => q i) (fun q₁ q₂ h => by ext i; exact congrArg Fin.val (congrFun h i))
    P d₁ d₂ hd₁ hd₂ hne
  have heq : failFrac (fun x : AttemptChallenge =>
      MvPolynomial.eval (Sum.elim (u0VecOf x.queries) (chalVec15Of x)) P = 0) =
      failFrac (fun p : (Fin 22 ↪ Fin (4 * 65536)) × Chal15Carrier =>
        MvPolynomial.eval (Sum.elim (fun i => m31ToW (nativeLineNode (p.1 i).val)) (chal15ToVecGen qm31ToW p.2)) P = 0) :=
    (hcongr.trans (failFrac_dec_irrel _ _ _)).trans
      ((hproj.trans (failFrac_dec_irrel _ _ _)).trans (failFrac_congr _ _ fun _ => Iff.rfl))
  rw [heq]
  have hbound : ((1001 : NNRat) / 1000) * ((d₁ : NNRat) / ((4 * 65536 : ℕ) : NNRat) +
      (d₂ : NNRat) / ((FieldInstance54.P ^ 4 : ℕ) : NNRat)) =
      ((1001 : NNRat) / 1000) * ((d₁ : NNRat) / 262144 + (d₂ : NNRat) / ((FieldInstance54.P : NNRat) ^ 4)) := by
    rw [Nat.cast_pow]; norm_num
  exact hres.trans (le_of_eq hbound)

private theorem failFrac_wideE_f1_sz_le
    (P : MvPolynomial (Fin 22 ⊕ Fin 15) WideE) (d₁ d₂ : ℕ)
    (hd₁ : LeftDegLe d₁ P) (hd₂ : RightDegLe d₂ P) (hne : P ≠ 0) :
    failFrac (fun x : AttemptChallenge =>
      ¬ HasCoset4CollisionN x.queries ∧
        MvPolynomial.eval (Sum.elim (u1VecOf x.queries) (chalVec15Of x)) P = 0) ≤
      ((1001 : NNRat) / 1000) * ((d₁ : NNRat) / 65536 + (d₂ : NNRat) / ((FieldInstance54.P : NNRat) ^ 4)) := by
  have hcongr := failFrac_congr
    (fun x : AttemptChallenge => ¬ HasCoset4CollisionN x.queries ∧
      MvPolynomial.eval (Sum.elim (u1VecOf x.queries) (chalVec15Of x)) P = 0)
    (fun x : AttemptChallenge => ¬ HasCoset4CollisionN x.queries ∧
      MvPolynomial.eval (Sum.elim (u1VecOf x.queries)
        (chal15ToVec (x.alpha, (x.t0, x.t1), (x.kappa, x.alpha0), x.alpha1))) P = 0)
    (fun x => by rw [chalVec15Of_eq x])
  have hproj := failFrac_of_queries_chal15
    (fun q c => ¬ HasCoset4CollisionN q ∧ MvPolynomial.eval (Sum.elim (u1VecOf q) (chal15ToVec c)) P = 0)
  have hres := failFrac_two_block_f1_gen (K := QM31) (L := WideE) (Q := Fin 22 ↪ Fin (4 * 65536))
    65536 (FieldInstance54.P ^ 4) (by decide)
    (by rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin])
    FieldInstance54.qm31_card
    (by rw [FieldInstance54.wide_card]; exact Nat.pow_le_pow_right (by decide : 0 < FieldInstance54.P) (by omega))
    (pow_pos (by decide : 0 < FieldInstance54.P) 4)
    (by simpa only [show (4 * 65536 : ℕ) = 262144 by decide, Nat.cast_ofNat] using emb_prod_ratio_262144_22)
    qm31ToW (RingHom.injective qm31ToW)
    u1NodeOfCoset ((RingHom.injective m31ToW).comp cheb2_nativeLineNode_injective_fin65536)
    coset4Tuple (fun R => coset4_emb_card_le R)
    (fun q => ¬ HasCoset4CollisionN q)
    P d₁ d₂ hd₁ hd₂ hne
  have heq : failFrac (fun x : AttemptChallenge =>
      ¬ HasCoset4CollisionN x.queries ∧ MvPolynomial.eval (Sum.elim (u1VecOf x.queries) (chalVec15Of x)) P = 0) =
      failFrac (fun p : (Fin 22 ↪ Fin (4 * 65536)) × Chal15Carrier =>
        ¬ HasCoset4CollisionN p.1 ∧
          MvPolynomial.eval (Sum.elim (fun i => u1NodeOfCoset (coset4Tuple p.1 i)) (chal15ToVecGen qm31ToW p.2)) P = 0) :=
    (hcongr.trans (failFrac_dec_irrel _ _ _)).trans
      ((hproj.trans (failFrac_dec_irrel _ _ _)).trans (failFrac_congr _ _ fun _ => Iff.rfl))
  rw [heq]
  have hbound : ((1001 : NNRat) / 1000) * ((d₁ : NNRat) / ((65536 : ℕ) : NNRat) +
      (d₂ : NNRat) / ((FieldInstance54.P ^ 4 : ℕ) : NNRat)) =
      ((1001 : NNRat) / 1000) * ((d₁ : NNRat) / 65536 + (d₂ : NNRat) / ((FieldInstance54.P : NNRat) ^ 4)) := by
    rw [Nat.cast_pow]; norm_num
  exact hres.trans (le_of_eq hbound)

end TailSZ

/-! ## 7. Main Theorems: `G4eTailPass` (`≤ 7 / 1000`) and 2-Open-Guard Bound (`≤ 90 / 1000`) -/

theorem g4eTail_v0_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge =>
      reducedTailFixed (issuedOf fallback x) 0 0 22 0 = 0) ≤
      ((1001 : NNRat) / 1000) * ((22 : NNRat) / 262144 + (1 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4)) := by
  have hcongr : failFrac (fun x : AttemptChallenge =>
      reducedTailFixed (issuedOf fallback x) 0 0 22 0 = 0) =
      failFrac (fun x : AttemptChallenge =>
        MvPolynomial.eval (Sum.elim (u0VecOf x.queries) (chalVec15Of x)) v0Entry0Poly = 0) :=
    failFrac_congr _ _ fun x => by rw [v0Entry0Poly_eval_real fallback x]
  rw [hcongr]
  exact failFrac_wideE_f0_sz_le v0Entry0Poly 22 1 v0Entry0Poly_leftDeg v0Entry0Poly_rightDeg v0Entry0Poly_ne_zero

theorem g4eTail_a0_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge => (a0RealMat fallback x).det = 0) ≤
      (4 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 +
        ((1001 : NNRat) / 1000) * ((321 : NNRat) / 262144 + (7008 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4)) := by
  let Ebad : AttemptChallenge → Prop := fun x => x.t0 * x.t0 + 1 = 0 ∨ x.t1 * x.t1 + 1 = 0
  let Epoly : AttemptChallenge → Prop := fun x =>
    MvPolynomial.eval (Sum.elim (u0VecOf x.queries) (chalVec15Of x)) a0Poly.det = 0
  have hmono : ∀ x : AttemptChallenge, (a0RealMat fallback x).det = 0 → Ebad x ∨ Epoly x := by
    intro x hdet
    by_cases hb : Ebad x
    · exact Or.inl hb
    · right
      have ht0 : 1 + x.t0 * x.t0 ≠ 0 := fun h => hb (Or.inl (by linear_combination h))
      have ht1 : 1 + x.t1 * x.t1 ≠ 0 := fun h => hb (Or.inr (by linear_combination h))
      change MvPolynomial.eval (Sum.elim (u0VecOf x.queries) (chalVec15Of x)) a0Poly.det = 0
      rw [a0Poly_eval_det_real fallback x ht0 ht1, hdet, mul_zero]
  have hEpoly := failFrac_wideE_f0_sz_le a0Poly.det 321 7008
    a0Poly_det_leftDeg a0Poly_det_rightDeg a0Poly_det_ne_zero
  exact (failFrac_mono _ _ hmono).trans
    ((failFrac_or_le Ebad Epoly).trans (add_le_add g4a_t01_bad_failFrac_le hEpoly))

theorem g4eTail_a1_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge =>
      ¬ HasCoset4CollisionN x.queries ∧ (a1RealMat fallback x).det = 0) ≤
      (4 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 +
        ((1001 : NNRat) / 1000) * ((135 : NNRat) / 65536 + (5028 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4)) := by
  let Ebad : AttemptChallenge → Prop := fun x => x.t0 * x.t0 + 1 = 0 ∨ x.t1 * x.t1 + 1 = 0
  let Epoly : AttemptChallenge → Prop := fun x =>
    ¬ HasCoset4CollisionN x.queries ∧
      MvPolynomial.eval (Sum.elim (u1VecOf x.queries) (chalVec15Of x)) a1Poly.det = 0
  have hmono : ∀ x : AttemptChallenge,
      (¬ HasCoset4CollisionN x.queries ∧ (a1RealMat fallback x).det = 0) → Ebad x ∨ Epoly x := by
    intro x ⟨hno, hdet⟩
    by_cases hb : Ebad x
    · exact Or.inl hb
    · right
      have ht0 : 1 + x.t0 * x.t0 ≠ 0 := fun h => hb (Or.inl (by linear_combination h))
      have ht1 : 1 + x.t1 * x.t1 ≠ 0 := fun h => hb (Or.inr (by linear_combination h))
      refine ⟨hno, ?_⟩
      rw [a1Poly_eval_det_real fallback x ht0 ht1 hno, hdet, mul_zero]
  have hEpoly := failFrac_wideE_f1_sz_le a1Poly.det 135 5028
    a1Poly_det_leftDeg a1Poly_det_rightDeg a1Poly_det_ne_zero
  exact (failFrac_mono _ _ hmono).trans
    ((failFrac_or_le Ebad Epoly).trans (add_le_add g4a_t01_bad_failFrac_le hEpoly))

/-- Unconditional closure of `G4eTailPass` on `AttemptChallenge` (`≤ 7 / 1000`). -/
theorem g4eTail_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge =>
      ¬ G4eTailPass (matricesFixed (issuedOf fallback x))) ≤
      (7 : NNRat) / 1000 := by
  let E0 : AttemptChallenge → Prop := fun x => HasCoset4CollisionN x.queries
  let E1 : AttemptChallenge → Prop := fun x => reducedTailFixed (issuedOf fallback x) 0 0 22 0 = 0
  let E2 : AttemptChallenge → Prop := fun x => (a0RealMat fallback x).det = 0
  let E3 : AttemptChallenge → Prop := fun x =>
    ¬ HasCoset4CollisionN x.queries ∧ (a1RealMat fallback x).det = 0
  have hmono : ∀ x : AttemptChallenge,
      ¬ G4eTailPass (matricesFixed (issuedOf fallback x)) → E0 x ∨ (E1 x ∨ (E2 x ∨ E3 x)) := by
    intro x hng
    by_cases h0 : E0 x
    · exact Or.inl h0
    · right
      by_cases h1 : E1 x
      · exact Or.inl h1
      · right
        by_cases h2 : E2 x
        · exact Or.inl h2
        · right
          refine ⟨h0, ?_⟩
          by_contra h3
          exact hng (g4eTailPass_of_v0_a0_a1 fallback x h1 h2 h3)
  have hE0 : failFrac E0 ≤ (693 : NNRat) / 262143 := by
    rw [failFrac_of_queries (fun q => HasCoset4CollisionN q)]
    exact (failFrac_eq_filter_card _ _ (Classical.decPred _)).trans_le coset4_pin3_fail_fraction
  have hU : failFrac (fun x => ¬ G4eTailPass (matricesFixed (issuedOf fallback x))) ≤
      failFrac E0 + (failFrac E1 + (failFrac E2 + failFrac E3)) :=
    (failFrac_mono _ _ hmono).trans
      ((failFrac_or_le E0 _).trans
        (add_le_add le_rfl ((failFrac_or_le E1 _).trans
          (add_le_add le_rfl (failFrac_or_le E2 E3)))))
  refine hU.trans ?_
  refine (add_le_add hE0 (add_le_add (g4eTail_v0_real_failFrac_le fallback)
    (add_le_add (g4eTail_a0_real_failFrac_le fallback) (g4eTail_a1_real_failFrac_le fallback)))).trans ?_
  rw [← NNRat.coe_le_coe]
  push_cast [FieldInstance54.P]
  norm_num

/-- **G35 milestone 3 real-event per-attempt union bound (13 guards CLOSED, 2 open)**:
Closes `G4eTailPass` unconditionally at `≤ 7 / 1000`, bringing closed guards to `≤ 90 / 1000`.
Only TWO individual real-event open guard hypotheses remain: `earlySearch` and `G4d`
(plus `badPole` at `≤ 4096 / P^4`). -/
theorem real_perAttempt_refusal_bound_of_two_open_guards
    (fallback : QM31 × QM31)
    (badPole : QM31 → Finset QM31)
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096)
    (pGuard3 pG4d : NNRat)
    (hGuard3 : failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)) ≤ pGuard3)
    (hG4d : failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d) :
    failFrac (Refused fallback badPole) ≤
      (90 : NNRat) / 1000 + pGuard3 + pG4d := by
  have h3 := real_perAttempt_refusal_bound_of_three_open_guards fallback badPole hpole
    pGuard3 pG4d ((7 : NNRat) / 1000)
    hGuard3 hG4d (g4eTail_real_failFrac_le fallback)
  refine h3.trans (le_of_eq ?_)
  have hadd : (83 : NNRat) / 1000 + (7 : NNRat) / 1000 = (90 : NNRat) / 1000 := by norm_num
  calc (83 : NNRat) / 1000 + pGuard3 + pG4d + (7 : NNRat) / 1000
      = ((83 : NNRat) / 1000 + (7 : NNRat) / 1000) + pGuard3 + pG4d := by ring
    _ = (90 : NNRat) / 1000 + pGuard3 + pG4d := by rw [hadd]

end AspisG35.Tail
