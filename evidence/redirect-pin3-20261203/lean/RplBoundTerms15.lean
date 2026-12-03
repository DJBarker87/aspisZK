import RplBoundDefs

/-! Uniform linear upper bounds for Terms 1–5 of `B_explicit` on
`1 ≤ work + submissions + calls`, `work ≤ 2^100`, `submissions ≤ 2^100`, `calls ≤ 2^32`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace ManySpend.RplBound

theorem term1_linear_bound (b : HonestCall.Budget)
    (hpos : 1 ≤ contractCount b)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^32) :
    term1Klevel b * (2 : ℚ)^100 ≤
      (29 : ℚ) / 1000 * (b.work : ℚ) + (302 : ℚ) / 1000 * (b.submissions : ℚ) +
      (29 : ℚ) / 1000 * (b.calls : ℚ) := by
  unfold term1Klevel AspisRR.BlitzLevelBridge.Klevel NrJournal S_reads I_reads
  rw [kappa_eq]
  have hcap := AspisNumeric.capMax_le_tight
  have hver := AspisNumeric.verifierCharge40_le_tight
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcnt1 : (1 : ℚ) ≤ (b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ) := by
    unfold contractCount at hpos; exact_mod_cast hpos
  have hwU : (b.work : ℚ) ≤ (2 : ℚ)^100 := by exact_mod_cast hw
  have hsU : (b.submissions : ℚ) ≤ (2 : ℚ)^100 := by exact_mod_cast hs
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ)^32 := by exact_mod_cast hc
  set w : ℚ := (b.work : ℚ)
  set s : ℚ := (b.submissions : ℚ)
  set c : ℚ := (b.calls : ℚ)
  set x : ℚ := ((b.work + 1252 * b.calls + 1111 * b.submissions + (b.submissions + 1) * 1111 : Nat) : ℚ)
  have hx_eq : x = w + 1252 * c + 2222 * s + 1111 := by
    dsimp [x, w, s, c]; push_cast; ring
  have hx0 : 0 ≤ x := by linarith
  have hx_le1 : x ≤ 3333 * (w + s + c) := by linarith
  have hx_le2 : x ≤ 3333 * (3 * (2 : ℚ)^100) := by linarith
  have hx2 : x ^ 2 ≤ 3333 * (w + s + c) * (3333 * (3 * (2 : ℚ)^100)) := by
    have := mul_le_mul hx_le1 hx_le2 hx0 (by positivity)
    linarith [sq x]
  have h1 : (w + c) * AspisPerStep.RowStarts.capMax * (2 : ℚ)^100 ≤
      (w + c) * (9063 / 320000 : ℚ) := by nlinarith
  have h2 : 2 * s * AspisRowStarts40.verifierCharge40 * (2 : ℚ)^100 ≤
      s * (30136 / 100000 : ℚ) := by nlinarith
  have h3 : (6 * x^2 / (2 : ℚ)^256 + 6 * x^2 / (256^32 : ℚ)) * (2 : ℚ)^100 ≤
      (1 : ℚ) / 10^6 * (w + s + c) := by
    have hpow : (256^32 : ℚ) = (2 : ℚ)^256 := by norm_num
    rw [hpow]
    linarith [hx2]
  have h4 : s / (2 : ℚ)^126 * (2 : ℚ)^100 ≤ (1 : ℚ) / 10^6 * s := by linarith
  linarith

theorem term2_linear_bound (b : HonestCall.Budget)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100) (hc : b.calls ≤ 2^32) :
    term2Root b * (2 : ℚ)^100 ≤ (1 : ℚ) / 10^5 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) := by
  unfold term2Root Nr NrJournal S_reads I_reads M_targets
  rw [kappa_eq]
  have hk := kernelC_1408_le_pow
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hwU : (b.work : ℚ) ≤ (2 : ℚ)^100 := by exact_mod_cast hw
  have hsU : (b.submissions : ℚ) ≤ (2 : ℚ)^100 := by exact_mod_cast hs
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ)^32 := by exact_mod_cast hc
  set w : ℚ := (b.work : ℚ)
  set s : ℚ := (b.submissions : ℚ)
  set c : ℚ := (b.calls : ℚ)
  set nr : ℚ := ((b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111 : Nat) : ℚ)
  have hnr_eq : nr = w + 1252 * c + 2222 * s := by
    dsimp [nr, w, s, c]; push_cast; ring
  have hnr0 : 0 ≤ nr := by linarith
  have hnr_le1 : nr ≤ 2222 * (w + s + c) := by linarith
  have hnr_le2 : nr ≤ 2222 * (3 * (2 : ℚ)^100) := by linarith
  have hnr2 : nr ^ 2 ≤ 2222 * (w + s + c) * (2222 * (3 * (2 : ℚ)^100)) := by
    have := mul_le_mul hnr_le1 hnr_le2 hnr0 (by positivity)
    linarith [sq nr]
  have hc_nr : c * nr ≤ (2 : ℚ)^32 * (2222 * (w + s + c)) :=
    mul_le_mul hcU hnr_le1 hnr0 (by positivity)
  have hA : ((b.calls * 3 : Nat) : ℚ) * (nr * AspisRR.RealCaseR.kernelC 1408) * (2 : ℚ)^100 ≤
      (1 : ℚ) / 10^6 * (w + s + c) := by
    have hcast : ((b.calls * 3 : Nat) : ℚ) = 3 * c := by dsimp [c]; push_cast; ring
    rw [hcast]
    have h1 : 3 * c * (nr * AspisRR.RealCaseR.kernelC 1408) ≤ 3 * c * (nr * (1 / (2 : ℚ)^166)) := by
      gcongr
    linarith [h1, hc_nr]
  have hB : (6 * nr^2 / (256^32 : ℚ)) * (2 : ℚ)^100 ≤ (1 : ℚ) / 10^6 * (w + s + c) := by
    have hpow : (256^32 : ℚ) = (2 : ℚ)^256 := by norm_num
    rw [hpow]
    linarith [hnr2]
  have hC : (nr * ((b.calls * 10464 : Nat) : ℚ) / (2 : ℚ)^256) * (2 : ℚ)^100 ≤
      (1 : ℚ) / 10^6 * (w + s + c) := by
    have hcast : ((b.calls * 10464 : Nat) : ℚ) = 10464 * c := by dsimp [c]; push_cast; ring
    rw [hcast]
    have : nr * (10464 * c) = 10464 * (c * nr) := by ring
    linarith [this, hc_nr]
  have hD : (nr * 16842752 / (2 : ℚ)^256) * (2 : ℚ)^100 ≤ (1 : ℚ) / 10^6 * (w + s + c) := by
    linarith [hnr_le1]
  linarith

theorem term3_linear_bound (b : HonestCall.Budget)
    (hc : b.calls ≤ 2^32) :
    term3B4 b * (2 : ℚ)^100 ≤ (1 : ℚ) / 10^5 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) := by
  unfold term3B4 NrJournal S_reads I_reads
  rw [ManySpend.Rpl.B4.B4Prime_eq]
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ)^32 := by exact_mod_cast hc
  set w : ℚ := (b.work : ℚ)
  set s : ℚ := (b.submissions : ℚ)
  set c : ℚ := (b.calls : ℚ)
  have hcast : ((b.work + 1252 * b.calls + 1111 * b.submissions : Nat) : ℚ) = w + 1252 * c + 1111 * s := by
    dsimp [w, s, c]; push_cast; ring
  rw [hcast]
  have hsum : w + 1252 * c + 1111 * s + c * 120 ≤ 1372 * (w + s + c) := by linarith
  have hc_sum : c * (w + 1252 * c + 1111 * s + c * 120) ≤ (2 : ℚ)^32 * (1372 * (w + s + c)) :=
    mul_le_mul hcU hsum (by linarith) (by positivity)
  have hc2 : c * (c * 120) ≤ (2 : ℚ)^32 * (120 * c) :=
    mul_le_mul hcU (by linarith) (by positivity) (by positivity)
  linarith

theorem term4_linear_bound (b : HonestCall.Budget)
    (hc : b.calls ≤ 2^32) :
    term4B3w b * (2 : ℚ)^100 ≤ (1 : ℚ) / 10^5 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) := by
  unfold term4B3w ManySpend.RplHiddenW.B3w S_reads I_reads
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ)^32 := by exact_mod_cast hc
  have hcm1 : ((b.calls - 1 : Nat) : ℚ) ≤ (b.calls : ℚ) := by
    exact_mod_cast Nat.sub_le b.calls 1
  set w : ℚ := (b.work : ℚ)
  set s : ℚ := (b.submissions : ℚ)
  set c : ℚ := (b.calls : ℚ)
  have hcast : ((b.work + 1252 * b.calls + 1111 * b.submissions + 120 * b.calls : Nat) : ℚ) =
      w + 1372 * c + 1111 * s := by
    dsimp [w, s, c]; push_cast; ring
  rw [hcast]
  have hsum : w + 1372 * c + 1111 * s ≤ 1372 * (w + s + c) := by linarith
  have hc_sum : c * (w + 1372 * c + 1111 * s) ≤ (2 : ℚ)^32 * (1372 * (w + s + c)) :=
    mul_le_mul hcU hsum (by linarith) (by positivity)
  have hc_cm1 : c * ((b.calls - 1 : Nat) : ℚ) ≤ (2 : ℚ)^32 * c :=
    mul_le_mul hcU hcm1 (Nat.cast_nonneg _) (by positivity)
  have h8 : ((8 * 1188 * 1188 : Nat) : ℚ) = 11290752 := by norm_num
  rw [h8]
  linarith

theorem term5_linear_bound (b : HonestCall.Budget)
    (hc : b.calls ≤ 2^32) :
    term5Swap b * (2 : ℚ)^100 ≤ (1 : ℚ) / 10^5 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) := by
  unfold term5Swap Nr NrJournal S_reads I_reads
  rw [epsRead_eq, delta0_eq]
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ)^32 := by exact_mod_cast hc
  set w : ℚ := (b.work : ℚ)
  set s : ℚ := (b.submissions : ℚ)
  set c : ℚ := (b.calls : ℚ)
  have hcast : ((b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111 + b.calls * 10464 : Nat) : ℚ) =
      w + 11716 * c + 2222 * s := by
    dsimp [w, s, c]; push_cast; ring
  rw [hcast]
  have hsum : w + 11716 * c + 2222 * s ≤ 11716 * (w + s + c) := by linarith
  have hc_sum : c * (w + 11716 * c + 2222 * s) ≤ (2 : ℚ)^32 * (11716 * (w + s + c)) :=
    mul_le_mul hcU hsum (by linarith) (by positivity)
  linarith

end ManySpend.RplBound
end
