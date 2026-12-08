import R2LS8BaseP

/-!
# Stage 8 Samplers Exact Value Specs (`R2LS8SamplersVal`)

Proves:
1. `ordinary_sample_eq_model`: `sampler.ordinary_sample (sourceState s) = ok w` with
   `wideExactEqE5 w (ordinarySample5 s)`.
2. `gamma_sample_eq_model`: `sampler.gamma_sample (sourceState s) = ok w` with
   `wideExactEqE5 w (gammaSample5 s)`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Prelude PVSim.Causal PVSim.Semantic
open PTOP.R2L PTOP.R2L.S57

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

private theorem f4_val (n : Nat) : (PVSim.Causal.f4 n).val = n % PM31 := rfl

private theorem mod_sub_one_case0 (P8 r q d d1 : Nat)
    (hP8 : 2 ≤ P8) (hr : r = q * P8 + d) (hd : d < P8) (hd1 : d1 < P8)
    (hadd : d + (q + 1) = d1) :
    r % (P8 - 1) + 1 = d1 := by
  have hle : q ≤ q * P8 := Nat.le_mul_of_pos_right q (by omega)
  have h1 : q * P8 = q * (P8 - 1) + q := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    exact (Nat.sub_add_cancel hle).symm
  have hr_eq : r = q * (P8 - 1) + (d + q) := by omega
  rw [hr_eq, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
  omega

private theorem mod_sub_one_case1 (P8 r q d d1 d2 : Nat)
    (hP8 : 2 ≤ P8) (hr : r = q * P8 + d) (hd : d < P8) (hq : q + 1 < P8)
    (hadd1 : d + (q + 1) = d1 + P8) (hadd2 : d1 + 1 = d2) :
    r % (P8 - 1) + 1 = d2 := by
  have hle : q + 1 ≤ (q + 1) * P8 := Nat.le_mul_of_pos_right (q + 1) (by omega)
  have h1 : (q + 1) * P8 = (q + 1) * (P8 - 1) + (q + 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    exact (Nat.sub_add_cancel hle).symm
  have h2 : (q + 1) * P8 = q * P8 + P8 := by ring
  have hr_eq : r = (q + 1) * (P8 - 1) + d1 := by omega
  have hd1_lt : d1 < P8 - 1 := by omega
  rw [hr_eq, Nat.mul_add_mod', Nat.mod_eq_of_lt hd1_lt]
  omega

private theorem gamma_case1_c2_zero (P8 q d d1 d2 c2 : Nat)
    (h512 : 512 < P8) (hq : q ≤ 256) (hd : d < P8)
    (hadd1 : d + (q + 1) = d1 + P8) (hadd2 : d1 + 1 = d2 + c2 * P8) :
    c2 = 0 := by
  have hbd1 : d1 + 1 < P8 := by omega
  by_contra hne
  have h1 : 1 ≤ c2 := by omega
  have h2 : P8 ≤ c2 * P8 := Nat.le_mul_of_pos_left P8 h1
  omega

theorem ordinary_sample_eq_model (platform : I1.PlatformWord64) (s : State) :
    ∃ w, sampler.ordinary_sample (sourceState s) = ok w ∧
      wideExactEqE5 w (ordinarySample5 s) := by
  obtain ⟨digits, q, hlow, hd_lt, _, hrank⟩ := low_base_p_digits_spec platform s
  obtain ⟨w, hdec, hw⟩ := decode8_spec platform digits hd_lt
  refine ⟨w, ?_, ?_⟩
  · unfold sampler.ordinary_sample
    rw [bind_pair_ok _ hlow]; exact hdec
  · intro k
    have hP : PM31 = 2147483647 := rfl
    rw [hw k, ordinarySample5, f4_val]
    dsimp only
    rw [hrank, ← baseP_digit_eq digits hd_lt k]
    have hpow : PM31 ^ 8 = PM31 ^ k.val * PM31 ^ (8 - k.val) := by
      rw [← Nat.pow_add]; exact congrArg (PM31 ^ ·) (by omega)
    have hpos : 0 < PM31 ^ k.val := Nat.pow_pos (by omega)
    rw [hpow, show q.val * (PM31 ^ k.val * PM31 ^ (8 - k.val)) = PM31 ^ k.val * (q.val * PM31 ^ (8 - k.val)) by ring,
        Nat.mul_add_div hpos]
    have hpow2 : PM31 ^ (8 - k.val) = PM31 * PM31 ^ (7 - k.val) := by
      have : 8 - k.val = (7 - k.val) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [hpow2, show q.val * (PM31 * PM31 ^ (7 - k.val)) = PM31 * (q.val * PM31 ^ (7 - k.val)) by ring,
        Nat.mul_add_mod]

private theorem p8_gt_512 : 512 < PM31 ^ 8 := by
  have h1 : 512 < PM31 := by norm_num [PM31]
  exact lt_of_lt_of_le h1 (Nat.le_self_pow (by norm_num) _)

private theorem p8_ge_2 : 2 ≤ PM31 ^ 8 :=
  le_trans (by norm_num : 2 ≤ 512) (le_of_lt p8_gt_512)

private theorem le_one_of_ne_zero {n : Nat} (hle : n ≤ 1) (hne : n ≠ 0) : n = 1 := by omega

private theorem u32_add_one_val (q : U32) (hq : q.val ≤ 256) :
    (U32.wrapping_add q 1#u32).val = q.val + 1 := by
  rw [U32.wrapping_add_val_eq]
  have hs32 : UScalar.size UScalarTy.U32 = 2 ^ 32 := by
    simp [U32.size, U32.numBits, UScalarTy.numBits]
  have h1v : (1#u32).val = 1 := rfl
  rw [hs32, h1v]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.add_le_add_right hq 1) (by norm_num : 257 < 2 ^ 32))

private theorem gamma_sample_exec_case0 {s : State} {digits d1 : Array U32 8#usize} {q c1 : U32}
    {w : aspis_core.field.wide_exact.WideExact}
    (hlow : sampler.low_base_p_digits (sourceState s) = ok (digits, q))
    (hadd1 : sampler.add_small_base_p_loop digits (U32.wrapping_add q 1#u32) 0#usize = ok (d1, c1))
    (hc0 : c1 = 0#u32)
    (hdec : sampler.decode8 d1 = ok w) :
    sampler.gamma_sample (sourceState s) = ok w := by
  have hadd1_fn : sampler.add_small_base_p digits (U32.wrapping_add q 1#u32) = ok (false, d1) := by
    unfold sampler.add_small_base_p
    rw [bind_pair_ok _ hadd1, hc0]
    rfl
  unfold sampler.gamma_sample
  rw [bind_pair_ok _ hlow]
  simp only [lift, bind_ok]
  rw [bind_pair_ok _ hadd1_fn]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  exact hdec

private theorem gamma_sample_exec_case1 {s : State} {digits d1 d2 : Array U32 8#usize} {q c1 c2 : U32}
    {w : aspis_core.field.wide_exact.WideExact}
    (hlow : sampler.low_base_p_digits (sourceState s) = ok (digits, q))
    (hadd1 : sampler.add_small_base_p_loop digits (U32.wrapping_add q 1#u32) 0#usize = ok (d1, c1))
    (hc0 : c1 ≠ 0#u32)
    (hadd2 : sampler.add_small_base_p_loop d1 1#u32 0#usize = ok (d2, c2))
    (hdec : sampler.decode8 d2 = ok w) :
    sampler.gamma_sample (sourceState s) = ok w := by
  have hbne : (c1 != 0#u32) = true := by rw [bne_iff_ne]; exact hc0
  have hadd1_fn : sampler.add_small_base_p digits (U32.wrapping_add q 1#u32) = ok (true, d1) := by
    unfold sampler.add_small_base_p
    rw [bind_pair_ok _ hadd1, hbne]
  have hadd2_fn : sampler.add_small_base_p d1 1#u32 = ok (c2 != 0#u32, d2) := by
    unfold sampler.add_small_base_p
    rw [bind_pair_ok _ hadd2]
  unfold sampler.gamma_sample
  rw [bind_pair_ok _ hlow]
  simp only [lift, bind_ok]
  rw [bind_pair_ok _ hadd1_fn]
  simp only [↓reduceIte]
  rw [bind_pair_ok _ hadd2_fn]
  simp only [bind_ok]
  exact hdec

private theorem gamma_case0_wide_eq (s : State) (q : U32) (digits d1 : Array U32 8#usize)
    (w : aspis_core.field.wide_exact.WideExact)
    (hd_lt : ∀ k : Fin 8, (digits.val[k.val]!).val < PM31)
    (hd1_lt : ∀ k : Fin 8, (d1.val[k.val]!).val < PM31)
    (hrank : PVSim.Semantic.rank s = q.val * PM31 ^ 8 + basePVal digits)
    (hadd1_eq : basePVal digits + (q.val + 1) = basePVal d1)
    (hw : wideExactEqE5 w (fun k : Fin 8 => ⟨(d1.val[k.val]!).val, hd1_lt k⟩)) :
    wideExactEqE5 w (gammaSample5 s) := by
  intro k
  rw [hw k, gammaSample5, f4_val]
  dsimp only
  have hmod : PVSim.Semantic.rank s % (PM31 ^ 8 - 1) + 1 = basePVal d1 :=
    mod_sub_one_case0 (PM31 ^ 8) (PVSim.Semantic.rank s) q.val (basePVal digits) (basePVal d1)
      p8_ge_2 hrank (basePVal_lt digits hd_lt) (basePVal_lt d1 hd1_lt) hadd1_eq
  rw [hmod]
  exact (baseP_digit_eq d1 hd1_lt k).symm

private theorem gamma_case1_wide_eq (s : State) (q : U32) (digits d1 d2 : Array U32 8#usize)
    (w : aspis_core.field.wide_exact.WideExact)
    (hd_lt : ∀ k : Fin 8, (digits.val[k.val]!).val < PM31)
    (hd2_lt : ∀ k : Fin 8, (d2.val[k.val]!).val < PM31)
    (hq_lt : q.val ≤ 256)
    (hrank : PVSim.Semantic.rank s = q.val * PM31 ^ 8 + basePVal digits)
    (hadd1_eq : basePVal digits + (q.val + 1) = basePVal d1 + PM31 ^ 8)
    (hadd2_eq : basePVal d1 + 1 = basePVal d2)
    (hw : wideExactEqE5 w (fun k : Fin 8 => ⟨(d2.val[k.val]!).val, hd2_lt k⟩)) :
    wideExactEqE5 w (gammaSample5 s) := by
  intro k
  rw [hw k, gammaSample5, f4_val]
  dsimp only
  have hq_lt_p8 : q.val + 1 < PM31 ^ 8 :=
    lt_trans (lt_of_le_of_lt (Nat.add_le_add_right hq_lt 1) (by norm_num : 257 < 512)) p8_gt_512
  have hmod : PVSim.Semantic.rank s % (PM31 ^ 8 - 1) + 1 = basePVal d2 :=
    mod_sub_one_case1 (PM31 ^ 8) (PVSim.Semantic.rank s) q.val (basePVal digits) (basePVal d1) (basePVal d2)
      p8_ge_2 hrank (basePVal_lt digits hd_lt) hq_lt_p8 hadd1_eq hadd2_eq
  rw [hmod]
  exact (baseP_digit_eq d2 hd2_lt k).symm

private theorem gamma_sample_step1 (platform : I1.PlatformWord64) (s : State) :
    ∃ digits q d1 c1,
      sampler.low_base_p_digits (sourceState s) = ok (digits, q) ∧
      (∀ k : Fin 8, (digits.val[k.val]!).val < PM31) ∧
      q.val ≤ 256 ∧
      PVSim.Semantic.rank s = q.val * PM31 ^ 8 + basePVal digits ∧
      sampler.add_small_base_p_loop digits (U32.wrapping_add q 1#u32) 0#usize = ok (d1, c1) ∧
      (∀ k : Fin 8, (d1.val[k.val]!).val < PM31) ∧
      c1.val ≤ 1 ∧
      basePVal digits + (q.val + 1) = basePVal d1 + c1.val * PM31 ^ 8 := by
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨digits, q, hlow, hd_lt, hq_lt, hrank⟩ := low_base_p_digits_spec platform s
  have hq1_val : (U32.wrapping_add q 1#u32).val = q.val + 1 := u32_add_one_val q hq_lt
  have hq1_lt_p : (U32.wrapping_add q 1#u32).val < PM31 := by
    rw [hq1_val]
    exact lt_of_le_of_lt (Nat.add_le_add_right hq_lt 1) (by norm_num [PM31])
  obtain ⟨d1, c1, hadd1, hd1_lt, hc1_le, hadd1_eq⟩ :=
    add_small_base_p_loop_spec platform 8 digits (U32.wrapping_add q 1#u32) 0#usize
      (by rw [h0v]) hd_lt hq1_lt_p (fun h => absurd h (Nat.succ_ne_zero 7))
  rw [h0v, Nat.pow_zero, Nat.mul_one, hq1_val] at hadd1_eq
  exact ⟨digits, q, d1, c1, hlow, hd_lt, hq_lt, hrank, hadd1, hd1_lt, hc1_le, hadd1_eq⟩

private theorem mul_zero_right_eq {a b c P8 : Nat} (h : a = b + c * P8) (hc : c = 0) : a = b := by
  rw [h, hc, Nat.zero_mul, Nat.add_zero]

private theorem mul_one_right_eq {a b c P8 : Nat} (h : a = b + c * P8) (hc : c = 1) : a = b + P8 := by
  rw [h, hc, Nat.one_mul]

private theorem gamma_sample_step2 (platform : I1.PlatformWord64)
    (q : U32) (digits d1 : Array U32 8#usize)
    (hd_lt : ∀ k : Fin 8, (digits.val[k.val]!).val < PM31)
    (hd1_lt : ∀ k : Fin 8, (d1.val[k.val]!).val < PM31)
    (hq_lt : q.val ≤ 256)
    (hadd1_eq : basePVal digits + (q.val + 1) = basePVal d1 + PM31 ^ 8) :
    ∃ d2 c2,
      sampler.add_small_base_p_loop d1 1#u32 0#usize = ok (d2, c2) ∧
      (∀ k : Fin 8, (d2.val[k.val]!).val < PM31) ∧
      basePVal d1 + 1 = basePVal d2 := by
  have h0v : (0#usize).val = 0 := rfl
  have h1v : (1#u32).val = 1 := rfl
  have h1_lt_p : (1#u32).val < PM31 := by rw [h1v]; norm_num [PM31]
  obtain ⟨d2, c2, hadd2, hd2_lt, _, hadd2_eq⟩ :=
    add_small_base_p_loop_spec platform 8 d1 1#u32 0#usize (by rw [h0v]) hd1_lt h1_lt_p
      (fun h => absurd h (Nat.succ_ne_zero 7))
  rw [h0v, Nat.pow_zero, Nat.mul_one, h1v] at hadd2_eq
  have hc2v : c2.val = 0 :=
    gamma_case1_c2_zero (PM31 ^ 8) q.val (basePVal digits) (basePVal d1) (basePVal d2) c2.val
      p8_gt_512 hq_lt (basePVal_lt digits hd_lt) hadd1_eq hadd2_eq
  exact ⟨d2, c2, hadd2, hd2_lt, mul_zero_right_eq hadd2_eq hc2v⟩

theorem gamma_sample_eq_model (platform : I1.PlatformWord64) (s : State) :
    ∃ w, sampler.gamma_sample (sourceState s) = ok w ∧
      wideExactEqE5 w (gammaSample5 s) := by
  obtain ⟨digits, q, d1, c1, hlow, hd_lt, hq_lt, hrank, hadd1, hd1_lt, hc1_le, hadd1_eq⟩ :=
    gamma_sample_step1 platform s
  by_cases hc0 : c1 = 0#u32
  · have hc0v : c1.val = 0 := by rw [hc0]; rfl
    have hadd1_0 := mul_zero_right_eq hadd1_eq hc0v
    obtain ⟨w, hdec, hw⟩ := decode8_spec platform d1 hd1_lt
    exact ⟨w, gamma_sample_exec_case0 hlow hadd1 hc0 hdec,
      gamma_case0_wide_eq s q digits d1 w hd_lt hd1_lt hrank hadd1_0 hw⟩
  · have hc1v : c1.val = 1 :=
      le_one_of_ne_zero hc1_le (fun h => hc0 (UScalar.eq_of_val_eq h))
    have hadd1_1 := mul_one_right_eq hadd1_eq hc1v
    obtain ⟨d2, c2, hadd2, hd2_lt, hadd2_eq⟩ :=
      gamma_sample_step2 platform q digits d1 hd_lt hd1_lt hq_lt hadd1_1
    obtain ⟨w, hdec, hw⟩ := decode8_spec platform d2 hd2_lt
    exact ⟨w, gamma_sample_exec_case1 hlow hadd1 hc0 hadd2 hdec,
      gamma_case1_wide_eq s q digits d1 d2 w hd_lt hd2_lt hq_lt hrank hadd1_1 hadd2_eq hw⟩

#print axioms ordinary_sample_eq_model
#print axioms gamma_sample_eq_model

end PTOP.R2L.S8
end
