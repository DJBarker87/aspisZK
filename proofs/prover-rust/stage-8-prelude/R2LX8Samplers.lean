import PlatformWord
import R2LX8WideExact

/-!
# Stage 8 Samplers Totality (`ordinary_sample`, `gamma_sample`)

Proves unconditional totality (`= ok _`) for `sampler.ordinary_sample` and
`sampler.gamma_sample` (supporting Stage 8 exits #4, #9, #12, #21).
-/

noncomputable section
namespace PTOP.R2L.X8

open Aeneas Aeneas.Std Result ProverAspis Pin3Con

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

private theorem u64_div_p_total (v : U64) :
    ∃ d, v / core.convert.num.FromU64U32.from aspis_core.field.P = ok d := by
  have hne : ((core.convert.num.FromU64U32.from aspis_core.field.P).bv != 0) = true := by
    unfold core.convert.num.FromU64U32.from aspis_core.field.P
    decide
  simp only [HDiv.hDiv, UScalar.div, hne, ↓reduceIte]
  exact ⟨_, rfl⟩

private theorem u64_rem_p_total (v : U64) :
    ∃ r, v % core.convert.num.FromU64U32.from aspis_core.field.P = ok r := by
  have hne : ((core.convert.num.FromU64U32.from aspis_core.field.P).val != 0) = true := by
    unfold core.convert.num.FromU64U32.from aspis_core.field.P
    decide
  simp only [HMod.hMod, UScalar.rem, hne, ↓reduceIte]
  exact ⟨_, rfl⟩

private theorem qm31_div_pass_loop_total_x8 (_platform : I1.PlatformWord64) :
    ∀ (k : Nat) (rank : Array U32 8#usize) (rem : U64) (j : Usize),
      j.val = k → k ≤ 8 →
      ∃ res, sampler.qm31_div_pass_loop rank rem j = ok res := by
  intro k
  induction k with
  | zero =>
    intro rank rem j hj _
    unfold sampler.qm31_div_pass_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (j > 0#usize) := by intro hc; change 0 < j.val at hc; omega
    have hbody : sampler.qm31_div_pass_loop.body rank rem j = ok (.done (rank, rem)) := by
      unfold sampler.qm31_div_pass_loop.body
      simp only [hnot, ↓reduceIte]
    rw [hbody]
    simp only [bind_ok]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro rank rem j hj hk
    unfold sampler.qm31_div_pass_loop
    rw [loop.eq_def]; dsimp only
    have hgt : j > 0#usize := by change 0 < j.val; omega
    have h1v : (1#usize).val = 1 := rfl
    have hj1v : (Usize.wrapping_sub j 1#usize).val = k := by
      rw [PlatformWord.usize_wrapping_sub_val j 1#usize (by rw [h1v]; omega), h1v]
      omega
    let j1 := Usize.wrapping_sub j 1#usize
    have h8v : (8#usize).val = 8 := rfl
    have hj1lt : j1.val < (8#usize).val := by
      change (Usize.wrapping_sub j 1#usize).val < (8#usize).val
      rw [hj1v, h8v]; omega
    obtain ⟨rv, hrv⟩ := array_index_ok_x8 rank j1 hj1lt
    let v : U64 := (U64.wrapping_shl rem 32#u32) ||| (core.convert.num.FromU64U32.from rv)
    obtain ⟨d, hd⟩ := u64_div_p_total v
    obtain ⟨r, hr⟩ := u64_rem_p_total v
    obtain ⟨rank1, hrank1⟩ := array_update_ok_x8 rank j1 (UScalar.cast .U32 d) hj1lt
    have hbody : sampler.qm31_div_pass_loop.body rank rem j = ok (.cont (rank1, r, j1)) := by
      unfold sampler.qm31_div_pass_loop.body
      dsimp only [j1, v] at hrv hd hr hrank1
      simp only [hgt, ↓reduceIte, hrv, hd, hr, hrank1, lift, bind_ok]
      rfl
    rw [hbody]
    simp only [bind_ok]
    exact ih rank1 r j1 hj1v (by omega)

private theorem qm31_div_pass_total (platform : I1.PlatformWord64) (rank : Array U32 8#usize) :
    ∃ res, sampler.qm31_div_pass rank = ok res := by
  unfold sampler.qm31_div_pass
  obtain ⟨⟨rank1, rem⟩, hloop⟩ := qm31_div_pass_loop_total_x8 platform 8 rank 0#u64 8#usize
    (by decide) (by decide)
  simp only [hloop, lift, bind_ok]
  exact ⟨_, rfl⟩

private theorem low_base_p_digits_loop0_total (platform : I1.PlatformWord64)
    (block : Array U8 32#usize) :
    ∀ (k : Nat) (rank : Array U32 8#usize) (i : Usize),
      i.val + k = 8 →
      ∃ res, sampler.low_base_p_digits_loop0 block rank i = ok res := by
  intro k
  induction k with
  | zero =>
    intro rank i hi
    unfold sampler.low_base_p_digits_loop0
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (i < 8#usize) := by intro hc; change i.val < 8 at hc; omega
    have hbody : sampler.low_base_p_digits_loop0.body block rank i = ok (.done rank) := by
      unfold sampler.low_base_p_digits_loop0.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨rank, rfl⟩
  | succ k ih =>
    intro rank i hi
    unfold sampler.low_base_p_digits_loop0
    rw [loop.eq_def]; dsimp only
    have hlt : i < 8#usize := by change i.val < 8; omega
    have h4v : (4#usize).val = 4 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have h3v : (3#usize).val = 3 := rfl
    have h32v : (32#usize).val = 32 := rfl
    have h8v : (8#usize).val = 8 := rfl
    have hstv : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
      simpa [h4v] using PlatformWord.usize_wrapping_mul_val 4#usize i (by rw [h4v]; omega)
    let st := Usize.wrapping_mul 4#usize i
    have hs1v : (Usize.wrapping_add st 1#usize).val = 4 * i.val + 1 := by
      have h := usize_wrapping_add_one_x8 platform st (by change (Usize.wrapping_mul 4#usize i).val + 1 < 2 ^ 32; rw [hstv]; omega)
      rw [h]; change (Usize.wrapping_mul 4#usize i).val + 1 = 4 * i.val + 1; rw [hstv]
    have hs2v : (Usize.wrapping_add st 2#usize).val = 4 * i.val + 2 := by
      have hst : st.val = 4 * i.val := hstv
      simpa [h2v, hst] using PlatformWord.usize_wrapping_add_val st 2#usize (by rw [h2v, hst]; omega)
    have hs3v : (Usize.wrapping_add st 3#usize).val = 4 * i.val + 3 := by
      have hst : st.val = 4 * i.val := hstv
      simpa [h3v, hst] using PlatformWord.usize_wrapping_add_val st 3#usize (by rw [h3v, hst]; omega)
    obtain ⟨b0, hb0⟩ := array_index_ok_x8 block st (by rw [h32v]; change (Usize.wrapping_mul 4#usize i).val < 32; rw [hstv]; omega)
    obtain ⟨b1, hb1⟩ := array_index_ok_x8 block (Usize.wrapping_add st 1#usize) (by rw [h32v, hs1v]; omega)
    obtain ⟨b2, hb2⟩ := array_index_ok_x8 block (Usize.wrapping_add st 2#usize) (by rw [h32v, hs2v]; omega)
    obtain ⟨b3, hb3⟩ := array_index_ok_x8 block (Usize.wrapping_add st 3#usize) (by rw [h32v, hs3v]; omega)
    obtain ⟨rank1, hrank1⟩ := array_update_ok_x8 rank i
      (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])) (by rw [h8v]; omega)
    have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    have hbody : sampler.low_base_p_digits_loop0.body block rank i =
        ok (.cont (rank1, Usize.wrapping_add i 1#usize)) := by
      unfold sampler.low_base_p_digits_loop0.body
      dsimp only [st] at hb0 hb1 hb2 hb3
      simp only [hlt, ↓reduceIte, hb0, hb1, hb2, hb3, hrank1, lift, bind_ok]
    rw [hbody]
    simp only [bind_ok]
    exact ih rank1 (Usize.wrapping_add i 1#usize) (by omega)

private theorem low_base_p_digits_loop1_total (platform : I1.PlatformWord64) :
    ∀ (k : Nat) (rank digits : Array U32 8#usize) (i : Usize),
      i.val + k = 8 →
      ∃ res, sampler.low_base_p_digits_loop1 rank digits i = ok res := by
  intro k
  induction k with
  | zero =>
    intro rank digits i hi
    unfold sampler.low_base_p_digits_loop1
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (i < 8#usize) := by intro hc; change i.val < 8 at hc; omega
    have hbody : sampler.low_base_p_digits_loop1.body rank digits i = ok (.done (rank, digits)) := by
      unfold sampler.low_base_p_digits_loop1.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨_, rfl⟩
  | succ k ih =>
    intro rank digits i hi
    unfold sampler.low_base_p_digits_loop1
    rw [loop.eq_def]; dsimp only
    have hlt : i < 8#usize := by change i.val < 8; omega
    have h8v : (8#usize).val = 8 := rfl
    obtain ⟨⟨q, d⟩, hdiv⟩ := qm31_div_pass_total platform rank
    obtain ⟨digits1, hdig1⟩ := array_update_ok_x8 digits i d (by rw [h8v]; omega)
    have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    have hbody : sampler.low_base_p_digits_loop1.body rank digits i =
        ok (.cont (q, digits1, Usize.wrapping_add i 1#usize)) := by
      unfold sampler.low_base_p_digits_loop1.body
      simp only [hlt, ↓reduceIte, hdiv, lift, bind_ok]
      show (do let a ← digits.update i d; ok (ControlFlow.cont (q, a, i.wrapping_add 1#usize))) = _
      simp only [hdig1, bind_tc_eq, bind_ok]
    rw [hbody]
    simp only [bind_ok]
    exact ih q digits1 (Usize.wrapping_add i 1#usize) (by omega)

private theorem low_base_p_digits_total (platform : I1.PlatformWord64)
    (block : Array U8 32#usize) :
    ∃ res, sampler.low_base_p_digits block = ok res := by
  unfold sampler.low_base_p_digits
  obtain ⟨rank1, hr1⟩ := low_base_p_digits_loop0_total platform block 8
    (Array.repeat 8#usize 0#u32) 0#usize (by decide)
  obtain ⟨⟨rank2, digits⟩, hr2⟩ := low_base_p_digits_loop1_total platform 8
    rank1 (Array.repeat 8#usize 0#u32) 0#usize (by decide)
  obtain ⟨r0, hr0⟩ := array_index_ok_x8 rank2 0#usize (by decide)
  simp only [hr1, hr2, bind_ok]
  show ∃ res, (do let i ← rank2.index_usize 0#usize; ok (digits, i)) = ok res
  simp only [hr0, bind_tc_eq, bind_ok]
  exact ⟨_, rfl⟩

private theorem decode8_total (digits : Array U32 8#usize) :
    ∃ w, sampler.decode8 digits = ok w := by
  unfold sampler.decode8
  obtain ⟨d0, h0⟩ := array_index_ok_x8 digits 0#usize (by decide)
  obtain ⟨d1, h1⟩ := array_index_ok_x8 digits 1#usize (by decide)
  obtain ⟨d2, h2⟩ := array_index_ok_x8 digits 2#usize (by decide)
  obtain ⟨d3, h3⟩ := array_index_ok_x8 digits 3#usize (by decide)
  obtain ⟨d4, h4⟩ := array_index_ok_x8 digits 4#usize (by decide)
  obtain ⟨d5, h5⟩ := array_index_ok_x8 digits 5#usize (by decide)
  obtain ⟨d6, h6⟩ := array_index_ok_x8 digits 6#usize (by decide)
  obtain ⟨d7, h7⟩ := array_index_ok_x8 digits 7#usize (by decide)
  obtain ⟨q0, hq0⟩ := canonical_qm31_total { c0 := { a := d0, b := d1 }, c1 := { a := d2, b := d3 } }
  obtain ⟨q1, hq1⟩ := canonical_qm31_total { c0 := { a := d4, b := d5 }, c1 := { a := d6, b := d7 } }
  simp only [h0, h1, h2, h3, h4, h5, h6, h7,
    aspis_core.field.CM31.new, aspis_core.field.wide_exact.WideExact.new,
    hq0, hq1, bind_ok]
  exact ⟨_, rfl⟩

theorem ordinary_sample_total (platform : I1.PlatformWord64) (block : Array U8 32#usize) :
    ∃ w, sampler.ordinary_sample block = ok w := by
  unfold sampler.ordinary_sample
  obtain ⟨⟨digits, q⟩, hlow⟩ := low_base_p_digits_total platform block
  obtain ⟨w, hw⟩ := decode8_total digits
  simp only [hlow, bind_ok]
  show ∃ w, sampler.decode8 digits = ok w
  exact ⟨w, hw⟩

private theorem add_small_base_p_loop_total (platform : I1.PlatformWord64) :
    ∀ (k : Nat) (digits : Array U32 8#usize) (addend : U32) (i : Usize),
      i.val + k = 8 →
      ∃ res, sampler.add_small_base_p_loop digits addend i = ok res := by
  intro k
  induction k with
  | zero =>
    intro digits addend i hi
    unfold sampler.add_small_base_p_loop
    rw [loop.eq_def]; dsimp only
    have hnot : ¬ (i < 8#usize) := by intro hc; change i.val < 8 at hc; omega
    have hbody : sampler.add_small_base_p_loop.body digits addend i = ok (.done (digits, addend)) := by
      unfold sampler.add_small_base_p_loop.body; simp only [hnot, ↓reduceIte]
    rw [hbody]; simp only [bind_ok]; exact ⟨_, rfl⟩
  | succ k ih =>
    intro digits addend i hi
    unfold sampler.add_small_base_p_loop
    rw [loop.eq_def]; dsimp only
    have hlt : i < 8#usize := by change i.val < 8; omega
    have h8v : (8#usize).val = 8 := rfl
    obtain ⟨di, hdi⟩ := array_index_ok_x8 digits i (by rw [h8v]; omega)
    let s : U64 := U64.wrapping_add (core.convert.num.FromU64U32.from di) (core.convert.num.FromU64U32.from addend)
    obtain ⟨r, hr⟩ := u64_rem_p_total s
    obtain ⟨d, hd⟩ := u64_div_p_total s
    obtain ⟨digits1, hdig1⟩ := array_update_ok_x8 digits i (UScalar.cast .U32 r)
      (by rw [h8v]; omega)
    have hi1v : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    have hbody : sampler.add_small_base_p_loop.body digits addend i =
        ok (.cont (digits1, UScalar.cast .U32 d, Usize.wrapping_add i 1#usize)) := by
      unfold sampler.add_small_base_p_loop.body
      dsimp only [s] at hr hd
      simp only [hlt, ↓reduceIte, hdi, hr, hdig1, hd, lift, bind_ok]
    rw [hbody]
    simp only [bind_ok]
    exact ih digits1 (UScalar.cast .U32 d) (Usize.wrapping_add i 1#usize) (by omega)

private theorem add_small_base_p_total (platform : I1.PlatformWord64)
    (digits : Array U32 8#usize) (addend : U32) :
    ∃ res, sampler.add_small_base_p digits addend = ok res := by
  unfold sampler.add_small_base_p
  obtain ⟨⟨digits1, add1⟩, hloop⟩ := add_small_base_p_loop_total platform 8 digits addend 0#usize (by decide)
  simp only [hloop, bind_ok]
  exact ⟨_, rfl⟩

theorem gamma_sample_total (platform : I1.PlatformWord64) (block : Array U8 32#usize) :
    ∃ w, sampler.gamma_sample block = ok w := by
  unfold sampler.gamma_sample
  obtain ⟨⟨digits, q⟩, hlow⟩ := low_base_p_digits_total platform block
  obtain ⟨⟨b1, digits1⟩, h1⟩ := add_small_base_p_total platform digits (U32.wrapping_add q 1#u32)
  cases b1 with
  | false =>
    obtain ⟨w, hw⟩ := decode8_total digits1
    simp only [hlow, lift, bind_ok]
    show ∃ w, (do
      let (wrapped, digits1) ← sampler.add_small_base_p digits (q.wrapping_add 1#u32)
      let digits2 ←
        if wrapped = true then (do let (_, digits3) ← sampler.add_small_base_p digits1 1#u32; ok digits3)
        else ok digits1
      sampler.decode8 digits2) = ok w
    simp only [h1, bind_tc_eq, bind_ok]
    show ∃ w, (do
      let digits2 ←
        if false = true then (do let (_, digits3) ← sampler.add_small_base_p digits1 1#u32; ok digits3)
        else ok digits1
      sampler.decode8 digits2) = ok w
    simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_eq, bind_ok]
    exact ⟨w, hw⟩
  | true =>
    obtain ⟨⟨b2, digits2⟩, h2⟩ := add_small_base_p_total platform digits1 1#u32
    obtain ⟨w, hw⟩ := decode8_total digits2
    simp only [hlow, lift, bind_ok]
    show ∃ w, (do
      let (wrapped, digits1) ← sampler.add_small_base_p digits (q.wrapping_add 1#u32)
      let digits2 ←
        if wrapped = true then (do let (_, digits3) ← sampler.add_small_base_p digits1 1#u32; ok digits3)
        else ok digits1
      sampler.decode8 digits2) = ok w
    simp only [h1, bind_tc_eq, bind_ok]
    show ∃ w, (do
      let digits2 ←
        if true = true then (do let (_, digits3) ← sampler.add_small_base_p digits1 1#u32; ok digits3)
        else ok digits1
      sampler.decode8 digits2) = ok w
    simp only [↓reduceIte, h2, bind_tc_eq, bind_ok]
    show ∃ w, (do let digits2 ← ok digits2; sampler.decode8 digits2) = ok w
    simp only [bind_tc_eq, bind_ok]
    exact ⟨w, hw⟩

#print axioms ordinary_sample_total
#print axioms gamma_sample_total

end PTOP.R2L.X8
end
