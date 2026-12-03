import Pin3FoldBase
import Pin3FoldAlgebra

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem u32_cast_usize_val (x : U32) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, ← UScalar.size_def]
  have hs := usize_size_ge
  have hx : x.val < 4294967296 := x.hBounds
  exact Nat.mod_eq_of_lt (by omega)

private theorem usize_wrapping_shr_val (a : Usize) (s : U32) (hs : s.val < 32) :
    (Usize.wrapping_shr a s).val = a.val / 2 ^ s.val := by
  have hmod : s.val % UScalarTy.Usize.numBits = s.val := by
    rcases usize_numBits_cases with h | h <;> rw [h] <;> exact Nat.mod_eq_of_lt (by omega)
  change (a.bv >>> (s.val % UScalarTy.Usize.numBits)).toNat = a.val / 2 ^ s.val
  rw [hmod, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem set_suffix_loop_spec
    (round remaining : U32) (assignment : Usize)
    (hrr : round.val + 1 + remaining.val = 10)
    (n : Nat) (point : Array aspis_core.field.QM31 10#usize) (offset : U32)
    (hn : offset.val + n = remaining.val)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!)
    (hpref : ∀ c, c ≤ round.val → point.val[c]! = point.val[c]!)
    (hsuf : ∀ c, round.val + 1 ≤ c → c < round.val + 1 + offset.val →
      absQM31 point.val[c]! = if assignment.val / 2 ^ (9 - c) % 2 = 0 then 0 else 1) :
    ∃ out, host_sumcheck.set_suffix_loop point round remaining assignment offset = ok out ∧
      (∀ c < 10, CanonQM31 out.val[c]!) ∧
      (∀ c ≤ round.val, out.val[c]! = point.val[c]!) ∧
      ∀ c, round.val + 1 ≤ c → c < 10 →
        absQM31 out.val[c]! = if assignment.val / 2 ^ (9 - c) % 2 = 0 then 0 else 1 := by
  induction n generalizing point offset with
  | zero =>
    have hge : ¬ (offset < remaining) := by
      intro h; have : offset.val < remaining.val := h; omega
    have hbody : host_sumcheck.set_suffix_loop.body round remaining assignment point offset = ok (.done point) := by
      unfold host_sumcheck.set_suffix_loop.body
      simp only [hge, ↓reduceIte]
    refine ⟨point, ?_, cpoint, fun c _ => rfl, fun c hc1 hc2 => hsuf c hc1 (by omega)⟩
    unfold host_sumcheck.set_suffix_loop
    exact loop_done_step _ _ _ hbody
  | succ n ih =>
    have hlt_nat : offset.val < remaining.val := by omega
    have hlt : offset < remaining := hlt_nat
    have h1u32 : (1#u32).val = 1 := rfl
    have hi_val : (U32.wrapping_sub remaining 1#u32).val = remaining.val - 1 :=
      u32_wrapping_sub_val remaining 1#u32 (by omega)
    have hi1_val : (U32.wrapping_sub (U32.wrapping_sub remaining 1#u32) offset).val =
        remaining.val - 1 - offset.val := by
      rw [u32_wrapping_sub_val _ offset (by omega), hi_val]
    have hi2_val : (Usize.wrapping_shr assignment (U32.wrapping_sub (U32.wrapping_sub remaining 1#u32) offset)).val =
        assignment.val / 2 ^ (remaining.val - 1 - offset.val) := by
      rw [usize_wrapping_shr_val _ _ (by omega), hi1_val]
    set i3 := (Usize.wrapping_shr assignment (U32.wrapping_sub (U32.wrapping_sub remaining 1#u32) offset)) &&& 1#usize
    have hi3_val : i3.val = assignment.val / 2 ^ (remaining.val - 1 - offset.val) % 2 := by
      have h1 : (1#usize).val = 1 := rfl
      change (Usize.wrapping_shr assignment _).val &&& (1#usize).val = _
      rw [hi2_val, h1, Nat.and_one_is_mod]
    set q : aspis_core.field.QM31 :=
      if i3 = 0#usize then aspis_core.field.QM31.ZERO else aspis_core.field.QM31.ONE
    have cq : CanonQM31 q := by
      dsimp only [q]; split_ifs
      · exact qm31_zero_canon
      · exact qm31_one_canon
    have aq : absQM31 q = if assignment.val / 2 ^ (remaining.val - 1 - offset.val) % 2 = 0 then 0 else 1 := by
      dsimp only [q]
      have hiff : i3 = 0#usize ↔ assignment.val / 2 ^ (remaining.val - 1 - offset.val) % 2 = 0 := by
        constructor
        · intro h; rw [← hi3_val, h]; rfl
        · intro h; apply UScalar.eq_of_val_eq; rw [hi3_val, h]; rfl
      by_cases h0 : assignment.val / 2 ^ (remaining.val - 1 - offset.val) % 2 = 0
      · simp [hiff.mpr h0, h0, qm31_zero_abs]
      · have hne : i3 ≠ 0#usize := fun h => h0 (hiff.mp h)
        simp [hne, h0, qm31_one_abs]
    have hi4_val : (U32.wrapping_add round 1#u32).val = round.val + 1 :=
      u32_wrapping_add_val round 1#u32 (by omega)
    have hi5_val : (U32.wrapping_add (U32.wrapping_add round 1#u32) offset).val =
        round.val + 1 + offset.val := by
      rw [u32_wrapping_add_val _ _ (by omega), hi4_val]
    set idx := UScalar.cast .Usize (U32.wrapping_add (U32.wrapping_add round 1#u32) offset)
    have hidx_val : idx.val = round.val + 1 + offset.val := by
      rw [u32_cast_usize_val, hi5_val]
    have hplen : point.val.length = 10 := by simpa using point.property
    have hidx_lt : idx.val < 10 := by omega
    have hupd : ∃ point1, Array.update point idx q = ok point1 ∧
        point1.val = point.val.set (round.val + 1 + offset.val) q := by
      simp [Array.update, hidx_lt]
      rw [hidx_val]
    obtain ⟨point1, hupd_eq, hupd_val⟩ := hupd
    have hoff1_val : (U32.wrapping_add offset 1#u32).val = offset.val + 1 :=
      u32_wrapping_add_val offset 1#u32 (by omega)
    have hbody : host_sumcheck.set_suffix_loop.body round remaining assignment point offset =
        ok (.cont (point1, U32.wrapping_add offset 1#u32)) := by
      unfold host_sumcheck.set_suffix_loop.body
      simp only [hlt, ↓reduceIte, lift, bind_ok]
      by_cases h0 : i3 = 0#usize
      · have hq0 : q = aspis_core.field.QM31.ZERO := by simp [q, h0]
        rw [hq0] at hupd_eq
        dsimp only [i3] at h0
        simp only [h0, ↓reduceIte, lift, bind_ok]
        change (do let a ← Array.update point idx aspis_core.field.QM31.ZERO; ok (ControlFlow.cont (a, U32.wrapping_add offset 1#u32))) = _
        rw [hupd_eq]; exact bind_ok _ _
      · have hq1 : q = aspis_core.field.QM31.ONE := by simp [q, h0]
        rw [hq1] at hupd_eq
        dsimp only [i3] at h0
        simp only [h0, ↓reduceIte, lift, bind_ok]
        change (do let a ← Array.update point idx aspis_core.field.QM31.ONE; ok (ControlFlow.cont (a, U32.wrapping_add offset 1#u32))) = _
        rw [hupd_eq]; exact bind_ok _ _
    have hpos_lt : round.val + 1 + offset.val < point.val.length := by omega
    have cpoint1 : ∀ c < 10, CanonQM31 point1.val[c]! := by
      intro c hc
      rw [hupd_val]
      by_cases heq : c = round.val + 1 + offset.val
      · subst heq; rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hpos_lt]; exact cq
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
        exact cpoint c hc
    have hsuf1 : ∀ c, round.val + 1 ≤ c → c < round.val + 1 + (U32.wrapping_add offset 1#u32).val →
        absQM31 point1.val[c]! = if assignment.val / 2 ^ (9 - c) % 2 = 0 then 0 else 1 := by
      intro c hc1 hc2
      rw [hupd_val]
      by_cases heq : c = round.val + 1 + offset.val
      · subst heq
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hpos_lt]
        simp only [Option.getD_some, aq]
        have : 9 - (round.val + 1 + offset.val) = remaining.val - 1 - offset.val := by omega
        rw [this]
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
        exact hsuf c hc1 (by omega)
    obtain ⟨out, hout, cout, hpref_out, hsuf_out⟩ :=
      ih point1 (U32.wrapping_add offset 1#u32) (by omega) cpoint1 (fun _ _ => rfl) hsuf1
    refine ⟨out, ?_, cout, ?_, hsuf_out⟩
    · unfold host_sumcheck.set_suffix_loop
      exact loop_cont_step _ _ _ _ hbody hout
    · intro c hc
      rw [hpref_out c hc, hupd_val, List.getElem!_eq_getElem?_getD,
        List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]

theorem set_suffix_spec
    (point : Array aspis_core.field.QM31 10#usize)
    (round remaining : U32) (assignment : Usize)
    (hrr : round.val + 1 + remaining.val = 10)
    (cpoint : ∀ c < 10, CanonQM31 point.val[c]!)
    (cs : Nat → QM31Exact) (s : QM31Exact)
    (hpref : ∀ c < round.val, absQM31 point.val[c]! = cs c)
    (hcur : absQM31 point.val[round.val]! = s) :
    ∃ out, host_sumcheck.set_suffix point round remaining assignment = ok out ∧
      (∀ c < 10, CanonQM31 out.val[c]!) ∧
      (∀ c ≤ round.val, out.val[c]! = point.val[c]!) ∧
      ∀ c < 10, absQM31 out.val[c]! = samplePoint 10 cs round.val s assignment.val c := by
  unfold host_sumcheck.set_suffix
  obtain ⟨out, hout, cout, hpref_out, hsuf_out⟩ :=
    set_suffix_loop_spec round remaining assignment hrr remaining.val point 0#u32
      (by simp) cpoint (fun _ _ => rfl) (fun c hc1 hc2 => by have : (0#u32).val = 0 := rfl; omega)
  refine ⟨out, hout, cout, hpref_out, ?_⟩
  intro c hc
  unfold samplePoint
  by_cases hlt : c < round.val
  · simp only [hlt, ↓reduceIte]
    rw [hpref_out c (by omega), hpref c hlt]
  · by_cases heq : c = round.val
    · rw [heq]; simp only [lt_irrefl, ↓reduceIte]
      rw [hpref_out round.val (le_refl _), hcur]
    · simp only [hlt, heq, ↓reduceIte]
      exact hsuf_out c (by omega) hc

#print axioms set_suffix_spec

end Pin3Fold
