import Pin3FoldBase

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem gather_lane_claims_loop_spec
    (table : Slice aspis_core.field.QM31) (half index : Usize)
    (hbound : 29 * half.val < 4294967296)
    (hlen : 29 * half.val ≤ table.val.length)
    (hidx : index.val < half.val)
    (n : Nat) (out : Array aspis_core.field.QM31 29#usize) (lane : Usize)
    (hn : lane.val + n = 29)
    (hacc : ∀ l, l < lane.val → out.val[l]! = table.val[l * half.val + index.val]!) :
    ∃ res, host_sumcheck.gather_lane_claims_loop table half index out lane = ok res ∧
      ∀ l < 29, res.val[l]! = table.val[l * half.val + index.val]! := by
  induction n generalizing out lane with
  | zero =>
    have hge : ¬ (lane < 29#usize) := by
      intro h; have : lane.val < 29 := h; omega
    have hbody : host_sumcheck.gather_lane_claims_loop.body table half index out lane = ok (.done out) := by
      unfold host_sumcheck.gather_lane_claims_loop.body
      simp only [hge, ↓reduceIte]
    refine ⟨out, ?_, fun l hl => hacc l (by omega)⟩
    unfold host_sumcheck.gather_lane_claims_loop
    exact loop_done_step _ _ _ hbody
  | succ n ih =>
    have hlt_nat : lane.val < 29 := by omega
    have hlt : lane < 29#usize := hlt_nat
    have hmul_lt : lane.val * half.val < 4294967296 := by
      have : lane.val * half.val ≤ 29 * half.val := Nat.mul_le_mul_right _ (by omega)
      omega
    have hmul : (Usize.wrapping_mul lane half).val = lane.val * half.val :=
      usize_wrapping_mul_val lane half hmul_lt
    have hadd_lt : (Usize.wrapping_mul lane half).val + index.val < 4294967296 := by
      rw [hmul]
      have : (lane.val + 1) * half.val ≤ 29 * half.val := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have hadd : (Usize.wrapping_add (Usize.wrapping_mul lane half) index).val =
        lane.val * half.val + index.val := by
      rw [usize_wrapping_add_val _ _ hadd_lt, hmul]
    have htab_lt : lane.val * half.val + index.val < table.val.length := by
      have : (lane.val + 1) * half.val ≤ 29 * half.val := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have htidx : Slice.index_usize table (Usize.wrapping_add (Usize.wrapping_mul lane half) index) =
        ok (table.val[lane.val * half.val + index.val]!) := by
      simp [Slice.index_usize, hadd, List.getElem?_eq_getElem htab_lt]
    have hout_len : out.val.length = 29 := by simpa using out.property
    have hout_lt : lane.val < out.val.length := by omega
    have hupd : ∃ out1, Array.update out lane (table.val[lane.val * half.val + index.val]!) = ok out1 ∧
        out1.val = out.val.set lane.val (table.val[lane.val * half.val + index.val]!) := by
      simp [Array.update, hlt_nat]
    obtain ⟨out1, hupd_eq, hupd_val⟩ := hupd
    have h1val : (1#usize).val = 1 := rfl
    have hlane1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
      usize_wrapping_add_val lane 1#usize (by omega)
    have hbody : host_sumcheck.gather_lane_claims_loop.body table half index out lane =
        ok (.cont (out1, Usize.wrapping_add lane 1#usize)) := by
      unfold host_sumcheck.gather_lane_claims_loop.body
      simp only [hlt, ↓reduceIte, htidx, hupd_eq, lift, bind_ok]
    have hacc1 : ∀ l, l < (Usize.wrapping_add lane 1#usize).val →
        out1.val[l]! = table.val[l * half.val + index.val]! := by
      intro l hl
      rw [hupd_val]
      by_cases heq : l = lane.val
      · subst heq
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hout_lt]
        rfl
      · have hltl : l < lane.val := by omega
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
        exact hacc l hltl
    obtain ⟨res, hres, hres_acc⟩ := ih out1 (Usize.wrapping_add lane 1#usize) (by omega) hacc1
    refine ⟨res, ?_, hres_acc⟩
    unfold host_sumcheck.gather_lane_claims_loop
    exact loop_cont_step _ _ _ _ hbody hres

theorem gather_lane_claims_spec
    (table : Slice aspis_core.field.QM31) (half index : Usize)
    (hbound : 29 * half.val < 4294967296)
    (hlen : 29 * half.val ≤ table.val.length)
    (hidx : index.val < half.val) :
    ∃ res, host_sumcheck.gather_lane_claims table half index = ok res ∧
      ∀ l < 29, res.val[l]! = table.val[l * half.val + index.val]! := by
  unfold host_sumcheck.gather_lane_claims
  exact gather_lane_claims_loop_spec table half index hbound hlen hidx 29
    (Array.repeat 29#usize aspis_core.field.QM31.ZERO) 0#usize (by simp)
    (fun l hl => by have : (0#usize).val = 0 := rfl; omega)

#print axioms gather_lane_claims_spec

end Pin3Fold
