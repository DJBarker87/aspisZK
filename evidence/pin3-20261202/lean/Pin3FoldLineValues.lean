import Pin3FoldBase
import Pin3FoldAlgebra
import Pin3FoldLineValuesLane

set_option maxRecDepth 16384

noncomputable section
namespace Pin3Fold
open Aeneas Aeneas.Std Result ProverAspis

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

private theorem line_values_loop_spec
    (table : Slice aspis_core.field.QM31) (size half : Usize)
    (sample : U32) (flip : Bool)
    (hsamp : CanonM31 sample)
    (hsize : size.val = 2 * half.val)
    (hhalf_le : half.val ≤ 512)
    (htlen : 29 * size.val ≤ table.val.length)
    (ctab : ∀ i < 29 * size.val, CanonQM31 table.val[i]!)
    (n : Nat) (out : alloc.vec.Vec aspis_core.field.QM31) (lane : Usize)
    (hn : lane.val + n = 29)
    (hlen : out.val.length = lane.val * half.val)
    (cout : ∀ q ∈ out.val, CanonQM31 q)
    (hacc : ∀ l < lane.val, ∀ k < half.val,
      absQM31 out.val[l * half.val + k]! =
        lineStep (sample.val : QM31Exact) flip half.val
          (fun idx => absQM31 table.val[l * size.val + idx]!) k) :
    ∃ res, host_sumcheck.line_values_loop table size sample flip half out lane = ok res ∧
      res.val.length = 29 * half.val ∧
      (∀ q ∈ res.val, CanonQM31 q) ∧
      ∀ l < 29, ∀ k < half.val,
        absQM31 res.val[l * half.val + k]! =
          lineStep (sample.val : QM31Exact) flip half.val
            (fun idx => absQM31 table.val[l * size.val + idx]!) k := by
  induction n generalizing out lane with
  | zero =>
    have hge : ¬ (lane < 29#usize) := by
      intro h; have : lane.val < 29 := h; omega
    have hbody : host_sumcheck.line_values_loop.body table size sample flip half out lane = ok (.done out) := by
      unfold host_sumcheck.line_values_loop.body
      simp only [hge, ↓reduceIte]
    refine ⟨out, ?_, by rw [hlen, show lane.val = 29 by omega], cout,
      fun l hl k hk => hacc l (by omega) k hk⟩
    unfold host_sumcheck.line_values_loop
    exact loop_done_step _ _ _ hbody
  | succ n ih =>
    have hlt_nat : lane.val < 29 := by omega
    have hlt : lane < 29#usize := hlt_nat
    have hbase : (Usize.wrapping_mul lane size).val = lane.val * size.val :=
      usize_wrapping_mul_val lane size (by nlinarith)
    have hbase_bound : (Usize.wrapping_mul lane size).val + 2 * half.val ≤ table.val.length := by
      rw [hbase, ← hsize]
      have : (lane.val + 1) * size.val ≤ 29 * size.val := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have htab_bound : (Usize.wrapping_mul lane size).val + 2 * half.val < 4294967296 := by
      rw [hbase]; nlinarith
    have ctab_lane : ∀ idx < 2 * half.val, CanonQM31 table.val[(Usize.wrapping_mul lane size).val + idx]! := by
      intro idx hidx; rw [hbase]; exact ctab _ (by nlinarith)
    obtain ⟨out1, hl1, hlen1, cout1, hold1, hnew1⟩ :=
      line_values_lane_spec table (Usize.wrapping_mul lane size) half sample flip hsamp
        hbase_bound htab_bound ctab_lane out (by rw [hlen]; nlinarith) cout
    have h1val : (1#usize).val = 1 := rfl
    have hlane1 : (Usize.wrapping_add lane 1#usize).val = lane.val + 1 :=
      usize_wrapping_add_val lane 1#usize (by omega)
    have hbody : host_sumcheck.line_values_loop.body table size sample flip half out lane =
        ok (.cont (out1, Usize.wrapping_add lane 1#usize)) := by
      unfold host_sumcheck.line_values_loop.body
      simp only [hlt, ↓reduceIte, hl1, lift, bind_ok]
    have hlen1' : out1.val.length = (Usize.wrapping_add lane 1#usize).val * half.val := by
      rw [hlen1, hlen, hlane1]; ring
    have hacc1 : ∀ l < (Usize.wrapping_add lane 1#usize).val, ∀ k < half.val,
        absQM31 out1.val[l * half.val + k]! =
          lineStep (sample.val : QM31Exact) flip half.val
            (fun idx => absQM31 table.val[l * size.val + idx]!) k := by
      intro l hl k hk
      by_cases hltl : l < lane.val
      · have hpos : l * half.val + k < out.val.length := by rw [hlen]; nlinarith
        rw [hold1 _ hpos]
        exact hacc l hltl k hk
      · have heql : l = lane.val := by omega
        subst heql
        rw [← hlen, hnew1 k hk]
        simp only [hbase]
    obtain ⟨res, hres, hres_len, cres, ares⟩ :=
      ih out1 (Usize.wrapping_add lane 1#usize) (by omega) hlen1' cout1 hacc1
    refine ⟨res, ?_, hres_len, cres, ares⟩
    unfold host_sumcheck.line_values_loop
    exact loop_cont_step _ _ _ _ hbody hres

theorem line_values_spec
    (table : Slice aspis_core.field.QM31) (size : Usize)
    (sample : U32) (flip : Bool)
    (hsamp : CanonM31 sample)
    (half_nat : Nat) (hsize : size.val = 2 * half_nat) (hhalf_le : half_nat ≤ 512)
    (htlen : 29 * size.val ≤ table.val.length)
    (ctab : ∀ i < 29 * size.val, CanonQM31 table.val[i]!) :
    ∃ res, host_sumcheck.line_values table size sample flip = ok res ∧
      res.val.length = 29 * half_nat ∧
      (∀ q ∈ res.val, CanonQM31 q) ∧
      ∀ l < 29, ∀ k < half_nat,
        absQM31 res.val[l * half_nat + k]! =
          lineStep (sample.val : QM31Exact) flip half_nat
            (fun idx => absQM31 table.val[l * size.val + idx]!) k := by
  unfold host_sumcheck.line_values
  have hdiv : ∃ half, size / 2#usize = ok half ∧ half.val = half_nat := by
    have h2 : ((2#usize : Usize).bv != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro heq
      have h1 : (2#usize : Usize).val = 0 := by
        change (2#usize : Usize).bv.toNat = 0; rw [heq]; rfl
      have h2v : (2#usize : Usize).val = 2 := rfl
      omega
    refine ⟨⟨BitVec.udiv size.bv (2#usize : Usize).bv⟩, ?_, ?_⟩
    · change UScalar.div size 2#usize = _
      unfold UScalar.div
      simp only [h2, ↓reduceIte]
    · change (BitVec.udiv size.bv (2#usize : Usize).bv).toNat = half_nat
      have hdiv_nat := @BitVec.toNat_udiv _ size.bv (2#usize : Usize).bv
      have h2v : (2#usize : Usize).val = 2 := rfl
      exact hdiv_nat.trans (by change size.val / (2#usize : Usize).val = half_nat; rw [h2v]; omega)
  obtain ⟨half, hhalf_eq, hhalf_val⟩ := hdiv
  simp only [hhalf_eq, lift, bind_ok]
  set out0 := alloc.vec.Vec.with_capacity aspis_core.field.QM31 (Usize.wrapping_mul 29#usize half)
  have hout0_len : out0.val.length = (0#usize).val * half.val := by
    simp [out0, alloc.vec.Vec.with_capacity]
  obtain ⟨res, hres, hres_len, cres, ares⟩ :=
    line_values_loop_spec table size half sample flip hsamp (by omega) (by omega) htlen ctab
      29 out0 0#usize (by simp) hout0_len (by simp [out0, alloc.vec.Vec.with_capacity])
      (fun l hl => by exfalso; have : (0#usize).val = 0 := rfl; omega)
  refine ⟨res, hres, by rwa [hhalf_val] at hres_len, cres, ?_⟩
  intro l hl k hk
  simpa [hhalf_val] using ares l hl k (by omega)

#print axioms line_values_spec

end Pin3Fold
