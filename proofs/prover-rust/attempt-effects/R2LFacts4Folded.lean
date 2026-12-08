import R2LFacts1Records
import R2LStages8

noncomputable section
namespace PTOP.R2L.Facts
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired
open PVSim PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Stages
set_option autoImplicit false
set_option maxHeartbeats 800000

/-! ## Fact 4: `FoldedLeafBytesMatchModel` (`R2LStages8.lean:23`) -/

private local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

private theorem usize_mul_val4 (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val * b.val < 2 ^ 32) :
    (Usize.wrapping_mul a b).val = a.val * b.val :=
  PlatformWord.usize_wrapping_mul_val a b h

private theorem usize_add_val4 (_platform : I1.PlatformWord64) (a b : Usize)
    (h : a.val + b.val < 2 ^ 32) :
    (Usize.wrapping_add a b).val = a.val + b.val :=
  PlatformWord.usize_wrapping_add_val a b h

private theorem slice_index_usize_eq4 {α : Type} [Inhabited α] (s : Slice α) (i : Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok s.val[i.val]! := by
  obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Slice.index_usize_spec s i (by simpa [Slice.length] using hi))
  rw [hx, hval, getElem!_pos s.val i.val hi]

private theorem shl_1_16_val (_platform : I1.PlatformWord64) :
    (Usize.wrapping_shl 1#usize 16#u32).val = 2 ^ 16 := by
  rw [PlatformWord.usize_wrapping_shl_val 1#usize 16#u32 (by decide) (by decide)]
  decide

private theorem folded_leaves_loop0_loop0_eq (platform : I1.PlatformWord64)
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (hwlen : 2 ^ 18 ≤ word.val.length)
    (u : Usize) (hu : u.val < 2 ^ 16) :
    ∀ (k : Nat) (hk : k ≤ 4) (s : Usize) (hs : s.val = 4 - k) (buf : Array U8 128#usize),
      ∃ out : Array U8 128#usize,
        prover.folded_leaves_loop0_loop0 word u buf s = ok out ∧
        (out.val.take 128).map sourceByte =
          (buf.val.take (32 * s.val)).map sourceByte ++
          (List.range k).flatMap (fun r =>
            (List.finRange 8).flatMap (fun limb =>
              le (wideExactLimb word.val[4 * u.val + (s.val + r)]! limb).val 4)) := by
  intro k
  induction k with
  | zero =>
    intro hk s hs buf
    have h4v : (4#usize).val = 4 := rfl
    have hnotlt : ¬ (s < 4#usize) := by
      intro h; have : s.val < (4#usize).val := h; omega
    have hs4 : s.val = 4 := by omega
    refine ⟨buf, ?_, by simp [hs4]⟩
    unfold prover.folded_leaves_loop0_loop0
    rw [loop]
    simp [prover.folded_leaves_loop0_loop0.body, hnotlt]
  | succ m ih =>
    intro hk s hs buf
    have h4v : (4#usize).val = 4 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have h32v : (32#usize).val = 32 := rfl
    have h128v : (128#usize).val = 128 := rfl
    have hs_lt : s.val < 4 := by omega
    have hlt : s < 4#usize := by show s.val < (4#usize).val; omega
    let lo := Usize.wrapping_mul 32#usize s
    have hlo : lo.val = 32 * s.val := by
      simpa [lo, h32v] using usize_mul_val4 platform 32#usize s (by rw [h32v]; omega)
    let s1 := Usize.wrapping_add s 1#usize
    have hs1 : s1.val = s.val + 1 := by
      simpa [s1, h1v] using usize_add_val4 platform s 1#usize (by rw [h1v]; omega)
    let hi := Usize.wrapping_mul 32#usize s1
    have hhi : hi.val = 32 * (s.val + 1) := by
      simpa [hi, h32v, hs1] using usize_mul_val4 platform 32#usize s1 (by rw [h32v, hs1]; omega)
    let i4u := Usize.wrapping_mul 4#usize u
    have hi4u : i4u.val = 4 * u.val := by
      simpa [i4u, h4v] using usize_mul_val4 platform 4#usize u (by rw [h4v]; omega)
    let idx := Usize.wrapping_add i4u s
    have hidx : idx.val = 4 * u.val + s.val := by
      simpa [idx, hi4u] using usize_add_val4 platform i4u s (by rw [hi4u]; omega)
    have hword_idx := slice_index_usize_eq4 word idx (by omega)
    obtain ⟨b32, hb32, hb32_map⟩ := wide_exact_to_le_bytes_eq platform word.val[idx.val]!
    have hord : lo ≤ hi := by show lo.val ≤ hi.val; omega
    have hbd : hi ≤ 128#usize := by show hi.val ≤ (128#usize).val; omega
    have hsize : (32#usize).val = hi.val - lo.val := by omega
    obtain ⟨⟨sl, back⟩, indexed, _, length, writeback⟩ := I2.spec_return7 _ _
      (Array.index_mut_SliceIndexRangeUsizeSlice.step buf { start := lo, «end» := hi } hord hbd)
    have lens : sl.len = b32.to_slice.len := by
      apply UScalar.eq_of_val_eq
      simpa only [Slice.len, Usize.ofNatCore_val_eq, Slice.length, Array.val_to_slice,
        Array.property] using length.trans hsize.symm
    have copied : core.slice.Slice.copy_from_slice core.marker.CopyU8 sl b32.to_slice =
        ok b32.to_slice := by simp only [core.slice.Slice.copy_from_slice, lens, ite_true]
    let buf1 := buf.setSlice! lo.val b32.val
    have written : back b32.to_slice = buf1 := by
      apply Aeneas.Std.Array.ext
      simpa only [buf1, Array.setSlice!_val, Array.val_to_slice] using writeback b32.to_slice
    have hstep : prover.folded_leaves_loop0_loop0.body word u buf s =
        ok (ControlFlow.cont (buf1, s1)) := by
      unfold prover.folded_leaves_loop0_loop0.body
      simp only [hlt, ↓reduceIte, lift, bind_tc_ok, lo, s1, hi, indexed, bind_tc_eq, bind_ok,
        Aeneas.Std.uncurry, i4u, idx, hword_idx, hb32, copied, written]
    obtain ⟨out, hout, hout_map⟩ := ih (by omega) s1 (by omega) buf1
    refine ⟨out, ?_, ?_⟩
    · unfold prover.folded_leaves_loop0_loop0
      rw [loop]; simp only [hstep, bind_ok]; exact hout
    · have hbuf1_take : buf1.val.take (32 * s1.val) = buf.val.take (32 * s.val) ++ b32.val := by
        have hlen_buf : buf.val.length = 128 := by simpa [h128v] using buf.property
        have hlen_b32 : b32.val.length = 32 := by simpa [h32v] using b32.property
        simp only [buf1, Array.setSlice!_val, List.setSlice!, hlo, hs1]
        have hmin : min b32.val.length (buf.val.length - 32 * s.val) = 32 := by omega
        rw [hmin, List.take_of_length_le (by omega : b32.val.length ≤ 32)]
        have htake1 : (buf.val.take (32 * s.val)).length = 32 * s.val := by
          rw [List.length_take]; omega
        have hlen12 : (buf.val.take (32 * s.val) ++ b32.val).length = 32 * (s.val + 1) := by
          simp [htake1, hlen_b32]; omega
        rw [List.take_append, hlen12, Nat.sub_self, List.take_zero, List.append_nil,
          List.take_of_length_le (le_of_eq hlen12)]
      rw [hout_map, hbuf1_take, List.map_append, List.append_assoc]
      congr 1
      rw [hb32_map, hidx]
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp [hs1, Nat.add_assoc, Nat.add_comm]

/-- Fact 4 proved: for EVERY folded word slice `word` of length `≥ 2^18` whose 8 canonical limbs
at each index `j < 2^18` match `modelWord ⟨j, _⟩`, `FoldedLeafBytesMatchModel word d` holds
for the `foldedPayload5` model input (using `encodeE23` for `u < 2^16` and 128 zero bytes for
`2^16 ≤ u < 2^18`). -/
theorem folded_leaf_bytes_match_model (platform : I1.PlatformWord64)
    (word : Slice aspis_core.field.wide_exact.WideExact)
    (hwlen : 2 ^ 18 ≤ word.val.length)
    (modelWord : Vector5 (2 ^ 18))
    (hlimbs : ∀ (j : Nat) (hj : j < 2 ^ 18) (k : Fin 8),
      (wideExactLimb word.val[j]! k).val = (modelWord ⟨j, hj⟩ k).val)
    (d : PModel.Input)
    (hd : ∀ u, u < 2 ^ 18 → d.payload u =
      if hu : u < 2 ^ 16 then
        (List.finRange 4).flatMap (fun s =>
          (List.finRange 8).flatMap (fun k => le (modelWord ⟨4 * u + s.val, by omega⟩ k).val 4))
      else List.replicate 128 0) :
    FoldedLeafBytesMatchModel word d := by
  intro u hu
  have h0v : (0#usize).val = 0 := rfl
  have h128v : (128#usize).val = 128 := rfl
  have hshl := shl_1_16_val platform
  by_cases hu16 : u.val < 2 ^ 16
  · have hlt : u < Usize.wrapping_shl 1#usize 16#u32 := by
      show u.val < (Usize.wrapping_shl 1#usize 16#u32).val; omega
    obtain ⟨out, hout, hout_map⟩ :=
      folded_leaves_loop0_loop0_eq platform word hwlen u hu16 4 (le_refl 4) 0#usize (by omega)
        (Array.repeat 128#usize 0#u8)
    have htake128 : out.val.take 128 = out.val := by
      have hlen : out.val.length = 128 := by simpa [h128v] using out.property
      exact List.take_of_length_le (by omega)
    refine ⟨out, by simp only [hlt, ↓reduceIte, hout], ?_⟩
    rw [← htake128, hout_map, h0v, hd u.val hu, dif_pos hu16]
    simp only [Nat.mul_zero, List.take_zero, List.map_nil, List.nil_append, Nat.zero_add]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, Fin.val_zero, Fin.val_succ, List.append_assoc]
    have hl0 : ∀ k : Fin 8, (wideExactLimb word.val[4 * u.val + 0]! k).val =
        (modelWord ⟨4 * u.val + 0, by omega⟩ k).val := fun k => hlimbs _ (by omega) k
    have hl1 : ∀ k : Fin 8, (wideExactLimb word.val[4 * u.val + 1]! k).val =
        (modelWord ⟨4 * u.val + 1, by omega⟩ k).val := fun k => hlimbs _ (by omega) k
    have hl2 : ∀ k : Fin 8, (wideExactLimb word.val[4 * u.val + 2]! k).val =
        (modelWord ⟨4 * u.val + 2, by omega⟩ k).val := fun k => hlimbs _ (by omega) k
    have hl3 : ∀ k : Fin 8, (wideExactLimb word.val[4 * u.val + 3]! k).val =
        (modelWord ⟨4 * u.val + 3, by omega⟩ k).val := fun k => hlimbs _ (by omega) k
    simp only [hl0, hl1, hl2, hl3]
  · have hnotlt : ¬ (u < Usize.wrapping_shl 1#usize 16#u32) := by
      intro h; have : u.val < (Usize.wrapping_shl 1#usize 16#u32).val := h; omega
    refine ⟨Array.repeat 128#usize 0#u8, by simp only [hnotlt, ↓reduceIte], ?_⟩
    rw [hd u.val hu, dif_neg hu16]
    simp [Array.repeat_val, h128v, List.map_replicate, sourceByte]

#print axioms folded_leaf_bytes_match_model
end PTOP.R2L.Facts
end
