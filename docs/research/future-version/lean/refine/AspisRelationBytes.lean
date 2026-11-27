import AspisCodecWide

namespace AspisRefine.Relation
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe

/-- All field reads in this lane are below index 29. No platform-width premise. -/
theorem field_index_no_wrap (i : Usize) (hi : i.val < 29) :
    (Usize.wrapping_mul i 32#usize).val = i.val * 32 ∧
    (Usize.wrapping_add i 1#usize).val = i.val + 1 ∧
    (Usize.wrapping_mul (Usize.wrapping_add i 1#usize) 32#usize).val = (i.val+1)*32 := by
  have hs : 1024 < UScalar.size .Usize := by
    simp only [UScalar.size_def, UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp_all
  have ha : (Usize.wrapping_add i 1#usize).val = i.val+1 := by
    rw [Usize.wrapping_add_val_eq]; simp only [show (1#usize).val = 1 from by scalar_tac]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_,ha,?_⟩
  · rw [Usize.wrapping_mul_val_eq]; simp only [show (32#usize).val = 32 from by scalar_tac]; exact Nat.mod_eq_of_lt (by omega)
  · rw [Usize.wrapping_mul_val_eq,ha]; simp only [show (32#usize).val = 32 from by scalar_tac]; exact Nat.mod_eq_of_lt (by omega)

def fieldChunk (bytes : Slice U8) (i : Nat) : Slice U8 :=
  Slice.from (bytes.val.drop (32*i) |>.take 32) (by
    have := bytes.property
    simp only [List.length_take,List.length_drop]
    omega)

/-- Exact source behaviour, including short-input panic and invalid-field panic.
Extra suffix bytes are ignored. -/
theorem field_read_cases (bytes : Slice U8) (i : Usize) (hi : i.val < 29) :
    weights.field bytes i =
      if (i.val+1)*32 ≤ bytes.val.length then
        (do let r ← aspis_core.field.wide_exact.WideExact.from_le_bytes (fieldChunk bytes i.val)
            core.option.Option.unwrap r)
      else Result.fail .panic := by
  obtain ⟨hm,ha,he⟩ := field_index_no_wrap i hi
  simp only [weights.field, Aeneas.Std.lift, bind_ok,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    UScalar.le_equiv, hm,he,Slice.length]
  have hb : i.val*32 ≤ (i.val+1)*32 := by omega
  simp only [hb,true_and]
  split
  · have hh : Slice.from (List.slice (i.val*32) ((i.val+1)*32) bytes.val) (by
        have := bytes.property
        simp only [List.slice,List.length_take,List.length_drop]
        omega) = fieldChunk bytes i.val := by
      apply Slice.ext
      simp [fieldChunk,List.slice,Nat.mul_comm,Nat.add_mul,Nat.mul_add]
    simp only [bind_ok,hh]
  · simp

/-- Canonical coefficient input, stated through the existing model decoder. -/
theorem field_read_refines (bytes : Slice U8) (i : Usize) (hi : i.val < 29)
    (hlen : (i.val+1)*32 ≤ bytes.val.length)
    (v : AspisWideTower.WideExact)
    (hcanon : AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (fieldChunk bytes i.val)) = some v) :
    ∃ z, weights.field bytes i = .ok z ∧ CanonE z ∧ absE z = v := by
  obtain ⟨r,hr,he,hc⟩ := wide_from_le_bytes_refines (fieldChunk bytes i.val)
  rw [hcanon] at he
  cases r with
  | none => simp at he
  | some z =>
    refine ⟨z,?_,hc z rfl,by simpa using he⟩
    rw [field_read_cases bytes i hi,if_pos hlen,hr]
    simp [core.option.Option.unwrap]

#print axioms field_index_no_wrap
#print axioms field_read_cases
#print axioms field_read_refines
end AspisRefine.Relation
