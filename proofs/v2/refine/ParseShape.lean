import HeaderShape
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_format

open scoped Classical
theorem parse_shape (s : Slice U8) :
    parse_shape_f5 s = Result.ok (if wireHead (bytes s.val) then .Ok () else .Err .Parse) := by
  by_cases len : s.val.length = 65372
  · have n : Slice.len s = 65372#usize := UScalar.val_eq_imp _ _ len
    have first : ∃ a, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        s { «end» := 8#usize } = Result.ok a ∧ bytes a.val = (bytes s.val).take 8 := by
      simp [core.slice.index.SliceIndexRangeToUsizeSlice.index,Slice.length,len,List.slice,bytes]
    obtain ⟨a,ea,ha⟩ := first
    obtain ⟨z,ez,_,hz⟩ := region s 9#usize 16#usize 7 (by simp) (by simp [len])
    have cmp : core.cmp.impls.PartialEqShared.ne
        (Slice.Insts.CoreCmpPartialEqArray 8#usize core.cmp.PartialEqU8) a MAGIC =
        Result.ok (decide ((bytes s.val).take 8 ≠ magicBytes)) := by
      rw [← ha,MAGIC]
      exact slice_ne _ _
    have pad : bytes (Array.repeat 7#usize 0#u8).val = List.replicate 7 0 := rfl
    simp only [parse_shape_f5,proof_size,n,ne_eq,not_true_eq_false,↓reduceIte,bind_ok,
      ea,cmp,slice_at s 8#usize (by simp [len]),transport.Variant.tag,ez,slice_ne,pad,hz,
      UScalar.ofNatCore_val_eq,decide_eq_true_eq,bne_iff_ne]
    by_cases e : wireHead (bytes s.val)
    · obtain ⟨a1,a2,a3⟩ := (header_split s len).mp e
      simp only [e,a1,a2,a3,ne_eq,not_true_eq_false,↓reduceIte]
    rw [ite_eq_right e]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    exfalso
    apply e
    rw [header_split s len]
    tauto
  · have ne : Slice.len s ≠ 65372#usize := fun e => len (congrArg UScalar.val e)
    have bad : ¬wireHead (bytes s.val) := fun e => len (by simpa [bytes] using e.1)
    simp only [parse_shape_f5,proof_size,bind_ok,bne_iff_ne,ite_eq_left ne,ite_eq_right bad]

#print axioms parse_shape
end
end V2.Refine
