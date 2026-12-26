import TaggedShape
import Branches
import LibraryLaws
import LeafBytes

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_format
noncomputable section
open scoped Classical

def tagHeader (r : U8) := [byte (tagged r).1] ++ le32 (tagged r).2.val

def validRecord (r : U8) (b : Bytes) :=
  b.length = 5 + (tagged r).2.val ∧ b.take 5 = tagHeader r

theorem record_tag (s : Slice U8) (pos : 0 < s.val.length) (t : U8) (l : Bytes) :
    (bytes s.val).take 5 = [byte t] ++ l ↔
      atByte s 0 = t ∧ slice (bytes s.val) 1 4 = l := by
  unfold atByte
  cases e : s.val with
  | nil => simp [e] at pos
  | cons a xs =>
    have inj : byte a = byte t ↔ a = t := by
      simpa [bytes] using equal_bytes [a] [t]
    simp [bytes,slice,inj]

theorem payload_slice (s : Slice U8) (h : 5 ≤ s.val.length) :
    ∃ d, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      s {start := 5#usize} = Result.ok d ∧ d.val = s.val.drop 5 := by
  simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index,Slice.length,h]

theorem record_size (r : U8) :
    (Usize.wrapping_add 5#usize (tagged r).2).val = 5 + (tagged r).2.val := by
  rw [Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have h := tagged_limits r
  have low := UScalar.hSize 2405#usize
  change 2405 < _ at low
  change 5 + _ < _
  omega

theorem parse_tagged (r : U8) (hr : r.val ≤ 27) (s : Slice U8) :
    (if validRecord r (bytes s.val) then
      ∃ d, parse_record_f5 r s = Result.ok (.Ok d) ∧ d.val = s.val.drop 5
    else parse_record_f5 r s = Result.ok (.Err .Semantic)) := by
  have bound := tagged_limits r
  have size : Slice.len s = Usize.wrapping_add 5#usize (tagged r).2 ↔
      (bytes s.val).length = 5 + (tagged r).2.val := by
    rw [← record_size]
    simp only [bytes,List.length_map]
    exact ⟨fun h => congrArg UScalar.val h,fun h => UScalar.val_eq_imp _ _ h⟩
  have form : row_shape_f5 r = Result.ok (some ((tagged r).1,(tagged r).2)) := emitted_shape r hr
  simp only [parse_record_f5,form,bind_ok,bind_lift,bne_iff_ne,ne_eq,
    size,validRecord]
  expandBranches
  simp only [erase_tuple,erase_uncurry,size]
  by_cases len : (bytes s.val).length = 5 + (tagged r).2.val
  · have enough : 5 ≤ s.val.length := by simp [bytes] at len; omega
    obtain ⟨a,ha,ea⟩ := leaf_slice s 1#usize 5#usize (by decide) enough
    obtain ⟨d,hd,ed⟩ := payload_slice s enough
    have word : (UScalar.cast .U32 (tagged r).2).val = (tagged r).2.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change _ < 4294967296; omega)
    have head := slice_at s 0#usize (show 0 < s.val.length by omega)
    change bytes a.val = slice (bytes s.val) 1 4 at ea
    simp only [len,not_true_eq_false,↓reduceIte,true_and,head,ha,hd,bind_ok,bind_lift,
      slice_ne,ea,word_bytes,word,tagHeader,record_tag s (by omega),
      UScalar.ofNatCore_val_eq,decide_eq_true_eq,bne_iff_ne,ne_eq]
    split_ifs <;> simp_all only [Result.ok.injEq,core.result.Result.Ok.injEq,
      exists_eq_left,true_and] <;> tauto
  · simp only [len,false_and,↓reduceIte,not_false_eq_true]

#print axioms record_tag
#print axioms payload_slice
#print axioms record_size
#print axioms parse_tagged
end
end V2.Refine
