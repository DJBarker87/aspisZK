import RowRead
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem offset_step (r : U8) (h : r.val ≤ 27) :
    recordOffset r.val + 5 + (tagged r).2.val ≤ 8040 ∧
    (r.val < 27 → recordOffset (r.val+1) = recordOffset r.val + 5 + (tagged r).2.val) := by
  unfold recordOffset tagged
  split_ifs <;> simp only [UScalar.ofNatCore_val_eq] <;> omega

theorem cursor_end (r : U8) (h : r.val ≤ 27) (i : Usize)
    (hi : 16 + i.val = recordOffset r.val) :
    (rowEnd r i).val = i.val + 5 + (tagged r).2.val := by
  have u := (offset_step r h).1
  have low := UScalar.hSize 8040#usize
  change 8040 < _ at low
  rw [rowEnd,Usize.wrapping_add_val_eq,Usize.wrapping_add_val_eq,
    UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (show i.val + 5 < UScalar.size .Usize by omega),Nat.mod_eq_of_lt (by omega)]

theorem fetch_record (x : Bytes) (r : U8) (hr : r.val ≤ 27) (b : Slice U8)
    (len : b.val.length = 8024) (wire : bytes b.val = slice x 16 8024)
    (i : Usize) (hi : 16 + i.val = recordOffset r.val) :
    ∃ v, fetchRow b i (rowEnd r i) = Result.ok (some v) ∧ bytes v.val = rowRecord x r := by
  have bound := (offset_step r hr).1
  have e := cursor_end r hr i hi
  have le : i.val ≤ (rowEnd r i).val := by omega
  have lt : (rowEnd r i).val ≤ b.val.length := by omega
  have size : (rowEnd r i).val - i.val = 5 + (tagged r).2.val := by omega
  simp only [fetchRow,core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get,Slice.length,show i ≤ rowEnd r i from le,lt,and_self,↓reduceIte,
    Result.ok.injEq,Option.some.injEq,exists_eq_left',Slice.from_val,List.slice,size]
  change bytes ((b.val.drop i.val).take (5 + (tagged r).2.val)) = _
  rw [bytes,List.map_take,List.map_drop,← bytes,wire,slice,List.drop_take,List.drop_drop,
    List.take_take,min_eq_left (by omega),hi]
  rfl

#print axioms offset_step
#print axioms cursor_end
#print axioms fetch_record
end
end V2.Refine
