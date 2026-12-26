import FoldedRows
import Leaves
import LibraryLaws
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

abbrev KeyIter := core.slice.iter.Iter U64
def keyIter (x : RowKeys) (j : ℕ) : KeyIter := ⟨x.to_slice,j⟩
def rowIndex (k : U64) := UScalar.cast .U32 (U64.wrapping_shr k 8#u32)
def rowNumber (k : U64) := UScalar.cast .Usize (k &&& 255#u64)
def addr (i : Usize) := Usize.wrapping_add 12952#usize (openPos i)

theorem key_next (x : RowKeys) (j : Fin 21) :
    core.slice.iter.IteratorSliceIter.next (keyIter x j.val) =
      Result.ok (some (at21 x j),keyIter x (j.val+1)) := by
  have lt : j.val < x.val.length := by rw [x.property]; exact j.isLt
  simp [core.slice.iter.IteratorSliceIter.next,keyIter,j.isLt,at21,List.getElem?_eq_getElem lt]

theorem addr_val (i : Usize) (h : i.val ≤ 21) :
    (addr i).val = 12952+928*i.val := by
  have lo := UScalar.hSize 32440#usize
  change 32440 < _ at lo
  rw [addr,Usize.wrapping_add_val_eq,open_pos i h,UScalar.ofNatCore_val_eq,Nat.mod_eq_of_lt (by omega)]

theorem opening_read (b : Slice U8) (len : 32440 ≤ b.val.length) (k : U64)
    (j : Fin 21) (hj : (rowNumber k).val = j.val) :
    ∃ q, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b
        { start := addr (rowNumber k), «end» := addr (inc (rowNumber k)) } = Result.ok q ∧
      q.val.length = 928 ∧ leafKeys (bytes q.val) = openingsAt (bytes b.val) j := by
  have lt : (rowNumber k).val < 21 := hj.symm ▸ j.isLt
  have nxt := opening_inc _ lt
  have a := addr_val _ lt.le
  have z := addr_val (inc (rowNumber k)) (by omega)
  obtain ⟨q,e,l,h⟩ := region b (addr (rowNumber k)) (addr (inc (rowNumber k))) 928
    (by omega) (by omega)
  exact ⟨q,e,l,by rw [h,a,hj,wire_leaves]⟩

def writeLeaf (buf : Buffer) (d : Usize) (z : Block) :=
  put buf d (replaceD (get21 buf d) z)

#print axioms key_next
#print axioms addr_val
#print axioms opening_read
end
end V2.Refine
