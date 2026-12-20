import LineCubic
import PrepHorner
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem vector_read {data values} (decoded : Decoded data 120 values) (i : Usize)
    (bound : i.val < 120) :
    ∃ v, Slice.index_usize (alloc.vec.Vec.deref values) i = Result.ok v ∧
      CanonF v ∧ absF v = readF (bytes data.val) i.val := by
  obtain ⟨v,ev,cv,rv⟩ := decoded.2 i.val bound
  refine ⟨v,?_,cv,rv⟩
  simp [Slice.index_usize,alloc.vec.Vec.deref,ev]

theorem endpoint_read {ood : Slice U8} (good : wordsOK (bytes ood.val) 1800)
    (i : Usize) (bound : i.val < 90) :
    ∃ v, f5w24_weights.field_f ood i = Result.ok v ∧
      CanonF v ∧ absF v = readF (bytes ood.val) i.val := by
  have size := good.1
  rw [bytes_length] at size
  obtain ⟨v,ev,cv,rv⟩ := field_read ood i (by omega)
  refine ⟨v,ev,cv.mpr ?_,rv⟩
  intro j hj
  rw [show 20*i.val + 4*j = 4*(5*i.val+j) by omega]
  exact good.2 _ (by omega)

theorem col_offset (k j : Usize) (le : k.val ≤ 90) (lt : j.val < 30) :
    (Usize.wrapping_add k j).val = k.val + j.val := by
  have bound := UScalar.hSize 120#usize
  rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt (by change 120 < _ at bound; omega)]

def columnValue (data ood : Bytes) (t : F) (i : ℕ) :=
  let x := readF ood (60+i) * t + readF ood (30+i)
  let y := (x * t + readF ood i) * t + readF data (90+i)
  ((y * t + readF data (60+i)) * t + readF data (30+i)) * t + readF data i

abbrev Columns := Array Quintic 30#usize

def ColumnsOK (data ood : Bytes) (t : F) (out : Columns) (n : ℕ) :=
  ∀ i < n, ∃ z, out.val[i]? = some z ∧ CanonF z ∧ absF z = columnValue data ood t i

theorem column_next {data ood t} {out : Columns} {j : Usize}
    (pre : ColumnsOK data ood t out j.val) (lt : j.val < 30)
    {z : Quintic} (hz : CanonF z) (e : absF z = columnValue data ood t j.val) :
    ∃ out', Array.update out j z = Result.ok out' ∧ ColumnsOK data ood t out' (j.val+1) := by
  refine ⟨Aeneas.Std.Array.set out j z,by simp [Array.update,Aeneas.Std.Array.set,lt],?_⟩
  intro i hi
  rw [Array.set_val_eq]
  by_cases eq : j.val = i
  · subst i
    exact ⟨z,by simp [lt],hz,e⟩
  rw [List.getElem?_set_ne eq]
  exact pre i (by omega)

#print axioms vector_read
#print axioms endpoint_read
#print axioms col_offset
#print axioms column_next
end
end V2.Refine
