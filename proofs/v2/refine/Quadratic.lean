import Coeff
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic

def restoreEval (b a c t : G) := a + (b-a-a-c)*t + c*t^2

theorem restore_boundary (b a c : G) :
    restoreEval b a c 0 + restoreEval b a c 1 = b := by
  unfold restoreEval
  ring

abbrev DrawArray := Array Quintic 6#usize
abbrev RoundRow (i : Usize) := U8.wrapping_add ROW_ROUND (UScalar.cast .U8 i)

def ordinaryCoin (H : Bytes → Block) (d : Block) := RO.reduce sampleBasis (value (H (suffix d 1)))

theorem scalar_ordinary (H : Bytes → Block) (h : SHA H) (t : State) (row : U8)
    (b : Slice U8) (len : b.val.length < 2^32) :
    let d := H (absorbKey t row b)
    ∃ q, TranscriptF5.scalar_f sha t row b false =
      Result.ok (q,{t with state := H (suffix d 2)}) ∧ CanonF q ∧ absF q = ordinaryCoin H d := by
  intro d
  obtain ⟨q,r,c,e⟩ := ordinary_reduce (H (suffix d 1))
  refine ⟨q,?_,c,e⟩
  unfold d at *
  simp only [TranscriptF5.scalar_f,block H h t row b len,bind_ok,Aeneas.Std.uncurry,
    Bool.false_eq_true,↓reduceIte,r]

theorem set_draw (r : DrawArray) (i : Usize) (hi : i.val < 6) (q : Quintic) :
    let r' := Aeneas.Std.Array.set r i q
    Array.update r i q = Result.ok r' ∧ Array.index_usize r' i = Result.ok q := by
  have lt : i.val < r.val.length := by rw [r.property]; exact hi
  simp [Array.update,Array.index_usize,Aeneas.Std.Array.set,List.getElem?_eq_getElem lt,List.getElem?_set,hi]

theorem round_slice (cert : Slice U8) (len : cert.val.length = 480) (i : Usize) (hi : i.val < 6) :
    let j := Usize.wrapping_mul 80#usize i
    ∃ b, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
       cert { start := j, «end» := Usize.wrapping_add j 80#usize } = Result.ok b ∧
       b.val.length = 80 ∧ bytes b.val = slice (bytes cert.val) (80*i.val) 80 := by
  intro j
  have size : 480 < 2^UScalarTy.Usize.numBits := (480#usize).hBounds
  have hj : j.val = 80*i.val := by
    rw [show j = _ from rfl,Usize.wrapping_mul_val_eq,UScalar.size_def,UScalar.ofNatCore_val_eq,
      Nat.mod_eq_of_lt (by omega)]
  have hk : (Usize.wrapping_add j 80#usize).val = 80*i.val+80 := by
    rw [Usize.wrapping_add_val_eq,UScalar.size_def,UScalar.ofNatCore_val_eq,hj,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨b,r,e⟩ := leaf_slice cert j (Usize.wrapping_add j 80#usize) (by omega) (by omega)
  rw [hk,hj,Nat.add_sub_cancel_left] at e
  refine ⟨b,r,?_,e⟩
  have eq := congrArg List.length e
  simp [slice,bytes,len] at eq
  omega

#print axioms restore_boundary
#print axioms scalar_ordinary
#print axioms set_draw
#print axioms round_slice
end
end V2.Refine
