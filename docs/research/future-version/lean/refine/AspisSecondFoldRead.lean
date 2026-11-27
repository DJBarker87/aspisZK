import AspisFinalMessageRead
import AspisSecondFoldArithmetic

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe.verifier.candidate.one_tx

/-- The source selects [672,800) from each opening before reading its four
WideExact cells. Surplus opening bytes are ignored by this reader. -/
def finalSecondLeaf (record : Slice U8) : Slice U8 :=
  Slice.from (record.val.slice 672 800) (by
    have := List.slice_length_le 672 800 record.val
    have := record.property
    omega)

theorem final_second_leaf_slice (record : Slice U8) (hlen : 800 ≤ record.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) record
      {start := 672#usize, «end» := 800#usize} = Result.ok (finalSecondLeaf record) := by
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    finalSecondLeaf,hlen]

/-- Complete actual four-cell read constructor. Strict canonical decoding
is the byte-domain premise; the returned execution/value/canonicality facts
are proved, rather than supplied as a callback contract. -/
theorem final_second_values_read (record : Slice U8) (hlen : 800 ≤ record.val.length)
    (f : Fin 4 → AspisWideTower.WideExact)
    (hf : ∀ j : Fin 4, AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell (finalSecondLeaf record) j.val)) = some (f j)) :
    ∃ v : SecondValues, core.array.from_fn 4#usize
        second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact record = Result.ok v ∧
      ∀ j : Fin 4, CanonE (v.val[j.val]'(by simp)) ∧ absE (v.val[j.val]'(by simp)) = f j := by
  have hlen' : (finalSecondLeaf record).val.length = 128 := by
    simp only [finalSecondLeaf,Slice.from_val,List.slice_length]
    rw [Nat.min_eq_right (by omega)]
  have hs := final_second_leaf_slice record hlen
  simp only [core.slice.index.Slice.index] at hs
  have hcell (j : Usize) (hj : j.val < 4) :
      ∃ z, second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut record j =
          Result.ok (z,record) ∧ CanonE z ∧ absE z = f ⟨j.val,hj⟩ := by
    obtain ⟨z,hz,cz,ez⟩ := final_message_field_canonical (finalSecondLeaf record) j (by omega)
      (by rw [hlen']; omega) (f ⟨j.val,hj⟩) (hf ⟨j.val,hj⟩)
    refine ⟨z,?_,cz,ez⟩
    simp [second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut,
      core.slice.index.Slice.index,hs,hz]
  have h := core.array.from_fn.spec_stateless 4#usize
    second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact record
    (post := fun j v => (∀ hj : j < 4, CanonE v.1 ∧ absE v.1 = f ⟨j,hj⟩) ∧ v.2 = record)
    (by
      intro i hi
      obtain ⟨z,hz,cz,ez⟩ := hcell i hi
      change WP.spec (second_fold.closure.Insts.CoreOpsFunctionFnMutTupleUsizeWideExact.call_mut record i) _
      rw [hz]
      apply (WP.spec_ok _).mpr
      exact ⟨fun _ => ⟨cz,ez⟩,rfl⟩)
    (by intro i v hv; exact hv.2)
  obtain ⟨v,hv,ev⟩ := Final.result_of_spec _ _ h
  exact ⟨v,hv,fun j => (ev j.val (by simpa using j.isLt)).1 j.isLt⟩

#print axioms final_second_leaf_slice
#print axioms final_second_values_read
end AspisRefine
