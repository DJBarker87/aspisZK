import SourceSparseValues
import SourceSuffixBits
import SourceTrailingBoolean

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Source sparse weights, with the trailing scan, suffix and prefix calls discharged.
The dense raw-weight join is a separate conclusion, not an input here. -/
theorem sparse_eq_weights_generated {Q : Type} [CommSemiring Q]
    (word64 : PlatformWord64) (D : K → Q)
    (mulRef : QM31MulRefinement ValueCanonical D)
    (point : Array K 10#usize)
    (hp : ∀ i, i < 10 → ValueCanonical point.val[i]!)
    (hOne : D aspis_core.field.QM31.ONE = 1) :
    ∃ (n trailing : U32) (suffix : Usize) (out : alloc.vec.Vec (Usize × K)),
      aspis_statement.constraints_v4.sparse_eq_weights point = ok out ∧
      n.val+trailing.val = 10 ∧ trailing.val ≤ 10 ∧ BooleanTail point trailing.val ∧
      suffix.val = sparseSuffixNat ((Array.to_slice point).drop (UScalar.cast .Usize n)) trailing.val ∧
      out.length = 2^n.val ∧ ∀ i, i < out.length →
        ∃ p : Usize, p.val = i ∧ out.val[i]!.1 = sparseNativeRow p trailing suffix ∧
          ValueCanonical out.val[i]!.2 ∧
          D out.val[i]!.2 = ∏ c ∈ Finset.range n.val,
            D (sparsePrefixFactor point p.val n.val c) := by
  obtain ⟨trailing,hcount,ht,hbool,_⟩ := trailing_boolean_count_correct word64 point
  let n := U32.wrapping_sub 10#u32 trailing
  have hnval : n.val = 10-trailing.val := by
    dsimp only [n]
    rw [PVSourcePort.M31.wrap_sub_val _ _ (by scalar_tac)]
    rfl
  have hn : n.val ≤ 10 := by omega
  let idx := UScalar.cast .Usize n
  have hidx : idx.val = n.val := by
    dsimp only [idx]
    rw [PVSourcePort.cast_nat]
    have hb : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits,word64]
    rw [hb,Nat.mod_eq_of_lt (by omega)]
  let coordinates := (Array.to_slice point).drop idx
  have hcoords : coordinates.length = trailing.val := by
    simp [coordinates,Slice.drop,hidx,hnval]
    omega
  have hindex : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice K)) point { start := idx } = ok coordinates := by
    have hbound : idx.val ≤ (Array.to_slice point).length := by simp; omega
    simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index,hbound,ite_true]
    rfl
  obtain ⟨suffix,hsuffix,hsuffixval⟩ := sparse_suffix_loop coordinates
  have hsval : suffix.val = sparseSuffixNat coordinates trailing.val := by
    rw [hsuffixval,sparse_suffix_word_value word64 _ _ (by omega),hcoords]
  obtain ⟨out,hout,hlen,hentries⟩ := sparse_rows_evaluation word64 D mulRef point n trailing suffix hn hp hOne
  dsimp only [n,idx] at hindex hout
  refine ⟨n,trailing,suffix,out,?_,by omega,ht,hbool,hsval,hlen,hentries⟩
  simp only [aspis_statement.constraints_v4.sparse_eq_weights,hcount,lift,bind_ok,
    hindex,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    hsuffix,hout]

#print axioms sparse_eq_weights_generated
end PVSim.SourceGuard
