import I3BoundaryLoop
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem array_tail_readback {α : Type} {n : Usize} (a : Array α n) (s : Slice α)
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice α)) a {start:=1#usize}=ok s) :
    s.val=a.val.drop 1 := by
  simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · cases Result.ok_injective h
    simp only [Slice.drop,Array.to_slice,Slice.from_val,show (1#usize).val=1 from rfl]
  · simp at h

theorem boundaryRemaining_bound (s : Slice aspis_core.field.QM31) (l : Fin 4) :
    boundaryRemaining s 0 l≤s.length*(2^32-1) := by
  unfold boundaryRemaining
  calc
    _ ≤ ∑ _i ∈ Finset.Ico 0 s.length, (2^32-1) := by
      apply Finset.sum_le_sum
      intro i _
      have hw := (limbWord s.val[i]! l.val).bv.isLt
      change (limbWord s.val[i]! l.val).val<2^32 at hw
      omega
    _ = s.length*(2^32-1) := by simp

theorem boundary_initial_readback (first : aspis_core.field.QM31) (l : Fin 4) :
    (Array.make 4#usize [
      U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from first.c0.a),
      U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from first.c0.b),
      U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from first.c1.a),
      U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from first.c1.b)])[l.val]!.val=
      2*(limbWord first l.val).val := by
  fin_cases l
  · change (U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from first.c0.a)).val=2*first.c0.a.val
    exact boundary_word_initial first.c0.a
  · change (U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from first.c0.b)).val=2*first.c0.b.val
    exact boundary_word_initial first.c0.b
  · change (U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from first.c1.a)).val=2*first.c1.a.val
    exact boundary_word_initial first.c1.a
  · change (U64.wrapping_mul 2#u64 (core.convert.num.FromU64U32.from first.c1.b)).val=2*first.c1.b.val
    exact boundary_word_initial first.c1.b

#print axioms array_tail_readback
#print axioms boundaryRemaining_bound
#print axioms boundary_initial_readback
end I3
