import AspisPoolHashShape4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash3

theorem frontier_slice_eq4 (a b : Slice Digest12) :
    core.slice.cmp.PartialEqSlice.eq (Array.Insts.CoreCmpPartialEqArray 8#usize aspis_core.field.M31.Insts.CoreCmpPartialEqM31) a b =
      .ok (decide (a = b)) := by
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec
    (Array.Insts.CoreCmpPartialEqArray 8#usize aspis_core.field.M31.Insts.CoreCmpPartialEqM31) a b (by
      intro x y
      simp [Array.Insts.CoreCmpPartialEqArray,core.array.equality.PartialEqArray.ne,field_array_eq3,Array.eq_iff,bind_tc_eq])
  obtain ⟨out,he,hp⟩ := spec_result hs
  rw [he]
  cases out <;> simp_all

theorem frontier_eq_self4 (a : Frontier12) :
    core.array.equality.PartialEqArray.eq (Array.Insts.CoreCmpPartialEqArray 8#usize aspis_core.field.M31.Insts.CoreCmpPartialEqM31) a a = .ok true := by
  have hs := frontier_slice_eq4 (Array.to_slice a) (Array.to_slice a)
  simpa only [core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq,
    Array.to_slice,Slice.eq_iff,Slice.length,Array.length,Slice.from,Slice.val,
    Data.ListN.ListN.from_to_inverse,decide_true] using hs

theorem afterstate_eq_self4 (a : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1) :
    aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1.Insts.CoreCmpPartialEqPoolV1PairVerifiedAfterstateV1.eq a a = .ok true := by
  unfold aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1.Insts.CoreCmpPartialEqPoolV1PairVerifiedAfterstateV1.eq
  simp only [ite_true,field_array_eq3,decide_true,bind_ok,frontier_eq_self4]

#print axioms frontier_slice_eq4
#print axioms frontier_eq_self4
#print axioms afterstate_eq_self4
end AspisRefine.PoolHash4
end
