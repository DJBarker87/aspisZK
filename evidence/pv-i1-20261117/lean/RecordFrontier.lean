import RecordLoop
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem records_array2_return (std : StdFromFnPreserves) (rawClosed : RawConversionClosure)
    (c : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1) (out : Array (Array U32 8#usize) 20#usize)
    (hc : (fun c => ∀ d ∈ c.frontier.val, CanonDigest d) c)
    (h : core.array.from_fn 20#usize records.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328 c = ok out) :
    ∀ d ∈ out.val, CanonArray d := by
  apply std _ _ _ _ CanonArray (fun c => ∀ d ∈ c.frontier.val, CanonDigest d) c out hc ?_ h
  intro c i x c' hc he
  change (do
    let d ← Array.index_usize c.frontier i
    let a ← raw d
    ok (a, c)) = ok (x, c') at he
  obtain ⟨d, hd, he⟩ := bind_returns _ _ _ he
  have cd := array_index_preserves CanonDigest _ hc i d hd
  obtain ⟨a, ha, he⟩ := bind_returns _ _ _ he
  have ca := rawClosed _ _ cd ha
  have eq := Result.ok_injective he
  cases eq
  exact ⟨ca, hc⟩

theorem records_array3_return (std : StdFromFnPreserves) (rawClosed : RawConversionClosure)
    (c : records.closure_3) (out : Array (Array U32 8#usize) 20#usize)
    (hc : (fun c => ∀ d ∈ c.val, CanonDigest d) c)
    (h : core.array.from_fn 20#usize records.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328 c = ok out) :
    ∀ d ∈ out.val, CanonArray d := by
  apply std _ _ _ _ CanonArray (fun c => ∀ d ∈ c.val, CanonDigest d) c out hc ?_ h
  intro c i x c' hc he
  change (do
    let d ← Array.index_usize c i
    let a ← raw d
    ok (a, c)) = ok (x, c') at he
  obtain ⟨d, hd, he⟩ := bind_returns _ _ _ he
  have cd := array_index_preserves CanonDigest _ hc i d hd
  obtain ⟨a, ha, he⟩ := bind_returns _ _ _ he
  have ca := rawClosed _ _ cd ha
  have eq := Result.ok_injective he
  cases eq
  exact ⟨ca, hc⟩

#print axioms records_array2_return
#print axioms records_array3_return
end I1
