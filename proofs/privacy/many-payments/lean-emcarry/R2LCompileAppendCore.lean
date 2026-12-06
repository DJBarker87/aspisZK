import R2LCompileAppendLoop

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 incremental_merkle
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Conditional canonicality of every returned frontier from the exact append
core. Errors and nonreturns are not excluded by an assumed totality row. -/
theorem append_core_frontier (index : U64)
    (frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (leaf : Array aspis_core.field.M31 8#usize)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (hf : CanonicalDigests frontier) (hc : I1.CanonDigest leaf) (he : CanonicalDigests empty)
    (tree : IncrementalMerkleTreeV1) (receipt : AppendOneV1)
    (h : append_one_core_v1 index frontier leaf empty = ok (.Ok (tree,receipt))) :
    CanonicalDigests tree.frontier := by
  unfold append_one_core_v1 at h
  obtain ⟨capacity,hcapacity,h⟩ := I1.bind_returns _ _ _ h
  split at h
  · cases Result.ok_injective h
  · obtain ⟨⟨fr,root,lv⟩,hl,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨hfr,hroot⟩ := append_loop_canonical index empty frontier leaf 0#usize he hf hc _ hl
    simp only [lift,bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · obtain ⟨loc,hloc,h⟩ := I1.bind_returns _ _ _ h
      have fin := Result.ok_injective h
      cases fin
      exact hfr
    · obtain ⟨fr',hupdate,h⟩ := I1.bind_returns _ _ _ h
      have hfr' := I1.array_update_preserves I1.CanonDigest fr hfr lv root hroot fr' hupdate
      obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
      cases r with
      | Err err => cases Result.ok_injective h
      | Ok root' =>
        obtain ⟨loc,hloc,h⟩ := I1.bind_returns _ _ _ h
        have fin := Result.ok_injective h
        cases fin
        exact hfr'

/-- Successful public append wrapper returns the same core frontier. Retains
only canonical input words; it assumes no validate/parent/allocation success. -/
theorem append_with_empty_frontier (source : IncrementalMerkleTreeV1)
    (leaf : Array aspis_core.field.M31 8#usize)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    (hf : CanonicalDigests source.frontier) (hc : I1.CanonDigest leaf) (he : CanonicalDigests empty)
    (tree : IncrementalMerkleTreeV1) (receipt : AppendOneV1)
    (h : IncrementalMerkleTreeV1.append_one_with_empty_roots source leaf empty = ok (.Ok (tree,receipt))) :
    CanonicalDigests tree.frontier := by
  unfold IncrementalMerkleTreeV1.append_one_with_empty_roots at h
  obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf,hcf,h⟩ := I1.bind_returns _ _ _ h
  rcases r with vim | err
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases Result.ok_injective hcf
  obtain ⟨hin,hem⟩ := I2.from_parts_inner30 _ _ _ _ _ hr
  obtain ⟨r1,hr1,h⟩ := I1.bind_returns _ _ _ h
  unfold ValidatedIncrementalMerkleTreeV1.append_one at hr1
  obtain ⟨r2,hr2,hr1⟩ := I1.bind_returns _ _ _ hr1
  rcases r2 with value | err
  swap
  · cases Result.ok_injective hr1
    simp [core.result.Result.map] at h
  rcases value with ⟨inner,rc⟩
  have e1 := Result.ok_injective hr1
  subst e1
  rw [hin,hem] at hr2
  have hc' := append_core_frontier source.next_leaf_index source.frontier leaf empty hf hc he inner rc hr2
  have htree : tree = inner := by
    unfold core.result.Result.map at h
    simp only [IncrementalMerkleTreeV1.append_one_with_empty_roots.closure.Insts.CoreOpsFunctionFnOnceTuplePairValidatedIncrementalMerkleTreeV1AppendOneV1PairIncrementalMerkleTreeV1AppendOneV1.call_once,
      ValidatedIncrementalMerkleTreeV1.into_inner,bind_ok] at h
    obtain ⟨mapped,hm,h⟩ := I1.bind_returns _ _ _ h
    have e2 : (inner,rc) = mapped := Result.ok_injective (show ok (inner,rc) = ok mapped from hm)
    have fin := Result.ok_injective h
    cases fin
    exact (congrArg Prod.fst e2).symm
  rw [htree]
  exact hc'

#print axioms append_core_frontier
#print axioms append_with_empty_frontier
end PTOP.R2L.Compile
