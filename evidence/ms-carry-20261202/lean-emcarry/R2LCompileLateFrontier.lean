import R2LCompileAppendCore

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 incremental_merkle pair_forest_trace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Canonicality propagates through the exact statement-side late append.
The empty-root supplier is I1's symbolic recurrence theorem. -/
theorem late_append_frontier (records : pair_forest_copy_builder.CopyRecords)
    (snapshot : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (op : Array aspis_core.field.M31 8#usize)
    (val : pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (hf : CanonicalDigests snapshot.frontier) (hc : I1.CanonDigest op)
    (h : late_append records snapshot op = ok (.Ok val)) :
    CanonicalDigests val.next_frontier := by
  unfold late_append at h
  by_cases hseq : (snapshot.sequence != snapshot.next_pair_index) = true
  · simp only [hseq, ↓reduceIte] at h
    cases Result.ok_injective h
  simp only [hseq, ↓reduceIte] at h
  obtain ⟨empty, he, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with r1u | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases Result.ok_injective hcf
  obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3, hr3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
  rcases r3 with val1 | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
    cases Result.ok_injective hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
  cases Result.ok_injective hcf1
  rcases val1 with ⟨next, w⟩
  obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  cases b
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have fin := Result.ok_injective h
  cases fin
  rcases r with r0 | e0
  swap
  · simp only [core.result.Result.map_err] at hr1
    obtain ⟨m, hm, hr1⟩ := I1.bind_returns _ _ _ hr1
    cases Result.ok_injective hr1
  simp only [core.result.Result.map_err] at hr1
  have hr0 : r0 = r1u := by
    have e := Result.ok_injective hr1
    injection e
  subst hr0
  have hT := I2.from_parts_with_empty30 _ _ _ _ r0 hr
  subst hT
  rcases r2 with r2u | e2
  swap
  · simp only [core.result.Result.map_err] at hr3
    obtain ⟨m, hm, hr3⟩ := I1.bind_returns _ _ _ hr3
    cases Result.ok_injective hr3
  simp only [core.result.Result.map_err] at hr3
  have hr2u : r2u = (next, w) := by
    have e := Result.ok_injective hr3
    injection e
  subst hr2u
  have hce : CanonicalDigests empty := I1.empty_roots_closure empty he
  exact append_with_empty_frontier _ op empty hf hc hce next w hr2

#print axioms late_append_frontier
end PTOP.R2L.Compile
