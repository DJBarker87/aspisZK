import CompilerRowCarryCore30
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
open incremental_merkle
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem from_parts_with_empty30 (a : U64) (b : Array aspis_core.field.M31 8#usize)
    (c : Array (Array aspis_core.field.M31 8#usize) 20#usize) (d : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    imtv (h : IncrementalMerkleTreeV1.from_parts_with_empty_roots a b c d = ok (.Ok imtv)) :
    imtv = { next_leaf_index := a, root := b, frontier := c } := by
  unfold IncrementalMerkleTreeV1.from_parts_with_empty_roots at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  rcases r with vim | e
  swap
  · simp only [] at h
    cases Result.ok_injective h
  simp only [] at h
  obtain ⟨imtv', hi, h⟩ := I1.bind_returns _ _ _ h
  have fin := Result.ok_injective h
  obtain ⟨hin, _⟩ := from_parts_inner30 _ _ _ _ _ hr
  have e1 : imtv' = vim.inner := Result.ok_injective (hi.symm.trans (show _ = ok vim.inner from rfl))
  injection fin with fin'
  rw [← fin', e1, hin]

/-- A successful `late_append` is the statement-side append of `output_pair` to the snapshot's tree: against any
carry chain `cu` (from `output_pair`, parent at every set bit), the afterstate's frontier holds `cu t` at the
stopping level `t` of the next pair index. -/
theorem late_append30 (platform : I1.PlatformWord64) records snapshot op val
    (h : late_append records snapshot op = ok (.Ok val)) :
    ∃ empty, pair_trace.pair_empty_roots = ok empty ∧
      ∀ cu : Nat → Array aspis_core.field.M31 8#usize,
        (∀ l, l < 20 → bit30 snapshot.next_pair_index.val l = 1 →
          format.pool_v1_tree_parent (snapshot.frontier[l]!) (cu l) = ok (cu (l + 1))) → op = cu 0 →
        ∃ t, Stop30 snapshot.next_pair_index.val 0 t ∧ (t < 20 → val.next_frontier[t]! = cu t) := by
  unfold late_append at h
  by_cases hc : (snapshot.sequence != snapshot.next_pair_index) = true
  · simp only [hc, ↓reduceIte] at h
    cases Result.ok_injective h
  simp only [hc, ↓reduceIte] at h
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
  have hT := from_parts_with_empty30 _ _ _ _ r0 hr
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
  refine ⟨empty, he, fun cu hstep hleaf => ?_⟩
  exact append_with_empty30 platform snapshot.next_pair_index.val _ op empty cu rfl hstep hleaf next w hr2

#print axioms late_append30
end I2
