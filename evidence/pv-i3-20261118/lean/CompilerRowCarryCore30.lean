import CompilerRowCarryLoop30
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_statement.pool_v1
open incremental_merkle
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

theorem from_parts_inner30 (a : U64) (b : Array aspis_core.field.M31 8#usize)
    (c : Array (Array aspis_core.field.M31 8#usize) 20#usize) (d : Array (Array aspis_core.field.M31 8#usize) 21#usize)
    vim (h : ValidatedIncrementalMerkleTreeV1.from_parts a b c d = ok (.Ok vim)) :
    vim.inner = { next_leaf_index := a, root := b, frontier := c } ∧ vim.empty = d := by
  unfold ValidatedIncrementalMerkleTreeV1.from_parts at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r with r0 | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases Result.ok_injective hcf
  have fin := Result.ok_injective h
  cases fin
  exact ⟨rfl, rfl⟩

/-- `append_one_core_v1` against a carry chain: the stopping level of the leaf index, and the next frontier holds the
chain value at that level (when below 20). -/
theorem append_core30 (platform : I1.PlatformWord64) (n : Nat) (leaf_index : U64)
    (source_frontier : Array (Array aspis_core.field.M31 8#usize) 20#usize)
    (leaf : Array aspis_core.field.M31 8#usize)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) (cu : Nat → Array aspis_core.field.M31 8#usize)
    (hn : leaf_index.val = n)
    (hstep : ∀ l, l < 20 → bit30 n l = 1 → format.pool_v1_tree_parent (source_frontier[l]!) (cu l) = ok (cu (l + 1)))
    (hleaf : leaf = cu 0) tree receipt
    (h : append_one_core_v1 leaf_index source_frontier leaf empty = ok (.Ok (tree, receipt))) :
    ∃ t, Stop30 n 0 t ∧ (t < 20 → tree.frontier[t]! = cu t) := by
  unfold append_one_core_v1 at h
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  by_cases hcap : leaf_index = i
  · simp only [hcap, ↓reduceIte] at h
    cases Result.ok_injective h
  simp only [hcap, ↓reduceIte] at h
  obtain ⟨⟨fr, root, cl⟩, hl, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨nl, hnl, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨fr', c', l', hy, hst, hc⟩ := append_core_loop30 platform n leaf_index empty source_frontier cu hn hstep
    0#usize (by decide) source_frontier leaf (fun j _ _ => rfl) (by rw [hleaf]; rfl)
  have e := Result.ok_injective (hy.symm.trans hl)
  cases e
  simp only [POOL_DEPTH_val30] at h
  by_cases hd : cl = 20#usize
  · simp only [hd, ↓reduceIte] at h
    refine ⟨cl.val, hst, fun hlt => ?_⟩
    rw [hd] at hlt
    exact absurd hlt (by decide)
  · simp only [hd, ↓reduceIte] at h
    obtain ⟨fr1, hf1, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
    rcases r with root1 | err
    swap
    · simp only [] at h
      cases Result.ok_injective h
    simp only [] at h
    obtain ⟨rhlv, hrh, h⟩ := I1.bind_returns _ _ _ h
    have fin := Result.ok_injective h
    cases fin
    refine ⟨cl.val, hst, fun hlt => ?_⟩
    show fr1[cl.val]! = _
    rw [upd_val25 fr fr1 cl root hf1 cl.val, if_pos rfl]
    exact hc

theorem append_with_empty30 (platform : I1.PlatformWord64) (n : Nat) (T : IncrementalMerkleTreeV1)
    (leaf : Array aspis_core.field.M31 8#usize)
    (empty : Array (Array aspis_core.field.M31 8#usize) 21#usize) (cu : Nat → Array aspis_core.field.M31 8#usize)
    (hn : T.next_leaf_index.val = n)
    (hstep : ∀ l, l < 20 → bit30 n l = 1 → format.pool_v1_tree_parent (T.frontier[l]!) (cu l) = ok (cu (l + 1)))
    (hleaf : leaf = cu 0) tree receipt
    (h : IncrementalMerkleTreeV1.append_one_with_empty_roots T leaf empty = ok (.Ok (tree, receipt))) :
    ∃ t, Stop30 n 0 t ∧ (t < 20 → tree.frontier[t]! = cu t) := by
  unfold IncrementalMerkleTreeV1.append_one_with_empty_roots at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r with vim | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases Result.ok_injective hcf
  obtain ⟨hin, hem⟩ := from_parts_inner30 _ _ _ _ _ hr
  obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
  unfold ValidatedIncrementalMerkleTreeV1.append_one at hr1
  obtain ⟨r2, hr2, hr1⟩ := I1.bind_returns _ _ _ hr1
  rcases r2 with ⟨value⟩ | err
  swap
  · simp only [] at hr1
    cases Result.ok_injective hr1
    simp [core.result.Result.map] at h
  rcases value with ⟨inner, rc⟩
  simp only [] at hr1
  have e1 := Result.ok_injective hr1
  subst e1
  rw [hin, hem] at hr2
  have hc := append_core30 platform n _ _ leaf empty cu hn hstep hleaf inner rc hr2
  have htree : tree = inner := by
    unfold core.result.Result.map at h
    simp only [IncrementalMerkleTreeV1.append_one_with_empty_roots.closure.Insts.CoreOpsFunctionFnOnceTuplePairValidatedIncrementalMerkleTreeV1AppendOneV1PairIncrementalMerkleTreeV1AppendOneV1.call_once, ValidatedIncrementalMerkleTreeV1.into_inner, bind_ok] at h
    obtain ⟨mapped, hm, h⟩ := I1.bind_returns _ _ _ h
    have e2 : (inner, rc) = mapped := Result.ok_injective (show ok (inner, rc) = ok mapped from hm)
    have fin := Result.ok_injective h
    cases fin
    exact (congrArg Prod.fst e2).symm
  rw [htree]
  exact hc

#print axioms append_core30
#print axioms append_with_empty30
end I2
