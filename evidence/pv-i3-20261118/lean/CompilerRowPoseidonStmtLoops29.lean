import CompilerRowPoseidonStmtInt29
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

/-- The three round-constant tables of the statement-side permutation hold canonical words. -/
theorem ext_init_canon29 : ∀ r, r < 4 → ∀ k, k < 16 →
    (((aspis_statement.poseidon2.EXTERNAL_INITIAL[r]!)[k]!).val < pM25) := by
  intro r hr k hk
  unfold aspis_statement.poseidon2.EXTERNAL_INITIAL
  revert r k
  decide +kernel

theorem ext_final_canon29 : ∀ r, r < 4 → ∀ k, k < 16 →
    (((aspis_statement.poseidon2.EXTERNAL_FINAL[r]!)[k]!).val < pM25) := by
  intro r hr k hk
  unfold aspis_statement.poseidon2.EXTERNAL_FINAL
  revert r k
  decide +kernel

theorem internal_canon29 : ∀ r, r < 14 → ((aspis_statement.poseidon2.INTERNAL[r]!).val < pM25) := by
  intro r hr
  unfold aspis_statement.poseidon2.INTERNAL
  revert r
  decide +kernel

theorem range_some29 (platform : I1.PlatformWord64) (n : Nat) (hn : n ≤ 1000)
    (iter : core.ops.range.Range Usize) iter1 k
    (he : iter.end.val = n) (hs : iter.start.val ≤ n)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (some k, iter1)) :
    k = iter.start ∧ iter1.start.val = iter.start.val + 1 ∧ iter1.end = iter.end ∧ iter.start.val < n := by
  have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
    simp only [UScalar.max, UScalarTy.numBits, Usize.numBits, platform]
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, hmax, he] at h
  split at h
  · rename_i hl
    cases Result.ok_injective h
    exact ⟨rfl, by simp, rfl, hl⟩
  · simp at h

theorem range_none29 (platform : I1.PlatformWord64) (n : Nat) (hn : n ≤ 1000)
    (iter : core.ops.range.Range Usize) iter1
    (he : iter.end.val = n) (hs : iter.start.val ≤ n)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (none, iter1)) :
    iter.start.val = n := by
  have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
    simp only [UScalar.max, UScalarTy.numBits, Usize.numBits, platform]
    omega
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, hmax, he] at h
  split at h <;> simp_all
  all_goals omega

#print axioms ext_init_canon29
#print axioms ext_final_canon29
#print axioms internal_canon29
#print axioms range_some29
#print axioms range_none29
end I2
