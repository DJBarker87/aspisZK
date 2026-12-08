import R2LAttemptCCoverageBalanceModel

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

def semanticLimbValue (raw : SemanticCells) (beta : K) (k : Nat) : FieldInstance54.M31 :=
  PTOP.GuardModel.limb (iota (absQM31 raw[k/4]!) * iota (absQM31 beta)) ⟨k%4,by omega⟩

/-- One source semantic-cell multiplication and four writes, with the exact
flat coordinate range and unchanged frame. -/
theorem coverage_semantic_action_model (platform : PlatformWord64)
    (raw : SemanticCells) (cr : SemanticCanonical raw) (beta : K) (cb : ValueCanonical beta)
    (column : CoverageColumn) (cc : ∀ k,k<1344 → CanonM31 (coverageRead column k))
    (i : Usize) (hi : i.val<271) :
    ∃ out, coverageLimbsAction raw beta column i=ok out ∧
      (∀ k,k<1344 → CanonM31 (coverageRead out k)) ∧
      (∀ k,k<1344 → absM31 (coverageRead out k)=
        if 4*i.val≤k ∧ k<4*i.val+4 then semanticLimbValue raw beta k else absM31 (coverageRead column k)) := by
  obtain ⟨v,hv,cv,ev⟩ := qm31_mul_refines raw[i.val]! beta (cr _ hi) cb
  let a := Usize.wrapping_mul 4#usize i
  have ea : a.val=4*i.val := I2.wrap_mul_small platform 4#usize i (by change 4*i.val<65536;omega)
  have ha : a.val+3<1344 := by rw [ea];omega
  refine ⟨coverageInstall column a v,?_,coverage_install_canonical platform column a v ha cc cv,?_⟩
  · simp only [coverageLimbsAction,hv,bind_ok]
    exact (guard3_coverage_set_spec column a v).symm.trans (coverage_install_total platform column a v ha)
  · intro k hk
    rw [coverage_install_readback platform column a v ha k hk,ea]
    by_cases inside : 4*i.val≤k ∧ k<4*i.val+4
    · rw [if_pos inside,if_pos inside]
      have limb : k-4*i.val=k%4 := by omega
      have cell : k/4=i.val := by omega
      rw [limb,coverage_limb_model v ⟨k%4,by omega⟩]
      simp only [semanticLimbValue,ev,map_mul,cell]
    · rw [if_neg inside,if_neg inside]

/-- Symbolic traversal of the 271 semantic cells; the unused 260-word tail is
preserved on the whole allocated column. -/
theorem coverage_semantic_loop_model (platform : PlatformWord64)
    (raw : SemanticCells) (cr : SemanticCanonical raw) (beta : K) (cb : ValueCanonical beta)
    (fuel : Nat) (i : Usize) (column : CoverageColumn)
    (bound : i.val≤271) (budget : 271≤ i.val+fuel)
    (cc : ∀ k,k<1344 → CanonM31 (coverageRead column k)) :
    ∃ out, indexedModel 271 (fun k : Usize => k.val) (fun k => Usize.wrapping_add k 1#usize)
        (coverageLimbsAction raw beta) fuel column i=ok out ∧
      (∀ k,k<1344 → CanonM31 (coverageRead out k)) ∧
      (∀ k,k<1344 → absM31 (coverageRead out k)=
        if 4*i.val≤k ∧ k<1084 then semanticLimbValue raw beta k else absM31 (coverageRead column k)) := by
  induction fuel generalizing i column with
  | zero =>
    refine ⟨column,rfl,cc,?_⟩
    intro k hk
    rw [if_neg (by omega)]
  | succ fuel ih =>
    by_cases entered : i.val<271
    · obtain ⟨column1,step,cc1,frame⟩ := coverage_semantic_action_model platform raw cr beta cb column cc i entered
      have next := indexed_usize_progress platform 271 (by decide) i entered
      obtain ⟨out,ret,co,post⟩ := ih (Usize.wrapping_add i 1#usize) column1
        (by rw [next];omega) (by rw [next];omega) cc1
      refine ⟨out,?_,co,?_⟩
      · simp only [indexedModel,entered,ite_true,step,bind_ok,ret]
      · intro k hk
        rw [post k hk,next]
        by_cases later : 4*(i.val+1)≤k ∧ k<1084
        · rw [if_pos later,if_pos (by omega : 4*i.val≤k ∧ k<1084)]
        · rw [if_neg later,frame k hk]
          by_cases current : 4*i.val≤k ∧ k<4*i.val+4
          · rw [if_pos current,if_pos (by omega : 4*i.val≤k ∧ k<1084)]
          · rw [if_neg current,if_neg (by omega : ¬(4*i.val≤k ∧ k<1084))]
    · refine ⟨column,?_,cc,?_⟩
      · simp only [indexedModel,entered,ite_false]
      · intro k hk
        rw [if_neg (by omega)]

/-- Full emitted semantic-limb writer with every scalar return derived. -/
theorem coverage_semantic_limbs_model (platform : PlatformWord64)
    (raw : SemanticCells) (cr : SemanticCanonical raw) (beta : K) (cb : ValueCanonical beta)
    (column : CoverageColumn) (cc : ∀ k,k<1344 → CanonM31 (coverageRead column k)) :
    ∃ out, prover.guard3.coverage_semantic_limbs column raw beta=ok out ∧
      (∀ k,k<1344 → CanonM31 (coverageRead out k)) ∧
      (∀ k,k<1344 → absM31 (coverageRead out k)=
        if k<1084 then semanticLimbValue raw beta k else absM31 (coverageRead column k)) := by
  obtain ⟨out,ret,co,post⟩ := coverage_semantic_loop_model platform raw cr beta cb 271 0#usize column
    (by decide) (by decide) cc
  refine ⟨out,?_,co,?_⟩
  · rw [guard3_coverage_semantic_limbs_spec platform]
    exact ret
  · simpa only [show (0#usize).val=0 from rfl,Nat.mul_zero,Nat.zero_le,true_and] using post

#print axioms coverage_semantic_action_model
#print axioms coverage_semantic_loop_model
#print axioms coverage_semantic_limbs_model
end PTOP.R2L.C
end
