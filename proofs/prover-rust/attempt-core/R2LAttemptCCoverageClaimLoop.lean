import R2LAttemptCCoverageClaimScaled

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

def coverageClaimCount (lane : Usize) : Nat := if lane=28#usize then 3 else 4

theorem coverage_claim_count_bound (lane : Usize) : coverageClaimCount lane≤4 := by
  unfold coverageClaimCount
  split <;> omega

theorem coverage_claim_enabled (lane kind : Usize) (hk : kind.val<4) :
    (lane≠28#usize ∨ kind.val<3) ↔ kind.val<coverageClaimCount lane := by
  unfold coverageClaimCount
  split <;> simp_all

/-- Source-order four-claim loop, including D's omitted last claim and the
frame on all 1344 allocated cells. Scaled returns are discharged separately. -/
theorem coverage_claim_loop_readback (platform : PlatformWord64)
    (alpha : Array K 10#usize) (lane row offset : Usize) (balance : Bool)
    (beta : K) (points : CoveragePoints) (values : Nat → K)
    (ho : offset.val+15<1344)
    (hv : ∀ kind : Usize,kind.val<4 →
      coverageScaledClaim alpha points row kind balance beta=ok (values kind.val) ∧
        ValueCanonical (values kind.val))
    (fuel : Nat) (kind : Usize) (column : CoverageColumn)
    (bound : kind.val≤4) (budget : 4≤kind.val+fuel)
    (cc : ∀ k,k<1344 → CanonM31 (coverageRead column k)) :
    ∃ out, indexedModel 4 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (coverageClaimsAction alpha lane row balance beta points offset) fuel column kind=ok out ∧
      (∀ k,k<1344 → CanonM31 (coverageRead out k)) ∧
      (∀ k,k<1344 → coverageRead out k =
        if offset.val+4*kind.val≤k ∧ k<offset.val+4*coverageClaimCount lane
        then weightLimb (values ((k-offset.val)/4)) ((k-offset.val)%4)
        else coverageRead column k) := by
  have last := coverage_claim_count_bound lane
  induction fuel generalizing kind column with
  | zero =>
    refine ⟨column,rfl,cc,?_⟩
    intro k hk
    have outside : ¬(offset.val+4*kind.val≤k ∧ k<offset.val+4*coverageClaimCount lane) := by omega
    rw [if_neg outside]
  | succ fuel ih =>
    by_cases entered : kind.val<4
    · obtain ⟨ret,can⟩ := hv kind entered
      obtain ⟨column1,step,cc1,frame⟩ := coverage_claim_action_readback platform alpha lane row kind offset balance
        beta points column ho entered (values kind.val) ret can cc
      have next := indexed_usize_progress platform 4 (by decide) kind entered
      obtain ⟨out,tail,co,post⟩ := ih (Usize.wrapping_add kind 1#usize) column1
        (by rw [next];omega) (by rw [next];omega) cc1
      refine ⟨out,?_,co,?_⟩
      · simp only [indexedModel,entered,ite_true,step,bind_ok,tail]
      · intro k hk
        rw [post k hk,next]
        by_cases later : offset.val+4*(kind.val+1)≤k ∧ k<offset.val+4*coverageClaimCount lane
        · have all : offset.val+4*kind.val≤k ∧ k<offset.val+4*coverageClaimCount lane := by omega
          rw [if_pos later,if_pos all]
        · rw [if_neg later,frame k hk]
          simp only [coverage_claim_enabled lane kind entered]
          by_cases current : kind.val<coverageClaimCount lane ∧ offset.val+4*kind.val≤k ∧ k<offset.val+4*kind.val+4
          · have all : offset.val+4*kind.val≤k ∧ k<offset.val+4*coverageClaimCount lane := by omega
            have block : (k-offset.val)/4=kind.val := by omega
            have limb : k-(offset.val+4*kind.val)=(k-offset.val)%4 := by omega
            rw [if_pos current,if_pos all,block,limb]
          · have outside : ¬(offset.val+4*kind.val≤k ∧ k<offset.val+4*coverageClaimCount lane) := by omega
            rw [if_neg current,if_neg outside]
    · refine ⟨column,?_,cc,?_⟩
      · simp only [indexedModel,entered,ite_false]
      · intro k hk
        have outside : ¬(offset.val+4*kind.val≤k ∧ k<offset.val+4*coverageClaimCount lane) := by omega
        rw [if_neg outside]

/-- Actual whole claim loop; no assumption that the loop returns. -/
theorem coverage_claims_loop_values (platform : PlatformWord64)
    (alpha : Array K 10#usize) (lane row offset : Usize) (balance : Bool)
    (beta : K) (points : CoveragePoints) (values : Nat → K)
    (ho : offset.val+15<1344)
    (hv : ∀ kind : Usize,kind.val<4 →
      coverageScaledClaim alpha points row kind balance beta=ok (values kind.val) ∧
        ValueCanonical (values kind.val))
    (column : CoverageColumn) (cc : ∀ k,k<1344 → CanonM31 (coverageRead column k)) :
    ∃ out, prover.guard3.coverage_claims_loop column alpha lane row balance beta points offset 0#usize=ok out ∧
      (∀ k,k<1344 → CanonM31 (coverageRead out k)) ∧
      (∀ k,k<1344 → coverageRead out k =
        if offset.val≤k ∧ k<offset.val+4*coverageClaimCount lane
        then weightLimb (values ((k-offset.val)/4)) ((k-offset.val)%4)
        else coverageRead column k) := by
  obtain ⟨out,ret,co,frame⟩ := coverage_claim_loop_readback platform alpha lane row offset balance beta points values ho hv
    4 0#usize column (by decide) (by decide) cc
  refine ⟨out,?_,co,?_⟩
  · rw [guard3_coverage_claims_loop_spec platform]
    exact ret
  · simpa only [show (0#usize).val=0 from rfl,Nat.mul_zero,Nat.add_zero] using frame

#print axioms coverage_claim_count_bound
#print axioms coverage_claim_enabled
#print axioms coverage_claim_loop_readback
#print axioms coverage_claims_loop_values
end PTOP.R2L.C
end
