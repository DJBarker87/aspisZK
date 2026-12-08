import R2LAttemptCGuardCoverageRank

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- The complete remaining lane family, before identification with an issued
GuardModel record. The source cursor, not the fuel, determines this family. -/
def guardRawCoveredFrom (raw : GuardRaw) (n : Usize) (start : Nat) : Prop :=
  ∀ lane : Usize,start ≤ lane.val → lane.val<16 → guardRawLanePass raw lane n

theorem guard_raw_covered_step (platform : I1.PlatformWord64)
    (raw : GuardRaw) (n lane : Usize) (entered : lane.val<16) :
    guardRawCoveredFrom raw n lane.val ↔
      guardRawLanePass raw lane n ∧ guardRawCoveredFrom raw n (Usize.wrapping_add lane 1#usize).val := by
  have next := indexed_usize_progress platform 16 (by decide) lane entered
  rw [next]
  constructor
  · intro all
    exact ⟨all lane le_rfl entered,fun j hj hb => all j (by omega) hb⟩
  · rintro ⟨current,tail⟩ j hj hb
    by_cases same : j.val=lane.val
    · have equal : j=lane := UScalar.eq_of_val_eq same
      simpa only [equal] using current
    · exact tail j (by omega) hb

theorem coverage_boolean_step (before after : Bool) (P T C : Prop)
    (active : before=true) (pass : after=true ↔ P) (family : C ↔ P ∧ T) :
    (after=true ∧ T) ↔ (before=true ∧ C) := by
  constructor
  · rintro ⟨ha,ht⟩
    exact ⟨active,family.mpr ⟨pass.mp ha,ht⟩⟩
  · rintro ⟨_,hc⟩
    obtain ⟨hp,ht⟩ := family.mp hc
    exact ⟨pass.mpr hp,ht⟩

/-- Cached native traversal returns exactly the conjunction of its remaining
rank tests. The invariant is only a statement about a cache that was computed.
Every native rank call is supplied by coverage_lane_rank; no success premise. -/
theorem coverage_model_rank_decision (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : I1.PlatformWord64)
    (raw : GuardRaw) (n : Usize) (width : n.val ≤ 112)
    (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!)
    (fuel : Nat) (full lane : Usize) (computed accepted : Bool)
    (budget : 16 ≤ lane.val+fuel)
    (cache : computed=true → full.val=guardRawPrivateRank raw n) :
    coverageModel raw n fuel full computed accepted lane =
      ok (decide (accepted=true ∧ guardRawCoveredFrom raw n lane.val)) := by
  induction fuel generalizing full lane computed accepted with
  | zero =>
    have all : guardRawCoveredFrom raw n lane.val := by
      intro j hj hb
      omega
    cases accepted <;> simp only [coverageModel,Bool.false_eq_true,false_and,
      decide_false,Bool.true_eq,true_and,all,decide_true]
  | succ fuel ih =>
    by_cases run : lane<16#usize ∧ accepted=true
    · have entered : lane.val<16 := run.1
      have next := indexed_usize_progress platform 16 (by decide) lane entered
      obtain ⟨full1,computed1,accepted1,success,cache1,pass⟩ :=
        coverage_lane_rank hAny hPair platform raw lane n full computed width canonical cache
      rw [coverageModel,if_pos run,success,bind_ok]
      dsimp! only
      rw [ih full1 (Usize.wrapping_add lane 1#usize) computed1 accepted1 (by rw [next];omega) cache1]
      have family := guard_raw_covered_step platform raw n lane entered
      have props : (accepted1=true ∧ guardRawCoveredFrom raw n (Usize.wrapping_add lane 1#usize).val) ↔
          accepted=true ∧ guardRawCoveredFrom raw n lane.val := by
        exact coverage_boolean_step accepted accepted1 _ _ _ run.2 pass family
      apply congrArg Result.ok
      exact decide_eq_decide.mpr props
    · rw [coverageModel,if_neg run]
      by_cases active : accepted=true
      · have stopped : ¬lane.val<16 := by
          intro h
          exact run ⟨h,active⟩
        have all : guardRawCoveredFrom raw n lane.val := by
          intro j hj hb
          omega
        simp only [active,all,true_and,decide_true]
      · have falseValue : accepted=false := Bool.eq_false_iff.mpr active
        simp only [falseValue,Bool.false_eq_true,false_and,decide_false]

/-- Mathematical all-result equation for exact guard_covered on canonical
raw words. Its remaining gap to B_early16 is the issued-weight/record binding. -/
theorem guard_covered_rank_decision (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : I1.PlatformWord64)
    (raw : GuardRaw) (n : Usize) (width : n.val ≤ 112)
    (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!) :
    prover.guard_covered raw n=ok (decide (guardRawCoveredFrom raw n 0)) := by
  rw [guard_covered_spec platform,
    coverage_model_rank_decision hAny hPair platform raw n width canonical 16 n 0#usize false true (by decide)
      (by intro h;cases h)]
  simp only [Bool.true_eq,true_and,show (0#usize).val=0 from rfl]

#print axioms coverage_boolean_step
#print axioms guard_raw_covered_step
#print axioms coverage_model_rank_decision
#print axioms guard_covered_rank_decision
end PTOP.R2L.C
end
