import R2LAttemptCGuardRawRanks
import R2LAttemptCGuardCache

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

def guardRawPrivateRank (raw : GuardRaw) (n : Usize) : Nat :=
  Module.finrank M31Exact (Submodule.span M31Exact (guardNativePrivateSet raw n))

def guardRawLaneRank (raw : GuardRaw) (lane n : Usize) : Nat :=
  Module.finrank M31Exact (Submodule.span M31Exact (guardNativeLaneSet raw lane n))

def guardRawLanePass (raw : GuardRaw) (lane n : Usize) : Prop :=
  guardRawLaneRank raw lane n=n.val ∨ guardRawLaneRank raw lane n=guardRawPrivateRank raw n

/-- Dimension bounds come from the actual ambient vector space, with no
assumption about a returned rank or a desired model equality. -/
theorem guard_raw_lane_rank_le (raw : GuardRaw) (lane n : Usize) :
    guardRawLaneRank raw lane n ≤ n.val := by
  have bound := Submodule.finrank_le (Submodule.span M31Exact (guardNativeLaneSet raw lane n))
  simpa only [guardRawLaneRank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using bound

/-- Both native rank programs return; the source's lazy cached branch has the
mathematical pass condition and preserves the cache invariant. -/
theorem coverage_lane_rank (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : I1.PlatformWord64)
    (raw : GuardRaw) (lane n full : Usize) (computed : Bool)
    (width : n.val ≤ 112)
    (canonical : ∀ r,r<1024 → ∀ k,k<112 → CanonM31 (raw[r]!)[k]!)
    (cache : computed=true → full.val=guardRawPrivateRank raw n) :
    ∃ full1 computed1 accepted1,
      coverageLane raw n full computed lane=ok (full1,computed1,accepted1) ∧
      (computed1=true → full1.val=guardRawPrivateRank raw n) ∧
      (accepted1=true ↔ guardRawLanePass raw lane n) := by
  obtain ⟨rank,laneSuccess,laneEq⟩ := guard_native_lane_zero_rank hAny hPair platform raw lane n width canonical
  obtain ⟨privateRank,privateSuccess,privateEq⟩ := guard_native_private_rank platform raw n width canonical
  have bound : rank.val ≤ n.val := by rw [laneEq];exact guard_raw_lane_rank_le raw lane n
  obtain ⟨full1,computed1,accepted1,decision,cache1,pass⟩ :=
    guard_cache_decision rank full privateRank n computed bound (by intro h;exact (cache h).trans privateEq.symm)
  refine ⟨full1,computed1,accepted1,?_,?_,?_⟩
  · have regroup : coverageLane raw n full computed lane = (do
        let rank ← (do
          let (count,out) ← prover.guard_lane_matrix raw lane n guardZeroMatrix
          prover.guard_lane_rank out count n)
        if rank<n then
          if computed then ok (full,computed,decide (rank=full))
          else do
            let privateRank ← prover.guard_private_rank raw n
            ok (privateRank,true,decide (rank=privateRank))
        else ok (full,computed,true)) := by
      simp only [coverageLane,guardZeroMatrix,Std.bind_assoc]
      congr 1
    rw [regroup,laneSuccess,bind_ok]
    by_cases deficient : rank<n
    · cases computed <;>
        simpa only [deficient,ite_true,Bool.false_eq_true,Bool.true_eq,ite_false,privateSuccess,bind_ok] using decision
    · simpa only [deficient,ite_false] using decision
  · intro h
    rw [cache1 h,privateEq]
    rfl
  · simpa only [guardRawLanePass,guardRawLaneRank,guardRawPrivateRank,laneEq,privateEq] using pass

#print axioms guard_raw_lane_rank_le
#print axioms coverage_lane_rank
end PTOP.R2L.C
end
