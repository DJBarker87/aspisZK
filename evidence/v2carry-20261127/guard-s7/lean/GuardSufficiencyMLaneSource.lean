import GuardSufficiencyOwnCoordinates

/-! Independent M-lane source product at the actual canonical aSource.
Every lane has the SAME balanced common-own observation. -/
noncomputable section
namespace PTOP.GuardSufficiencyMLaneSource
open PTOP.TypedSpecPivot
open PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.GuardSufficiencyOwnLane PTOP.GuardSufficiencySourceSlots
variable {f K E Ch : Type} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]

theorem sourceC_m_lanes (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (C : Fin 10 → Column base 10) (j : Fin 10) :
    sourceC pivot (PTOP.ConcreteSources.aSource base 10) c (C,0,0) (mLane j)=
      balancedAt pivot c.inactive (fun r => (C j r : K)) := by
  unfold sourceC
  rw [← balance_a]
  have hm : 16≤(mLane j).val ∧ (mLane j).val<26 := by dsimp [mLane]; omega
  have ha : aLane (mLane j) := Or.inl hm
  have hj : (⟨(mLane j).val-16,by omega⟩ : Fin 10)=j := by
    apply Fin.ext
    simp [mLane]
  simp [balanceColumnsAt,aColumns,ha,PTOP.ConcreteSources.aSource,hm,hj]

/-- Actual source product, with no common-observation or lane-separation
premise. This extends g182's unit statement to arbitrary typed M columns. -/
theorem own_m_lanes (baseRead : K →ₗ[f] f) (pivot : Fin 10 → Bool)
    (base : Subfield K) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (C : Fin 10 → Column base 10) (j : Fin 10) :
    laneOwn j (PTOP.GuardSufficiencyPhysicalDetection.mOwn
      (PTOP.GuardSufficiencySectionDecoder.decodeOwn baseRead
        (sL pivot (PTOP.ConcreteSources.aSource base 10) c (C,0,0)))) =
      observation baseRead c (balancedAt pivot c.inactive (fun r => (C j r : K))) := by
  rw [source_lane_own,sourceC_m_lanes]

#print axioms sourceC_m_lanes
#print axioms own_m_lanes
end PTOP.GuardSufficiencyMLaneSource
