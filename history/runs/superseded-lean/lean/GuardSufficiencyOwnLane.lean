import GuardSufficiencyCompensatedUnit
import GuardSufficiencyCompensationLinear

/-! The common M-own observation on the actual source. No native raw112
entry identification or chart rank is assumed by the projection equation. -/
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
namespace PTOP.GuardSufficiencyOwnLane
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.TypedSpecPivot PTOP.SpecAttemptPivot
open PTOP.GuardSufficiencyPhysicalDetection PTOP.GuardSufficiencySectionDecoder
open PTOP.GuardSufficiencyColumnProjection PTOP.GuardSufficiencySourceSlots
open PTOP.GuardSufficiencyCompensatedUnit
variable {f K E Ch : Type} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E] [Algebra K E] [IsScalarTower f K E]

abbrev LaneOwn (f K : Type) := (Fin 6 → K) × (Fin 22 → Fin 4 → f)

def laneOwn (j : Fin 10) : MOwn f K →ₗ[f] LaneOwn f K where
  toFun x := ((fun p => x.1 p j),fun q s => x.2 q s j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def observation (baseRead : K →ₗ[f] f)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (C : Column K 10) : LaneOwn f K :=
  (![mle C (claimPoints c.shift (List.ofFn c.alpha) 0),
     mle C (claimPoints c.shift (List.ofFn c.alpha) 1),
     mle C (claimPoints c.shift (List.ofFn c.alpha) 2),
     extraL (extraCoefficients c.order c.first)
       ((List.ofFn c.alpha).getD 8 0) ((List.ofFn c.alpha).getD 9 0) C,
     circleL (c.zx 0) (c.zy 0) (coefficient c.order C),
     circleL (c.zx 1) (c.zy 1) (coefficient c.order C)],
   fun q s => baseRead (fibreL (c.cx q) (c.cy q) (coefficient c.order C) s))

/-- Each lane uses exactly the same observation; lane choice enters ONLY
through C(mLane j), with no per-lane own-rank assumption. -/
theorem column_lane_own (baseRead : K →ₗ[f] f) (pivot : Fin 10 → Bool)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (C : Columns K 10) (j : Fin 10) :
    laneOwn j (mOwn (decodeOwn baseRead
      (columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy
        c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w C))) =
      observation baseRead c (C (mLane j)) := by
  apply Prod.ext
  · funext p
    fin_cases p
    · change (columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w C).1.2.2.1 0 (mLane j)=_
      rw [column_claims pivot c C]
      rfl
    · change (columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w C).1.2.2.1 1 (mLane j)=_
      rw [column_claims pivot c C]
      rfl
    · change (columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w C).1.2.2.1 2 (mLane j)=_
      rw [column_claims pivot c C]
      rfl
    · change (columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w C).1.2.2.2 (mLane j)=_
      rw [column_claims pivot c C]
      rfl
    · change (columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w C).2.1 0 (mLane j)=_
      rw [column_late pivot c C]
      unfold lateMap
      rfl
    · change (columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w C).2.1 1 (mLane j)=_
      rw [column_late pivot c C]
      unfold lateMap
      rfl
  · funext q s
    change baseRead ((columnRecord c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w C).2.2.2.1 q s (mLane j))=_
    rw [column_late pivot c C]
    unfold lateMap
    rfl

/-- Literal source version, without expanding the early recurrence. -/
theorem source_lane_own {A : Type} [AddCommGroup A]
    (baseRead : K →ₗ[f] f) (pivot : Fin 10 → Bool) (aSource : A →+ Columns K 10)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) (a : A) (j : Fin 10) :
    laneOwn j (mOwn (decodeOwn baseRead (sL pivot aSource c a))) =
      observation baseRead c (sourceC pivot aSource c a (mLane j)) := by
  unfold sL fullL
  exact column_lane_own baseRead pivot c _ j

theorem sourceC_unit (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (lane : Fin 10) (row : Fin 10 → Bool) (z : base) :
    sourceC pivot (PTOP.ConcreteSources.aSource base 10) c (unitA base lane row z) =
      Pi.single (mLane lane) (balancedAt pivot c.inactive (Pi.single row (z:K))) := by
  unfold sourceC
  rw [← balance_a,unit_projected]
  funext l r
  by_cases hl : l=mLane lane
  · subst l
    simp [balanceColumnsAt]
  · simp [balanceColumnsAt,Pi.single_apply,hl,Ne.symm hl,map_zero]

/-- The model common-own equation needed before using one visited chart to
supply sections for every M lane. Native raw112 equality remains separate. -/
theorem own_unit_common (baseRead : K →ₗ[f] f) (pivot : Fin 10 → Bool)
    (base : Subfield K) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (lane : Fin 10) (row : Fin 10 → Bool) (z : base) :
    laneOwn lane (mOwn (decodeOwn baseRead
      (sL pivot (PTOP.ConcreteSources.aSource base 10) c (unitA base lane row z)))) =
      observation baseRead c (balancedAt pivot c.inactive (Pi.single row (z:K))) := by
  rw [source_lane_own,sourceC_unit]
  simp

#print axioms column_lane_own
#print axioms source_lane_own
#print axioms sourceC_unit
#print axioms own_unit_common
end PTOP.GuardSufficiencyOwnLane
