import GuardBridgeTraceCoordinates
import GuardBridgeTraceTranspose
import TraceModelP

/-! Concrete-source observation at an arbitrary specification pivot.
The own/own_lane definitions are a pivot port of TraceOntoCore's specification
calculation; the old TraceOnto module is not imported. Native weights and
physical row order are still to be attached. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardBridgeTraceObservation
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot TypedGuardBridgePivot
open LinkModel LinkModelPivot ConcreteSources2Pivot GuardBridgeTraceCoordinates
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {K E Ch : Type} [Field K] [Field E]

/-- The 94-entry own record before specification balancing. -/
def own (c : SpecAttempt.Public K E Ch 10 64 22) : Column K 10 →ₗ[K] LaneRecord K 22 :=
  (LinearMap.pi fun p => mleL (claimPoints c.shift (List.ofFn c.alpha) p)).prod
    ((extraL (extraCoefficients c.order c.first) (c.alpha 8) (c.alpha 9)).prod
      ((LinearMap.pi fun p => (circleL (c.zx p) (c.zy p)).comp
        (coefficient c.order).toLinearMap).prod
        (LinearMap.pi fun q => (fibreL (c.cx q) (c.cy q)).comp
          (coefficient c.order).toLinearMap)))

/-- Exact source-lane observation, with the pivot still explicit. -/
theorem own_lane (pivot : TraceRows) (c : SpecAttempt.Public K E Ch 10 64 22)
    (C : Columns K 10) (i : Fin 17) :
    laneU (sU pivot c C) i = own c (balancedAt pivot c.inactive (C (uLane i))) := by
  have hb : bColumns (balanceColumnsAt pivot c.inactive C) (uLane i) =
      balancedAt pivot c.inactive (C (uLane i)) := by
    simp only [bColumns,ite_eq_right (uLane_not_a i)]
    unfold balanceColumnsAt
    rfl
  unfold laneU sU fullU columnRecord lateMap
  apply Prod.ext
  · change (fun p => mle (bColumns (balanceColumnsAt pivot c.inactive C) (uLane i))
      (claimPoints c.shift (List.ofFn c.alpha) p)) = _
    rw [hb]
    rfl
  · apply Prod.ext
    · change extraL (extraCoefficients c.order c.first)
        ((List.ofFn c.alpha).getD (10-2) 0) ((List.ofFn c.alpha).getD (10-1) 0)
        (bColumns (balanceColumnsAt pivot c.inactive C) (uLane i)) = _
      rw [hb]
      rfl
    · apply Prod.ext
      · change (fun p => circleL (c.zx p) (c.zy p)
          (coefficient c.order (bColumns (balanceColumnsAt pivot c.inactive C) (uLane i)))) = _
        rw [hb]
        rfl
      · change (fun q s => fibreL (c.cx q) (c.cy q)
          (coefficient c.order (bColumns (balanceColumnsAt pivot c.inactive C) (uLane i))) s) = _
        rw [hb]
        rfl

/-- Linear flat map with exactly the already accepted 94-entry order. -/
def flatLinear : LaneRecord K 22 →ₗ[K] (Fin 94 → K) where
  toFun := flat
  map_add' := flatHom.map_add
  map_smul' a y := by
    funext r
    simp only [Pi.smul_apply,RingHom.id_apply]
    unfold flat
    split_ifs <;> rfl

/-- Linear compression using the base subfield itself as scalar carrier.
This introduces no reverse field-inclusion hypothesis. -/
def encodeLinear (base : Subfield K) (k : K ≃ₗ[base] (Fin 4 → base))
    (baseRead : K →ₗ[base] base) : (Fin 94 → K) →ₗ[base] (Fin 112 → base) where
  toFun := encode k baseRead
  map_add' := (encode k baseRead).map_add
  map_smul' a y := by
    funext r
    change (encode k baseRead (a • y)) r = a • (encode k baseRead y) r
    simp only [encode,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    split_ifs <;> simp only [Pi.smul_apply,map_smul,RingHom.id_apply]

/-- Embed the actual base-valued source column. -/
def embedColumn (base : Subfield K) : Column base 10 →ₗ[base] Column K 10 where
  toFun v r := v r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Common 112-coordinate observation before source balancing. -/
def traceObservation (c : SpecAttempt.Public K E Ch 10 64 22) (base : Subfield K)
    (k : K ≃ₗ[base] (Fin 4 → base)) (baseRead : K →ₗ[base] base) :
    Column base 10 →ₗ[base] (Fin 112 → base) :=
  (encodeLinear base k baseRead).comp (((flatLinear (K:=K)).restrictScalars base).comp
    (((own c).restrictScalars base).comp (embedColumn base)))

/-- A literal independent source with only lane i populated. -/
def traceSource (pivot : TraceRows) (c : SpecAttempt.Public K E Ch 10 64 22)
    (base : Subfield K) (elig : Fin 16 → Finset TraceRows) (i : Fin 16)
    (u : TraceRows → base) : BIndependent pivot c base elig :=
  (fun l r => if l=i then u r else 0, 0)

/-- Exact source entries before observation; no desired image premise. -/
theorem traceSource_entries (pivot : TraceRows) (c : SpecAttempt.Public K E Ch 10 64 22)
    (base : Subfield K) (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)
    (i : Fin 16) (u : TraceRows → base) :
    bSource2 pivot c base elig dep (traceSource pivot c base elig i u) (uLane ⟨i.val,by omega⟩) =
      embedColumn base (balanceAt (allInactive pivot c) (dep i)
        (eligibleColumn (elig i) (fun r => u r))) := by
  rw [trace_eq]
  simp only [traceSource,ite_true]
  rfl

/-- Decoder observation followed by the symbolic transpose. The ONLY added
mathematical input here is AddedPivotExcluded, stated explicitly. Dependency
membership/exclusion are properties of the actual TraceModelP definitions. -/
theorem traceSource_coordinates (pivot : TraceRows) (c : SpecAttempt.Public K E Ch 10 64 22)
    (base : Subfield K) (k : K ≃ₗ[base] (Fin 4 → base)) (baseRead : K →ₗ[base] base)
    (AddedPivotExcluded : pivot ∉ c.inactive) (i : Fin 16) (u : TraceRows → base) :
    traceCoordinates k baseRead
      (laneU (sU pivot c (bSource2 pivot c base (TraceModelP.elig pivot c)
        (TraceModelP.depR pivot c) (traceSource pivot c base (TraceModelP.elig pivot c) i u)))
        ⟨i.val,by omega⟩) =
      ∑ r∈TraceModelP.elig pivot c i, u r • GuardSufficiencyOwn.balancedColumn
        (fun s => traceObservation c base k baseRead (Pi.single s 1))
        (allInactive pivot c : Set TraceRows) (TraceModelP.depR pivot c i) r := by
  let b := traceSource pivot c base (TraceModelP.elig pivot c) i u
  have hm := ConcreteSources2Pivot.maskBalanced pivot c base (TraceModelP.elig pivot c)
    (TraceModelP.depR pivot c) AddedPivotExcluded
    (fun l => ⟨TraceModelP.dep_in_inactive pivot c l,TraceModelP.dep_not_eligible pivot c l⟩)
    b ⟨i.val,by omega⟩
  rw [own_lane,MaskValidity2Pivot.balanced_fixed pivot c.inactive _ hm]
  rw [traceSource_entries]
  change traceObservation c base k baseRead
    (balanceAt (allInactive pivot c) (TraceModelP.depR pivot c i)
      (eligibleColumn (TraceModelP.elig pivot c i) (fun r => u r))) = _
  exact GuardBridgeTraceTranspose.observation_transpose _ _ _
    (TraceModelP.dep_in_inactive pivot c i) _ _

#print axioms own_lane
#print axioms traceSource_entries
#print axioms traceSource_coordinates
end PTOP.GuardBridgeTraceObservation
