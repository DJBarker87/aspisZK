import GuardBridgeTraceObservation
import GuardBridgeTracePadding

/-! Selected padding directions on the actual BIndependent source. The native
balancing row and specification pivot are independent parameters; sum-zero
transport, rather than their equality, connects them. Native column entries
and the selected-row/inactive binding remain separate obligations. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardBridgeTracePaddingSource
open ProtocolRecords EarlyRows LateRowsPivot SpecAttemptPivot TypedSpecPivot TypedGuardBridgePivot
open LinkModel LinkModelPivot ConcreteSources2Pivot GuardBridgeTraceObservation GuardBridgeTraceCoordinates
attribute [local instance] Classical.propDecidable Classical.decEq
set_option maxHeartbeats 800000
variable {K E Ch : Type} [Field K] [Field E]

/-- Pure selected-column map: duplicates or the anchor itself are allowed.
Their effect on rank is left to the mathematical guard, not assumed here. -/
def selectedColumn (d : TraceRows) (rows : Fin 94 → TraceRows) :
    (Fin 94 → K) →ₗ[K] Column K 10 where
  toFun x := ∑ j, x j • (Pi.single (rows j) 1 - Pi.single d 1)
  map_add' x y := by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

/-- Pure unit difference has zero sum on any set containing both rows. -/
theorem unit_difference_sum (I : Finset TraceRows) (d r : TraceRows)
    (hd : d∈I) (hr : r∈I) :
    ∑ s∈I, ((Pi.single r (1:K) : TraceRows → K) s -
      (Pi.single d (1:K) : TraceRows → K) s) = 0 := by
  simp [Pi.sub_apply,Finset.sum_sub_distrib,Pi.single_apply,hr,hd]

/-- The chosen padding directions have zero total inactive mass. -/
theorem selectedColumn_sum (I : Finset TraceRows) (d : TraceRows)
    (rows : Fin 94 → TraceRows) (hd : d∈I) (hr : ∀ j, rows j∈I) (x : Fin 94 → K) :
    ∑ s∈I, selectedColumn d rows x s = 0 := by
  simp only [selectedColumn,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.smul_sum]
  simp only [Pi.sub_apply]
  rw [unit_difference_sum I d (rows j) hd (hr j),smul_zero]

/-- Every selected direction is supported on the inactive set. -/
theorem selectedColumn_support (I : Finset TraceRows) (d : TraceRows)
    (rows : Fin 94 → TraceRows) (hd : d∈I) (hr : ∀ j, rows j∈I)
    (x : Fin 94 → K) (s : TraceRows) (hs : s∉I) : selectedColumn d rows x s = 0 := by
  have hsd : s≠d := by intro h; exact hs (h ▸ hd)
  have hsr (j : Fin 94) : s≠rows j := by intro h; exact hs (h ▸ hr j)
  simp [selectedColumn,Finset.sum_apply,Pi.single_apply,hsd,hsr,Ne.symm hsd,
    fun j => Ne.symm (hsr j)]

/-- A concrete padding source restricts the already balanced column to the
actual independent padding cells; all trace inputs are zero. -/
def paddingSourceOfColumn (pivot : TraceRows) (c : SpecAttempt.Public K E Ch 10 64 22)
    (base : Subfield K) (elig : Fin 16 → Finset TraceRows) (w : Column K 10) :
    BIndependent pivot c base elig := (0,fun r => w r)

/-- Pure decode transport. The specification overwrite recovers any supported
sum-zero column, even when its original balancing anchor differs from pivot. -/
theorem padding_decode_fixed (pivot : TraceRows) (c : SpecAttempt.Public K E Ch 10 64 22)
    (base : Subfield K) (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)
    (w : Column K 10) (hs : ∀ r, r∉allInactive pivot c → w r=0)
    (hw : ∑ r∈allInactive pivot c, w r=0) :
    bSource2 pivot c base elig dep (paddingSourceOfColumn pivot c base elig w) 26 = w := by
  rw [padding_eq]
  have he (r : TraceRows) (hr : r≠pivot) :
      eligibleColumn ((allInactive pivot c).erase pivot)
        (paddingSourceOfColumn pivot c base elig w).2 r = w r := by
    by_cases hi : r∈allInactive pivot c
    · simp [eligibleColumn,paddingSourceOfColumn,Finset.mem_erase,hr,hi]
    · simp [eligibleColumn,Finset.mem_erase,hi,hs r hi]
  have hb : balanceAt (allInactive pivot c) pivot
      (eligibleColumn ((allInactive pivot c).erase pivot)
        (paddingSourceOfColumn pivot c base elig w).2) = balanceAt (allInactive pivot c) pivot w := by
    funext r
    change (if r=pivot then _ else _) = (if r=pivot then _ else _)
    split_ifs with h
    · congr 1
      exact Finset.sum_congr rfl (fun s hs => he s (Finset.ne_of_mem_erase hs))
    · exact he r h
  rw [hb]
  exact TraceLinkP.balanceAt_fixed (allInactive pivot c) pivot (Finset.mem_insert_self _ _) w hw

/-- Selected source at an arbitrary native anchor d. -/
def paddingSource (pivot : TraceRows) (c : SpecAttempt.Public K E Ch 10 64 22)
    (base : Subfield K) (elig : Fin 16 → Finset TraceRows)
    (d : TraceRows) (rows : Fin 94 → TraceRows) (x : Fin 94 → K) :
    BIndependent pivot c base elig :=
  paddingSourceOfColumn pivot c base elig (selectedColumn d rows x)

/-- The corresponding evaluation, with all 94 own-record entries retained. -/
def paddingEvaluation (c : SpecAttempt.Public K E Ch 10 64 22)
    (d : TraceRows) (rows : Fin 94 → TraceRows) : (Fin 94 → K) →ₗ[K] (Fin 94 → K) :=
  flatLinear.comp ((own c).comp (selectedColumn d rows))

/-- The exact AddedPaddingCoordinates shape for the constructed source and
map. ADDED membership equations are displayed, not declared true natively. -/
theorem padding_coordinates (pivot : TraceRows) (c : SpecAttempt.Public K E Ch 10 64 22)
    (base : Subfield K) (elig : Fin 16 → Finset TraceRows) (dep : Fin 16 → TraceRows)
    (d : TraceRows) (rows : Fin 94 → TraceRows)
    (AddedPivotExcluded : pivot∉c.inactive)
    (AddedPaddingAnchorInactive : d∈allInactive pivot c)
    (AddedPaddingRowsInactive : ∀ j, rows j∈allInactive pivot c) (x : Fin 94 → K) :
    GuardBridgeTracePadding.paddingCoordinates
      (laneU (sU pivot c (bSource2 pivot c base elig dep
        (paddingSource pivot c base elig d rows x))) 16) = paddingEvaluation c d rows x := by
  rw [GuardBridgeTracePadding.padding_coordinates_apply,own_lane]
  change flat (own c (balancedAt pivot c.inactive
    (bSource2 pivot c base elig dep (paddingSource pivot c base elig d rows x) 26))) = _
  have hw := selectedColumn_sum (allInactive pivot c) d rows AddedPaddingAnchorInactive
    AddedPaddingRowsInactive x
  have hs := selectedColumn_support (allInactive pivot c) d rows AddedPaddingAnchorInactive
    AddedPaddingRowsInactive x
  rw [paddingSource,padding_decode_fixed pivot c base elig dep _ hs hw]
  have hz : inactiveLAt pivot c.inactive (selectedColumn d rows x) = 0 := by
    rw [ConcreteSources2Pivot.inactive_sum pivot c AddedPivotExcluded]
    exact hw
  rw [MaskValidity2Pivot.balanced_fixed pivot c.inactive _ hz]
  rfl

/-- Pure unit-column core, isolated before the evaluation consumer. -/
theorem selectedColumn_unit (d : TraceRows) (rows : Fin 94 → TraceRows) (j : Fin 94) :
    selectedColumn (K:=K) d rows (Pi.single j 1) = Pi.single (rows j) 1-Pi.single d 1 := by
  simp [selectedColumn,Pi.single_apply]

/-- Unit evaluation columns are explicit model own-weight differences. This
is a computation, not an identification with the native guard4 array. -/
theorem padding_evaluation_unit (c : SpecAttempt.Public K E Ch 10 64 22)
    (d : TraceRows) (rows : Fin 94 → TraceRows) (j : Fin 94) :
    paddingEvaluation c d rows (Pi.single j 1) =
      flat (own c (Pi.single (rows j) 1-Pi.single d 1)) := by
  change flatLinear (own c (selectedColumn d rows (Pi.single j 1))) =
    flatLinear (own c (Pi.single (rows j) 1-Pi.single d 1))
  rw [selectedColumn_unit]

#print axioms unit_difference_sum
#print axioms selectedColumn_sum
#print axioms selectedColumn_support
#print axioms padding_decode_fixed
#print axioms padding_coordinates
#print axioms selectedColumn_unit
#print axioms padding_evaluation_unit
end PTOP.GuardBridgeTracePaddingSource
