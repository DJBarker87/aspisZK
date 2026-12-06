import ConcreteSources2Pivot
import GuardBridgeTraceRaw

/-! Symbolic source-to-observation transpose. This file uses the actual
LinkModel source operations, without reducing a finite table or a recurrence.
No native raw-weight identification is claimed. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardBridgeTraceTranspose
open ProtocolRecords EarlyRows LinkModel GuardSufficiencyOwn
attribute [local instance] Classical.propDecidable Classical.decEq
variable {f V X : Type*} [Field f] [AddCommGroup V] [Module f V]

/-- Pure observation core, independent of any source or pivot. -/
theorem linear_columns [Fintype X] [DecidableEq X]
    (T : (X → f) →ₗ[f] V) (v : X → f) :
    T v = ∑ r, v r • T (Pi.single r 1) := by
  have hv : v = ∑ r, v r • Pi.single r 1 := by
    funext s
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul]

/-- Linear version of the exact LinkModel.balanceAt decoder. -/
def balanceLinear (I : Finset TraceRows) (d : TraceRows) :
    Column f 10 →ₗ[f] Column f 10 where
  toFun := balanceAt I d
  map_add' := (balanceAt I d).map_add
  map_smul' a v := by
    funext r
    change (if r=d then -(∑ j∈I.erase d, a*v j) else a*v r) =
      a*(if r=d then -(∑ j∈I.erase d, v j) else v r)
    split_ifs <;> simp only [Finset.mul_sum,mul_neg]

/-- Unit-column core. Membership of the overwritten row is an explicit
mathematical input, not a field/source attachment. -/
theorem balance_unit (I : Finset TraceRows) (d : TraceRows) (hd : d∈I)
    (r : TraceRows) :
    balanceAt (K:=f) I d (Pi.single r 1) =
      if r∈I then Pi.single r 1 - Pi.single d 1 else Pi.single r 1 := by
  funext s
  by_cases hs : s=d
  · subst s
    by_cases hr : r=d
    · subst r
      simp [balanceAt,hd,Pi.single_apply]
    · by_cases hi : r∈I
      · simp [balanceAt,hi,hr,Pi.single_apply,eq_comm]
      · simp [balanceAt,hi,hr,Pi.single_apply,eq_comm]
  · by_cases hi : r∈I <;>
      simp [balanceAt,hs,Ne.symm hs,hi,Pi.single_apply,eq_comm]

/-- A source on eligible cells is a sum of its exact unit columns. -/
theorem eligible_expansion (rows : Finset TraceRows) (u : TraceRows → f) :
    eligibleColumn rows (fun r => u r) = ∑ r∈rows, u r • Pi.single r 1 := by
  funext s
  simp [eligibleColumn,Finset.sum_apply,Pi.single_apply]

/-- Exact balancing transpose, including active eligible rows. Only the
pivot must be inactive; no full-width or rank assumption occurs. -/
theorem observation_transpose (T : Column f 10 →ₗ[f] V)
    (I : Finset TraceRows) (d : TraceRows) (hd : d∈I)
    (rows : Finset TraceRows) (u : TraceRows → f) :
    T (balanceAt I d (eligibleColumn rows (fun r => u r))) =
      ∑ r∈rows, u r • balancedColumn (fun s => T (Pi.single s 1)) (I : Set TraceRows) d r := by
  change (T.comp (balanceLinear I d)) (eligibleColumn rows (fun r => u r)) = _
  rw [eligible_expansion]
  simp only [map_sum,map_smul,LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro r _
  change u r • T (balanceAt I d (Pi.single r 1)) = _
  rw [balance_unit I d hd r]
  by_cases hr : r∈I <;> simp [balancedColumn,hr]

#print axioms linear_columns
#print axioms balance_unit
#print axioms eligible_expansion
#print axioms observation_transpose
end PTOP.GuardBridgeTraceTranspose
