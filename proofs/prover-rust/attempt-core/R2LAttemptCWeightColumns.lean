import R2LAttemptCWeightWrite
import R2LAttemptCEntries

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Each native kind computes one weight, then installs its ordered four limbs.
The raw weight computation retains all source arithmetic and decoder failures. -/
def weightKindAction (w : weights.Weights) (j : Usize)
    (column : WeightColumn) (kind : Usize) : Result WeightColumn := do
  let value ← weights.Weights.raw w kind j
  prover.guard_write_limbs column
    (Usize.wrapping_mul 4#usize (Usize.wrapping_sub kind 1#usize)) value

def weightKinds (w : weights.Weights) (last j : Usize) (column : WeightColumn)
    (kind : Usize) : Result WeightColumn :=
  indexedModel last.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (weightKindAction w j) (last.val-kind.val) column kind

theorem guard_weight_kinds_body_spec (w : weights.Weights) (last j : Usize)
    (column : WeightColumn) (kind : Usize) :
    prover.guard_weight_columns_loop0_loop0.body w last j column kind =
      indexedStep last.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (weightKindAction w j) column kind := by
  by_cases entered : kind < last
  · simp only [prover.guard_weight_columns_loop0_loop0.body, indexedStep, weightKindAction,
      entered, show kind.val < last.val from entered, ite_true, lift, bind_ok, Std.bind_assoc]
  · simp only [prover.guard_weight_columns_loop0_loop0.body, indexedStep,
      entered, show ¬kind.val < last.val from entered, ite_false]

theorem guard_weight_kinds_spec (w : weights.Weights) (last j : Usize)
    (column : WeightColumn) (kind : Usize) :
    prover.guard_weight_columns_loop0_loop0 w last j column kind =
      weightKinds w last j column kind := by
  unfold prover.guard_weight_columns_loop0_loop0
  simp only [guard_weight_kinds_body_spec]
  exact indexed_loop_spec last.val (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (weightKindAction w j) (fun i h => usize_successor_below i last h) column kind

/-- Ascending coefficient traversal uses the actual S2 row permutation and
reads the previous raw row before the four-limb kind updates. -/
def weightRowAction (w : weights.Weights) (last : Usize)
    (raw : GuardRaw) (j : Usize) : Result GuardRaw := do
  let row ← transport.Variant.row .S2 j
  let column ← Array.index_usize raw row
  let changed ← weightKinds w last j column 1#usize
  Array.update raw row changed

theorem guard_weight_rows_body_spec (w : weights.Weights) (last : Usize)
    (raw : GuardRaw) (j : Usize) :
    prover.guard_weight_columns_loop0.body w last raw j =
      indexedStep 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (weightRowAction w last) raw j := by
  by_cases entered : j < 1024#usize
  · simp only [prover.guard_weight_columns_loop0.body, indexedStep, weightRowAction,
      guard_weight_kinds_spec, entered, show j.val < 1024 from entered,
      ite_true, lift, bind_ok, Std.bind_assoc]
  · simp only [prover.guard_weight_columns_loop0.body, indexedStep,
      entered, show ¬j.val < 1024 from entered, ite_false]

theorem guard_weight_rows_spec (platform : I1.PlatformWord64) (raw : GuardRaw)
    (w : weights.Weights) (last j : Usize) :
    prover.guard_weight_columns_loop0 raw w last j =
      indexedModel 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (weightRowAction w last) (1024-j.val) raw j := by
  unfold prover.guard_weight_columns_loop0
  simp only [guard_weight_rows_body_spec]
  exact indexed_loop_spec 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
    (weightRowAction w last) (indexed_usize_progress platform 1024 (by decide)) raw j

theorem guard_weight_columns_spec (platform : I1.PlatformWord64) (raw : GuardRaw)
    (w : weights.Weights) (last : Usize) :
    prover.guard_weight_columns raw w last =
      indexedModel 1024 (fun i : Usize => i.val) (fun i => Usize.wrapping_add i 1#usize)
        (weightRowAction w last) 1024 raw 0#usize := by
  exact guard_weight_rows_spec platform raw w last 0#usize

#print axioms guard_weight_kinds_body_spec
#print axioms guard_weight_kinds_spec
#print axioms guard_weight_rows_body_spec
#print axioms guard_weight_rows_spec
#print axioms guard_weight_columns_spec
end PTOP.R2L.C
end
