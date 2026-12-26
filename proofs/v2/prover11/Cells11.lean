import Sim11
namespace V2.Prover11
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine4
open Result ControlFlow alloc.vec aspis_statement.pool_v1 aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_forest_hiding aspis_statement.pool_v1.pair_tree_hiding
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem trace_rows : POOL_V1_PAIR_TRACE_ROWS = ok 1024#usize := by
  unfold POOL_V1_PAIR_TRACE_ROWS
  change UScalar.shiftLeft_IScalar 1#usize 10#i32 = _
  have lt : (10#i32).toNat < UScalarTy.Usize.numBits := by
    change 10 < UScalarTy.Usize.numBits
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  rw [UScalar.shiftLeft_IScalar, ite_eq_left (by decide), UScalar.shiftLeft, ite_eq_left lt]
  apply congrArg Result.ok
  apply UScalar.val_eq_imp
  change ((1#usize).bv <<< (10 : ℕ)).toNat = 1024
  rw [BitVec.toNat_shiftLeft]
  exact Nat.mod_eq_of_lt (usize_lt_pow_w 1024 (by decide))

private theorem add (x y z : Usize) (h : x.val + y.val = z.val) :
    (x + y : Result Usize) = ok z := by
  change UScalar.add x y = _
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
  rw [h]
  have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
  simp [hz, Result.ofOption]
  congr 1

private theorem mul (x y z : Usize) (h : x.val * y.val = z.val) :
    (x * y : Result Usize) = ok z := by
  change UScalar.mul x y = _
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
  rw [h]
  have hz : z.val < 2 ^ System.Platform.numBits := UScalar.hBounds z
  simp [hz, Result.ofOption]
  congr 1

theorem pose_end : POOL_V1_PAIR_POSEIDON_ROW_END = ok 864#usize := by
  unfold POOL_V1_PAIR_POSEIDON_ROW_END POOL_V1_PAIR_POSEIDON_BLOCKS
    POOL_V1_PAIR_STABLE_POSEIDON_BLOCKS POOL_V1_PAIR_LATE_APPEND_POSEIDON_BLOCKS POOL_V1_PAIR_TRACE_BLOCK_ROWS
  rw [add _ _ 54#usize rfl,bind_ok]
  exact mul _ _ _ rfl

theorem value_start : POOL_V1_PAIR_VALUE_AUX_ROW_START = ok 960#usize := by
  unfold POOL_V1_PAIR_VALUE_AUX_ROW_START POOL_V1_PAIR_PATH_AUX_ROW_END
    POOL_V1_PAIR_PATH_AUX_ROW_START POOL_V1_PAIR_PATH_AUX_BLOCKS POOL_V1_PAIR_TRACE_BLOCK_ROWS
  rw [mul _ _ 96#usize rfl,bind_ok,pose_end,bind_ok]
  exact add _ _ _ rfl

theorem occ_i : POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW = ok 969#usize := by
  rw [POOL_V1_PAIR_INPUT_OCCUPANCY_AUX_ROW,value_start,bind_ok]; exact add _ _ _ rfl
theorem occ_o : POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW = ok 970#usize := by
  rw [POOL_V1_PAIR_OUTPUT_OCCUPANCY_AUX_ROW,value_start,bind_ok]; exact add _ _ _ rfl
theorem occ_col : POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END = ok 10#usize := by
  unfold POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_END POOL_V1_PAIR_OCCUPANCY_COMMITMENT_COLUMN_START
  exact add _ _ _ rfl
theorem path_start : POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1 = ok 912#usize := by
  unfold POOL_V1_PAIR_FOREST_PATH_AUX_ROW_START_V1
  exact mul _ _ _ rfl
theorem value_forest : POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1 = ok 1008#usize := by
  unfold POOL_V1_PAIR_FOREST_VALUE_AUX_ROW_START_V1
  exact mul _ _ _ rfl

def successor (r : core.ops.range.Range Usize) :=
  if r.start.val < r.end.val then some (some r.start, {r with start := plus r.start 1#usize})
  else some (none,r)
theorem successor_ok (r : core.ops.range.Range Usize) :
    Sim (core.iter.range.IteratorRange.next core.iter.range.StepUsize r) (successor r) :=
  range_ok r

def readArray {α : Type} {n} (v : Array α n) (i : Usize) := v.val[i.val]?
theorem readArray_ok {α : Type} {n} (v : Array α n) (i : Usize) :
    Sim (Array.index_usize v i) (readArray v i) := arr v i

theorem quotient (i : Usize) :
    Sim (i / POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK : Result Usize)
      (some (UScalar.ofNatCore (i.val / 4) (lt_of_le_of_lt (Nat.div_le_self _ _) i.hBounds))) := by
  unfold POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK
  exact ret _

theorem remainder (i : Usize) :
    Sim (i % POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK : Result Usize)
      (some (UScalar.ofNatCore (i.val % 4) (lt_of_le_of_lt (Nat.mod_le _ _) i.hBounds))) := by
  unfold POOL_V1_PAIR_DIRECTIONS_PER_AUX_BLOCK
  exact ret _

#print axioms trace_rows
#print axioms value_start
end
end V2.Prover11
