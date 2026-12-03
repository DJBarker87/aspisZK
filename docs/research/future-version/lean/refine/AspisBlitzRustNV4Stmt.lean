import AspisBlitzRustNV4Defs
import AspisBlitzRustNV3Codec6Late

/-! Part 1 (JOB nv4a): `validate_pool_v1_pair_forest_terminal_statement_v1` on abstract
`d : HonestSpend.Data`, discharging all three byte-codec calls via `NV3Codec1Lane`,
`NV3Codec3Withdraw`, and `NV3Codec6Late`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisBlitzRustNV
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Join AspisRefine.Semantic
open aspis_statement.pool_v1.pair_forest_semantic_terminal
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.pair_tree_profile
open aspis_statement.pool_v1.pair_terminal
open aspis_statement.pool_v1.payment_relation
open aspis_statement.pool_v1.format
attribute [local instance] Classical.propDecidable

private theorem byte_array_ne_self_stmt {n : Usize} (a : Array U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a a = .ok false := by
  simp [core.array.equality.PartialEqArray.ne, byte_array_eq_nv, bind_tc_eq]

private theorem nvCheckpointAcct_nonzero : nvCheckpointAcct.val ≠ List.replicate 32 0#u8 := by
  intro h
  have h0 := congrArg (fun l => l[0]?) h
  simp [nvCheckpointAcct, bytes32Of, u8Of] at h0

private theorem nvLaneAcct_nonzero : nvLaneAcct.val ≠ List.replicate 32 0#u8 := by
  intro h
  have h0 := congrArg (fun l => l[0]?) h
  simp [nvLaneAcct, bytes32Of, u8Of] at h0

theorem nv_validate_statement (d : HonestSpend.Data)
    (ckpt lane : Array U8 32#usize)
    (hpool : (bytes32Of d.pool).val ≠ List.replicate 32 0#u8)
    (hdom : (bytes32Of d.domain).val ≠ List.replicate 32 0#u8)
    (hdest : (bytes32Of d.destination).val ≠ List.replicate 32 0#u8)
    (hckpt : ckpt.val ≠ List.replicate 32 0#u8)
    (hlane : lane.val ≠ List.replicate 32 0#u8)
    (hOptEq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64
      (some 1#u64) (some 1#u64) = .ok true) :
    validate_pool_v1_pair_forest_terminal_statement_v1 (nvStatementWith d ckpt lane) = .ok (.Ok ()) := by
  have hLane := nv_output_lane_ok d
  obtain ⟨wOut, hwOut⟩ := nv_encode_withdrawal_ok d hpool hdom hdest
  obtain ⟨lateOut, hlateOut⟩ := nv_encode_late_statement_zero d hpool hdom hOptEq
  have hlt8 : ¬ ((⟨BitVec.setWidth UScalarTy.Usize.numBits (nvOutputLane d).bv⟩ : Usize) ≥ 8#usize) := by
    change ¬ (UScalar.cast UScalarTy.Usize (nvOutputLane d) ≥ 8#usize)
    have h1 := nv_output_lane_lt d
    have h2 : (UScalar.cast UScalarTy.Usize (nvOutputLane d)).val = (nvOutputLane d).val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      change (nvOutputLane d).val < 2 ^ System.Platform.numBits
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
    scalar_tac
  have h1 := byte_array_eq_zero_false_nv (bytes32Of d.pool) hpool
  have h2 := byte_array_eq_zero_false_nv ckpt hckpt
  have h3 := byte_array_eq_zero_false_nv lane hlane
  unfold validate_pool_v1_pair_forest_terminal_statement_v1
  simp only [nvStatementWith, nvCommonRustWith,
    PoolV1PairForestTerminalStatementV1.common, statement_public_common,
    POOL_V1_PAIR_FOREST_LANE_COUNT,
    h1, h2, h3, hlt8, hwOut, hlateOut,
    Array.to_slice_mut,
    core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut,
    core.convert.num.FromUsizeU8.from,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.uncurry, lift,
    Bool.false_eq_true, ↓reduceIte]
  simp only [nvWithdrawalPub, nvLaneTransition, nvLiveSnapshot,
    hLane, byte_array_ne_self_stmt, m31_inst_array_ne_self_nv,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_eq, Aeneas.Std.bind_assoc, bind_ok, Aeneas.Std.uncurry, lift,
    bne_self_eq_false, Bool.false_eq_true, Bool.not_true, Bool.not_false,
    Bool.false_or, Bool.or_false, ite_false, ↓reduceIte]

#check @nv_validate_statement
#print axioms nv_validate_statement
end AspisBlitzRustNV
end
