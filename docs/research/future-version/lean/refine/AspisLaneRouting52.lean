import AspisPoolHashDepositLane2
import AspisWithdrawLoad19

/-! Round 52, part 2a. Lane routing in a deposit-then-withdrawal history.

The withdrawal witness of rounds 19 to 25 (and `relative_whole_and_consistent52`) reads the lane account of
`pool_v1_pair_forest_output_lane_v1 ZeroDigest11` (the result nullifier of the witness is the zero digest). The deposit witness of
rounds 13 to 23 appends its note commitment to the lane `pool_v1_pair_forest_deposit_lane_v1 commitment`. Both lane functions are
the same emitted computation, `(first canonical byte of the digest) &&& 7`. `output_lane_zero52` evaluates the first without any
hash: the withdrawal witness uses lane 0. `deposit_lane_cases52` is the exact dichotomy for the deposit: its lane is 0 (the
withdrawal then reads the lane the deposit wrote, which has `next_leaf_index = 2`, the case of `relative_whole_and_consistent52`),
or it is a different lane (the deposit and the withdrawal then touch different lane accounts, and the withdrawal's lane is the
unchanged first-append lane of index 1, the case of the round 25 witness). Which case holds depends on the first byte of the
deposit's note commitment, a Poseidon2 output; this module does not evaluate it, and `lane_match_iff52` states the exact condition. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix52
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.Pool
open aspis_statement.pool_v1.pair_forest_accounts
attribute [local instance] Classical.propDecidable

theorem lane_first_byte52 (d : Digest12) (hc : CanonicalWords11 d) (byte : U8)
    (first : first_canonical_byte d = .ok byte) :
    pool_v1_pair_forest_output_lane_v1 d = .ok (.Ok (byte &&& 7#u8)) ∧
    pool_v1_pair_forest_deposit_lane_v1 d = .ok (.Ok (byte &&& 7#u8)) := by
  constructor
  · unfold pool_v1_pair_forest_output_lane_v1
    simp only [canonical_check d hc,bind_ok,ite_true,first,lift]
  · unfold pool_v1_pair_forest_deposit_lane_v1
    simp only [canonical_check d hc,bind_ok,ite_true,first,lift]

/-- The first canonical byte of the zero digest is 0 (the 32 bytes of its encoding are all 0), so the withdrawal witness's
output lane is lane 0. No hash is evaluated. -/
theorem first_byte_zero52 : first_canonical_byte ZeroDigest11 = .ok (0#u8) := by
  unfold first_canonical_byte
  rw [AspisRefine.Pool.digest_encoder_returns]
  simp only [bind_ok]
  obtain ⟨byte,hbyte,hp⟩ := spec_result (Array.index_usize_spec
    (AspisRefine.Pool.digestEncoderBytes ZeroDigest11) 0#usize (by scalar_tac))
  have zero : byte = 0#u8 := by
    rw [hp]
    decide +kernel
  rw [hbyte,zero]

theorem output_lane_zero52 : pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok (0#u8)) := by
  have h := (lane_first_byte52 ZeroDigest11 zero_canonical11 0#u8 first_byte_zero52).1
  simpa using h

/-- The dichotomy for the deposit's lane. `first` is the deposit's commitment's first canonical byte. -/
theorem deposit_lane_cases52 (commitment : Digest12) (hc : CanonicalWords11 commitment) :
    pool_v1_pair_forest_deposit_lane_v1 commitment = .ok (.Ok (0#u8)) ∨
    ∃ lane : U8, pool_v1_pair_forest_deposit_lane_v1 commitment = .ok (.Ok lane) ∧ lane ≠ 0#u8 ∧ lane.val < 8 := by
  obtain ⟨lane,ok,small⟩ := deposit_lane_success commitment hc
  by_cases z : lane = 0#u8
  · left; rw [ok,z]
  · right; exact ⟨lane,ok,z,small⟩

#print axioms lane_first_byte52
#print axioms first_byte_zero52
#print axioms output_lane_zero52
#print axioms deposit_lane_cases52
end AspisRefine.BorrowFix52
end
