import AspisLaneRouting52

/-! Round 53, part 1b. Lane routing without a hash value.

`LaneDigest53 k` is the digest whose first word is `k` and whose other seven words are 0. For `k < 8` it is canonical and its first
canonical byte is `k`, so the emitted `pool_v1_pair_forest_output_lane_v1` returns lane `k`: `lane_digest53` gives, for every lane
index `L < 8`, a canonical digest `z` with output lane `L`. `lane_routing53` applies this to the lane the deposit actually lands in:
for any canonical commitment, the deposit lane `L = pool_v1_pair_forest_deposit_lane_v1 commitment` (success and `L < 8` from
`deposit_lane_success`) is also the output lane of a canonical digest. No Poseidon2 output is evaluated or chosen; the only kernel
evaluation is the 32-byte encoding of the eight concrete digests `LaneDigest53 0 .. 7` (as `first_byte_zero52` for the zero digest). -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix53
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix52 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.pair_forest_accounts
attribute [local instance] Classical.propDecidable

def LaneDigest53 (k : U32) : Digest12 :=
  Array.make 8#usize (k :: List.replicate 7 (0#u32)) (by simp)

theorem lane_digest_canonical53 (k : U32) (hk : k.val < 8) : CanonicalWords11 (LaneDigest53 k) := by
  intro x hx
  simp only [LaneDigest53,Array.make_val,List.mem_cons,List.mem_replicate] at hx
  rcases hx with rfl | ⟨_,rfl⟩
  · omega
  · decide

theorem lane_digest_byte0_53 : first_canonical_byte (LaneDigest53 0#u32) = .ok (0#u8) := by
  unfold first_canonical_byte
  rw [digest_encoder_returns]
  simp only [bind_ok]
  obtain ⟨byte,hbyte,hp⟩ := spec_result (Array.index_usize_spec (digestEncoderBytes (LaneDigest53 0#u32)) 0#usize (by scalar_tac))
  have value : byte = 0#u8 := by
    rw [hp]
    decide +kernel
  rw [hbyte,value]

theorem lane_digest_byte1_53 : first_canonical_byte (LaneDigest53 1#u32) = .ok (1#u8) := by
  unfold first_canonical_byte
  rw [digest_encoder_returns]
  simp only [bind_ok]
  obtain ⟨byte,hbyte,hp⟩ := spec_result (Array.index_usize_spec (digestEncoderBytes (LaneDigest53 1#u32)) 0#usize (by scalar_tac))
  have value : byte = 1#u8 := by
    rw [hp]
    decide +kernel
  rw [hbyte,value]

theorem lane_digest_byte2_53 : first_canonical_byte (LaneDigest53 2#u32) = .ok (2#u8) := by
  unfold first_canonical_byte
  rw [digest_encoder_returns]
  simp only [bind_ok]
  obtain ⟨byte,hbyte,hp⟩ := spec_result (Array.index_usize_spec (digestEncoderBytes (LaneDigest53 2#u32)) 0#usize (by scalar_tac))
  have value : byte = 2#u8 := by
    rw [hp]
    decide +kernel
  rw [hbyte,value]

theorem lane_digest_byte3_53 : first_canonical_byte (LaneDigest53 3#u32) = .ok (3#u8) := by
  unfold first_canonical_byte
  rw [digest_encoder_returns]
  simp only [bind_ok]
  obtain ⟨byte,hbyte,hp⟩ := spec_result (Array.index_usize_spec (digestEncoderBytes (LaneDigest53 3#u32)) 0#usize (by scalar_tac))
  have value : byte = 3#u8 := by
    rw [hp]
    decide +kernel
  rw [hbyte,value]

theorem lane_digest_byte4_53 : first_canonical_byte (LaneDigest53 4#u32) = .ok (4#u8) := by
  unfold first_canonical_byte
  rw [digest_encoder_returns]
  simp only [bind_ok]
  obtain ⟨byte,hbyte,hp⟩ := spec_result (Array.index_usize_spec (digestEncoderBytes (LaneDigest53 4#u32)) 0#usize (by scalar_tac))
  have value : byte = 4#u8 := by
    rw [hp]
    decide +kernel
  rw [hbyte,value]

theorem lane_digest_byte5_53 : first_canonical_byte (LaneDigest53 5#u32) = .ok (5#u8) := by
  unfold first_canonical_byte
  rw [digest_encoder_returns]
  simp only [bind_ok]
  obtain ⟨byte,hbyte,hp⟩ := spec_result (Array.index_usize_spec (digestEncoderBytes (LaneDigest53 5#u32)) 0#usize (by scalar_tac))
  have value : byte = 5#u8 := by
    rw [hp]
    decide +kernel
  rw [hbyte,value]

theorem lane_digest_byte6_53 : first_canonical_byte (LaneDigest53 6#u32) = .ok (6#u8) := by
  unfold first_canonical_byte
  rw [digest_encoder_returns]
  simp only [bind_ok]
  obtain ⟨byte,hbyte,hp⟩ := spec_result (Array.index_usize_spec (digestEncoderBytes (LaneDigest53 6#u32)) 0#usize (by scalar_tac))
  have value : byte = 6#u8 := by
    rw [hp]
    decide +kernel
  rw [hbyte,value]

theorem lane_digest_byte7_53 : first_canonical_byte (LaneDigest53 7#u32) = .ok (7#u8) := by
  unfold first_canonical_byte
  rw [digest_encoder_returns]
  simp only [bind_ok]
  obtain ⟨byte,hbyte,hp⟩ := spec_result (Array.index_usize_spec (digestEncoderBytes (LaneDigest53 7#u32)) 0#usize (by scalar_tac))
  have value : byte = 7#u8 := by
    rw [hp]
    decide +kernel
  rw [hbyte,value]

theorem lane_cases53 (L : U8) (hL : L.val < 8) : L = 0#u8 ∨ L = 1#u8 ∨ L = 2#u8 ∨ L = 3#u8 ∨ L = 4#u8 ∨ L = 5#u8 ∨ L = 6#u8 ∨ L = 7#u8 := by
  have : L.val = 0 ∨ L.val = 1 ∨ L.val = 2 ∨ L.val = 3 ∨ L.val = 4 ∨ L.val = 5 ∨ L.val = 6 ∨ L.val = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h
  · left; apply UScalar.eq_of_val_eq; simpa using h
  · right; left; apply UScalar.eq_of_val_eq; simpa using h
  · right; right; left; apply UScalar.eq_of_val_eq; simpa using h
  · right; right; right; left; apply UScalar.eq_of_val_eq; simpa using h
  · right; right; right; right; left; apply UScalar.eq_of_val_eq; simpa using h
  · right; right; right; right; right; left; apply UScalar.eq_of_val_eq; simpa using h
  · right; right; right; right; right; right; left; apply UScalar.eq_of_val_eq; simpa using h
  · right; right; right; right; right; right; right; apply UScalar.eq_of_val_eq; simpa using h

theorem lane_digest53 (L : U8) (hL : L.val < 8) :
    ∃ z : Digest12, CanonicalWords11 z ∧ pool_v1_pair_forest_output_lane_v1 z = .ok (.Ok L) := by
  have viaByte : ∀ (k : U32) (b : U8), k.val < 8 → first_canonical_byte (LaneDigest53 k) = .ok b → b &&& 7#u8 = L →
      ∃ z : Digest12, CanonicalWords11 z ∧ pool_v1_pair_forest_output_lane_v1 z = .ok (.Ok L) := by
    intro k b hk first mask
    refine ⟨LaneDigest53 k,lane_digest_canonical53 k hk,?_⟩
    have h := (lane_first_byte52 _ (lane_digest_canonical53 k hk) b first).1
    rw [h,mask]
  rcases lane_cases53 L hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact viaByte 0#u32 0#u8 (by decide) lane_digest_byte0_53 (by decide)
  · exact viaByte 1#u32 1#u8 (by decide) lane_digest_byte1_53 (by decide)
  · exact viaByte 2#u32 2#u8 (by decide) lane_digest_byte2_53 (by decide)
  · exact viaByte 3#u32 3#u8 (by decide) lane_digest_byte3_53 (by decide)
  · exact viaByte 4#u32 4#u8 (by decide) lane_digest_byte4_53 (by decide)
  · exact viaByte 5#u32 5#u8 (by decide) lane_digest_byte5_53 (by decide)
  · exact viaByte 6#u32 6#u8 (by decide) lane_digest_byte6_53 (by decide)
  · exact viaByte 7#u32 7#u8 (by decide) lane_digest_byte7_53 (by decide)

theorem lane_routing53 (commitment : Digest12) (hc : CanonicalWords11 commitment) :
    ∃ (lane : U8) (z : Digest12), pool_v1_pair_forest_deposit_lane_v1 commitment = .ok (.Ok lane) ∧ lane.val < 8 ∧
      CanonicalWords11 z ∧ pool_v1_pair_forest_output_lane_v1 z = .ok (.Ok lane) := by
  obtain ⟨lane,ok,small⟩ := deposit_lane_success commitment hc
  obtain ⟨z,zc,route⟩ := lane_digest53 lane small
  exact ⟨lane,z,ok,small,zc,route⟩

#print axioms lane_digest_canonical53
#print axioms lane_digest_byte0_53
#print axioms lane_digest_byte7_53
#print axioms lane_digest53
#print axioms lane_routing53
end AspisRefine.BorrowFix53
end
