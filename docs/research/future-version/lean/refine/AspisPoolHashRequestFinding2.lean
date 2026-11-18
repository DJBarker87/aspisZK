import AspisPoolHashRequestDecode2

/-! The unchanged request target is false under its adopted comparison row.
The corrected success domain and the complementary clean rejection are exact. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.Pool

 theorem request_corrected_success2 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (owner salt : Digest12) (amount : U32)
    (ho : CanonicalWords11 owner) (hs : CanonicalWords11 salt)
    (positive : 0 < amount.val) (small : amount.val < 1073741824) :
    ∃ bytes request, RequestBytes12 owner salt amount = .ok bytes ∧ bytes.val.length = 80 ∧
      pair_forest.decode_pair_forest_deposit_instruction_v1 bytes = .ok (.Ok request) ∧
      request.owner_key = owner ∧ request.salt = salt ∧ request.amount = amount := by
  have hz : amount ≠ 0#u32 := by intro h; subst amount; scalar_tac
  refine ⟨requestWire2 (digestEncoderBytes owner) (digestEncoderBytes salt) amount,
    requestValue2 owner salt amount,request_bytes_returns2 owner salt amount,
    request_wire_length2 _ _ _,?_,rfl,rfl,rfl⟩
  rw [request_decode_cases2 row owner salt amount ho hs,if_neg (not_or.mpr ⟨hz,by omega⟩)]

 theorem request_exact_amount_domain2 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (owner salt : Digest12) (amount : U32)
    (ho : CanonicalWords11 owner) (hs : CanonicalWords11 salt) :
    (∃ request, pair_forest.decode_pair_forest_deposit_instruction_v1
        (requestWire2 (digestEncoderBytes owner) (digestEncoderBytes salt) amount) = .ok (.Ok request)) ↔
      0 < amount.val ∧ amount.val < 1073741824 := by
  rw [request_decode_cases2 row owner salt amount ho hs]
  by_cases hz : amount = 0#u32
  · subst amount
    simp
  · have positive : 0 < amount.val := by
      have h : amount.val ≠ 0 := by intro h; apply hz; apply UScalar.val_eq_imp; simpa using h
      omega
    by_cases big : amount.val ≥ 1073741824
    · simp [hz,big]
    · simp [hz,big,positive,show amount.val < 1073741824 from by omega]

 theorem request_counterexample2 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    ∃ bytes, RequestBytes12 zeroDigest zeroDigest (1073741824#u32) = .ok bytes ∧
      pair_forest.decode_pair_forest_deposit_instruction_v1 bytes =
        .ok (.Err deposit_transport.DepositInstructionFormatErrorV1.InvalidAmount) := by
  refine ⟨requestWire2 (digestEncoderBytes zeroDigest) (digestEncoderBytes zeroDigest) (1073741824#u32),
    request_bytes_returns2 _ _ _,?_⟩
  rw [request_decode_cases2 row _ _ _ zero_canonical zero_canonical]
  simp

 theorem request_goal_false2 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    ¬ RequestCodecGoal12 := by
  intro goal
  obtain ⟨bytes,request,hb,_,hd,_⟩ := goal row zeroDigest zeroDigest (1073741824#u32)
    zero_canonical zero_canonical (by decide) (by decide)
  obtain ⟨other,ho,he⟩ := request_counterexample2 row
  have same : bytes = other := Result.ok_injective (hb.symm.trans ho)
  rw [same,he] at hd
  cases Result.ok_injective hd

#print axioms request_corrected_success2
#print axioms request_exact_amount_domain2
#print axioms request_counterexample2
#print axioms request_goal_false2
end AspisRefine.PoolHash2
end
