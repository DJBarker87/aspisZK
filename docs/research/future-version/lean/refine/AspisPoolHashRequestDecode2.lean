import AspisPoolHashRequestWire2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1
open AspisRefine.Pool

 theorem value_limit2 : aspis_statement.spend.VALUE_LIMIT = .ok (1073741824#u32) := by
  unfold aspis_statement.spend.VALUE_LIMIT
  have hs : (1#u32 <<< 30#i32) ⦃ fun x => x = 1073741824#u32 ⦄ := by
    step*
    all_goals scalar_tac
  obtain ⟨out,he,rfl⟩ := spec_result hs
  exact he

 theorem checked_add_small2 (a b c : Usize) (h : a.val + b.val = c.val) :
    Usize.checked_add a b = some c := by
  unfold Usize.checked_add core.num.checked_add_UScalar
  rw [AspisRefine.Parser.usize_add_result a b c h]
  rfl

 theorem instruction_max2 : deposit_transport.POOL_V1_DEPOSIT_INSTRUCTION_MAX_BYTES = .ok (592#usize) := by
  unfold deposit_transport.POOL_V1_DEPOSIT_INSTRUCTION_MAX_BYTES
    deposit_transport.POOL_V1_DEPOSIT_INSTRUCTION_HEADER_BYTES
    aspis_statement.pool_v1.deposit.POOL_V1_ENCRYPTED_NOTE_PAYLOAD_MAX_BYTES
  rw [checked_add_small2 80#usize 512#usize 592#usize (by scalar_tac)]
  simp only [lift,bind_ok]

 theorem payment_check2 (digest : Digest12) (hc : CanonicalWords11 digest) :
    aspis_statement.pool_v1.payment_relation.digest_is_canonical digest = .ok true := by
  obtain ⟨out,he,rfl⟩ := spec_result (show
      aspis_statement.pool_v1.payment_relation.digest_is_canonical digest ⦃ fun b => b = true ⦄ from by
    unfold aspis_statement.pool_v1.payment_relation.digest_is_canonical aspis_core.field.P
    step*)
  exact he

 theorem decode_encoded2 (digest : Digest12) (hc : CanonicalWords11 digest) :
    aspis_statement.atomic_statement.decode_digest_canonical (digestEncoderBytes digest) = .ok (.Ok digest) :=
  digest_codec_roundtrip digest (payment_check2 digest hc)

 def requestValue2 (owner salt : Digest12) (amount : U32) : deposit.DepositRequestV1 :=
  ⟨owner,amount,salt,Slice.from [] (by simp)⟩

/-- The whole U32 amount domain: success exactly for 0 < amount < 2^30. -/
 theorem request_decode_cases2 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (owner salt : Digest12) (amount : U32)
    (ho : CanonicalWords11 owner) (hs : CanonicalWords11 salt) :
    pair_forest.decode_pair_forest_deposit_instruction_v1
      (requestWire2 (digestEncoderBytes owner) (digestEncoderBytes salt) amount) =
      if amount = 0#u32 ∨ amount.val ≥ 1073741824 then
        .ok (.Err deposit_transport.DepositInstructionFormatErrorV1.InvalidAmount)
      else .ok (.Ok (requestValue2 owner salt amount)) := by
  let ob := digestEncoderBytes owner
  let sb := digestEncoderBytes salt
  change pair_forest.decode_pair_forest_deposit_instruction_v1 (requestWire2 ob sb amount) = _
  obtain ⟨howner,hsalt,hamount,hreserved,hlen,hmagic,hversion,hzero⟩ := request_wire_parts2 ob sb amount
  have magicEq := row (Array.to_slice pair_forest.POOL_V1_PAIR_FOREST_DEPOSIT_INSTRUCTION_MAGIC)
    pair_forest.POOL_V1_PAIR_FOREST_DEPOSIT_INSTRUCTION_MAGIC
  have reservedEq := row (Array.to_slice (Array.repeat 4#usize (0#u8))) (Array.repeat 4#usize (0#u8))
  have len : Slice.len (requestWire2 ob sb amount) = 80#usize := by
    apply UScalar.val_eq_imp
    simpa using request_wire_length2 ob sb amount
  have ownerDecode := decode_encoded2 owner ho
  have saltDecode := decode_encoded2 salt hs
  have addZero := checked_add_small2 80#usize 0#usize 80#usize (by scalar_tac)
  unfold pair_forest.decode_pair_forest_deposit_instruction_v1
    deposit_transport.decode_deposit_instruction_with_magic_v1
  unfold deposit_transport.POOL_V1_DEPOSIT_INSTRUCTION_HEADER_BYTES
    deposit_transport.POOL_V1_DEPOSIT_INSTRUCTION_VERSION
    deposit_transport.INSTRUCTION_OWNER_KEY_OFFSET deposit_transport.INSTRUCTION_AMOUNT_OFFSET
    deposit_transport.INSTRUCTION_SALT_OFFSET deposit_transport.INSTRUCTION_PAYLOAD_OFFSET
  unfold deposit_transport.POOL_V1_DEPOSIT_INSTRUCTION_HEADER_BYTES
  simp only [len,instruction_max2,bind_ok]
  simp only [show ¬(80#usize < 80#usize) from by scalar_tac,
    show ¬(80#usize > 592#usize) from by scalar_tac,ite_false]
  simp only [hmagic,bind_ok,magicEq,Array.to_slice_val,ne_self_iff_false,decide_false,ite_false,
    hversion,hzero,show (1#u8 != 1#u8) = false from by decide,
    show (0#u8 != 0#u8) = false from by decide,Bool.false_eq_true]
  simp only [show rangeSlice2 (requestWire2 ob sb amount) 44#usize 48#usize = _ from hreserved,
    bind_ok,reservedEq,Array.to_slice_val,ne_self_iff_false,decide_false,ite_false]
  simp only [show rangeSlice2 (requestWire2 ob sb amount) 6#usize 8#usize = _ from hlen,
    bind_ok,AspisRefine.BorrowFix10.copy_array_slice10,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]

#print axioms value_limit2
#print axioms checked_add_small2
#print axioms instruction_max2
#print axioms payment_check2
#print axioms decode_encoded2
#print axioms request_decode_cases2
end AspisRefine.PoolHash2
end
