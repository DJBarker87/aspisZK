import AspisPoolHashPageLoop3

/-! Page-image decoding under exactly the three predicates in its target. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.Pool

 theorem page_size3 : aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES =
    .ok (8256#usize) := by
  unfold aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_HEADER_BYTES
  rw [root_capacity]
  simp only [bind_ok]
  rw [AspisRefine.Parser.usize_mul_result (32#usize) (256#usize) (8192#usize) (by scalar_tac)]
  simp only [bind_ok]
  exact AspisRefine.Parser.usize_add_result _ _ _ (by scalar_tac)

 theorem compare_self3 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    {N : Usize} (bytes : Array U8 N) :
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 (Array.to_slice bytes) bytes = .ok false := by
  rw [row]
  simp only [Array.to_slice,Slice.from,Slice.val,Data.ListN.ListN.from_to_inverse,
    ne_self_iff_false,decide_false]

theorem u16_bytes_roundtrip3 (x : U16) :
    core.num.U16.from_le_bytes (core.num.U16.to_le_bytes x) = x := by
  apply UScalar.val_eq_imp
  change ((BitVec.fromLEBytes
    ((core.num.U16.to_le_bytes x).val.map U8.bv)).cast (by simp)).toNat = x.val
  rw [BitVec.toNat_cast]
  unfold core.num.U16.to_le_bytes
  rw [Array.from_val]
  have hm : ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv) = x.bv.toLEBytes := by
    simp only [List.map_map]
    exact List.map_id _
  change (BitVec.fromLEBytes ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv)).toNat = x.val
  rw [hm, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]
  exact U16.bv_toNat x

 theorem page_header3
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (resultRow : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (key : solana_pubkey.Pubkey) (lane first second : Array U8 32#usize) (d1 d2 : Digest12)
    (keyDecode : solana_pubkey.Pubkey.new_from_array lane = .ok key)
    (decode1 : aspis_statement.atomic_statement.decode_digest_canonical first = .ok (.Ok d1))
    (decode2 : aspis_statement.atomic_statement.decode_digest_canonical second = .ok (.Ok d2)) :
    history.validate_root_page_bytes (page3 lane first second) key (0#u64) =
      .ok (.Ok ⟨key,0#u64,0#u64,2#u16⟩) := by
  obtain ⟨pool,number,sequence,filled,reserved,_,_,magic,v,capacity,encoding,zero,tail⟩ :=
    page_parts3 lane first second
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have roots := page_roots3 resultRow lane first second d1 d2 decode1 decode2
  have mul := usize_mul3 (2#usize) (32#usize) (64#usize) (by scalar_tac)
  have add := AspisRefine.Parser.usize_wrapping_add_eq (64#usize) (64#usize) (128#usize) (by scalar_tac)
  have cast : UScalar.cast .U64 (256#usize) = 256#u64 := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
    decide
  have multiply : U64.checked_mul (0#u64) (256#u64) = some (0#u64) := by rfl
  have z : core.num.U64.from_le_bytes (zeroBytes3 (8#usize)) = 0#u64 := by
    unfold core.num.U64.from_le_bytes
    rfl
  have two : core.num.U16.from_le_bytes (core.num.U16.to_le_bytes (2#u16)) = 2#u16 := by
    exact u16_bytes_roundtrip3 _
  unfold history.validate_root_page_bytes
  simp only [array_len12,page_size3,bind_ok,ne_self_iff_false,decide_false,Bool.false_eq_true,ite_false]
  simp only [magic,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false,
    v,capacity,encoding,zero,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_VERSION,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_CAPACITY_LOG2,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    bne_self_eq_false]
  simp only [reserved,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false]
  unfold history.PAGE_POOL_OFFSET history.PAGE_NUMBER_OFFSET history.PAGE_FIRST_SEQUENCE_OFFSET
    history.PAGE_FILLED_OFFSET
  simp only [pool,number,sequence,filled,bind_ok,AspisRefine.BorrowFix10.copy_array_slice10,
    core.result.Result.unwrap,keyDecode,z,two,lift,root_capacity,cast,multiply]
  simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,eqRow,
    ne_self_iff_false,decide_false,decide_true,Bool.not_true,Bool.false_eq_true,
    bind_ok,ite_false,bne_self_eq_false,cast_two3,
    show ¬(2#usize > 256#usize) from by scalar_tac]
  simp only [roots,bind_ok,ite_true,cast_two3,mul,history.PAGE_ROOTS_OFFSET,add,tail,
    page_zero3,bind_ok,ite_true]
  simp [lift,bind_tc_eq]

 theorem page_read3 (key : solana_pubkey.Pubkey) (lane first second : Array U8 32#usize)
    (d2 : Digest12)
    (decode2 : aspis_statement.atomic_statement.decode_digest_canonical second = .ok (.Ok d2)) :
    history.read_retained_root (page3 lane first second) ⟨key,0#u64,0#u64,2#u16⟩ (1#u64) =
      .ok (.Ok d2) := by
  obtain ⟨_,_,_,_,_,_,read,_⟩ := page_parts3 lane first second
  obtain ⟨location,success,page,slot⟩ := root_location_success (1#u64)
  have p : location.page_number = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using page
  have s : location.slot = 1#u16 := by apply UScalar.eq_of_val_eq; simpa using slot
  have cast : core.convert.num.FromUsizeU16.from (1#u16) = 1#usize := by
    apply UScalar.eq_of_val_eq
    simp only [core.convert.num.FromUsizeU16.from_val_eq,UScalar.ofNatCore_val_eq]
  have mul := usize_mul3 (1#usize) (32#usize) (32#usize) (by scalar_tac)
  have add1 := AspisRefine.Parser.usize_wrapping_add_eq (64#usize) (32#usize) (96#usize) (by scalar_tac)
  have add2 := AspisRefine.Parser.usize_wrapping_add_eq (96#usize) (32#usize) (128#usize) (by scalar_tac)
  unfold history.read_retained_root
  simp only [success,bind_ok,p,s,bne_self_eq_false,Bool.false_eq_true,ite_false,
    show ¬(1#u16 ≥ 2#u16) from by scalar_tac,cast,lift,mul,
    history.PAGE_ROOTS_OFFSET,add1,add2,read,shared_array_slice2,core.result.Result.unwrap,
    decode2,core.result.Result.map_err]

 theorem page_image_decodes3 : PageImageDecodesGoal13 := by
  intro row results eqRow key lane first second firstBytes secondBytes hc1 hc2 keyDecode enc1 enc2
  have e1 : firstBytes = digestEncoderBytes first :=
    Result.ok_injective (enc1.symm.trans (digest_encoder_returns first))
  have e2 : secondBytes = digestEncoderBytes second :=
    Result.ok_injective (enc2.symm.trans (digest_encoder_returns second))
  subst firstBytes secondBytes
  exact ⟨page_header3 row results eqRow key lane _ _ first second keyDecode
      (decode_encoded2 first hc1) (decode_encoded2 second hc2),
    page_read3 key lane _ _ second (decode_encoded2 second hc2)⟩

#print axioms page_size3
#print axioms compare_self3
#print axioms u16_bytes_roundtrip3
#print axioms page_header3
#print axioms page_read3
#print axioms page_image_decodes3
end AspisRefine.PoolHash3
end
