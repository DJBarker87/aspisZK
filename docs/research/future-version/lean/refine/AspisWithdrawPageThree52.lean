import AspisPoolHashBytes3
import AspisPoolHashPageDecode3
import AspisDepositWriteEnvironment12

/-! Round 52, part 1a. The root-history page of a lane whose next leaf index is 2: three retained roots (slots 0, 1, 2),
`filled = 3`. This is `PageImage13` / `page_parts3` / `page_roots3` / `page_header3` / `page_read3` / `page_image_decodes3`
(AspisDepositPageFrontier13.lean:18, AspisPoolHashPageWire3.lean, AspisPoolHashPageLoop3.lean, AspisPoolHashPageDecode3.lean) with
one more root; and `page_append_three52`, the single-root append of the emitted `root_page_append_one_v1` at slot 3
(`page_append_two12`, AspisDepositWriteEnvironment12.lean:23, is its two-root analogue). No digest and no page
validator is evaluated; the unused suffix stays one replicate term. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash52
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.Pool
attribute [local instance] Classical.propDecidable

/-- Three retained roots, `filled = 3`. -/
def PageImage52 (laneBytes first second third : Array U8 32#usize) : Array U8 8256#usize :=
  Array.make 8256#usize
    ([65#u8,83#u8,80#u8,82#u8,1#u8,8#u8,1#u8,0#u8] ++ laneBytes.val ++
      List.replicate 16 (0#u8) ++ [3#u8,0#u8] ++ List.replicate 6 (0#u8) ++
      first.val ++ second.val ++ third.val ++ List.replicate 8096 (0#u8)) (by
        simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate,
          Array.length_eq,UScalar.ofNatCore_val_eq])

abbrev page52 (lane first second third : Array U8 32#usize) : Slice U8 :=
  Array.to_slice (PageImage52 lane first second third)

theorem page_parts52 (lane first second third : Array U8 32#usize) :
    rangeSlice2 (page52 lane first second third) 8#usize 40#usize = .ok (Array.to_slice lane) ∧
    rangeSlice2 (page52 lane first second third) 40#usize 48#usize = .ok (Array.to_slice (zeroBytes3 8#usize)) ∧
    rangeSlice2 (page52 lane first second third) 48#usize 56#usize = .ok (Array.to_slice (zeroBytes3 8#usize)) ∧
    rangeSlice2 (page52 lane first second third) 56#usize 58#usize =
      .ok (Array.to_slice (core.num.U16.to_le_bytes (3#u16))) ∧
    rangeSlice2 (page52 lane first second third) 58#usize 64#usize = .ok (Array.to_slice (zeroBytes3 6#usize)) ∧
    rangeSlice2 (page52 lane first second third) 64#usize 96#usize = .ok (Array.to_slice first) ∧
    rangeSlice2 (page52 lane first second third) 96#usize 128#usize = .ok (Array.to_slice second) ∧
    rangeSlice2 (page52 lane first second third) 128#usize 160#usize = .ok (Array.to_slice third) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (page52 lane first second third) {«end» := 4#usize} =
      .ok (Array.to_slice aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_MAGIC) ∧
    Slice.index_usize (page52 lane first second third) 4#usize = .ok (1#u8) ∧
    Slice.index_usize (page52 lane first second third) 5#usize = .ok (8#u8) ∧
    Slice.index_usize (page52 lane first second third) 6#usize = .ok (1#u8) ∧
    Slice.index_usize (page52 lane first second third) 7#usize = .ok (0#u8) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (page52 lane first second third) {start := 160#usize} =
      .ok (Array.to_slice (zeroBytes3 8096#usize)) := by
  have ll := lane.length_eq
  have fl := first.length_eq
  have sl := second.length_eq
  have tl := third.length_eq
  repeat' apply And.intro
  all_goals simp [-List.reduceReplicate,rangeSlice2,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice,core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    page52,PageImage52,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,
    List.take_append,List.drop_append,ll,fl,sl,tl,
    aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_MAGIC,Slice.index_usize]
  simp [core.num.U16.to_le_bytes,BitVec.toLEBytes]
  decide

theorem cast_three52 : core.convert.num.FromUsizeU16.from (3#u16) = 3#usize := by
  apply UScalar.eq_of_val_eq
  simp only [core.convert.num.FromUsizeU16.from_val_eq,UScalar.ofNatCore_val_eq]

theorem page_body52 (row : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (data : Slice U8) (slot next product start stop : Usize)
    (bytes : Array U8 32#usize) (root : Digest12)
    (small : slot.val < 3)
    (hmul : Usize.wrapping_mul slot (32#usize) = product)
    (hstart : Usize.wrapping_add (64#usize) product = start)
    (hstop : Usize.wrapping_add start (32#usize) = stop)
    (hnext : Usize.wrapping_add slot (1#usize) = next)
    (read : rangeSlice2 data start stop = .ok (Array.to_slice bytes))
    (decode : aspis_statement.atomic_statement.decode_digest_canonical bytes = .ok (.Ok root)) :
    history.validate_root_page_bytes_loop.body data (3#u16) slot true = .ok (.cont (next,true)) := by
  have hlt : slot < 3#usize := by scalar_tac
  unfold history.validate_root_page_bytes_loop.body history.PAGE_ROOTS_OFFSET
  simp only [cast_three52,hlt,ite_true,lift,bind_ok,hmul,hstart,hstop,read,
    shared_array_slice2,core.result.Result.unwrap,decode,row.2.1,hnext,Bool.false_eq_true,ite_false]

theorem page_roots52 (row : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (lane first second third : Array U8 32#usize) (d1 d2 d3 : Digest12)
    (decode1 : aspis_statement.atomic_statement.decode_digest_canonical first = .ok (.Ok d1))
    (decode2 : aspis_statement.atomic_statement.decode_digest_canonical second = .ok (.Ok d2))
    (decode3 : aspis_statement.atomic_statement.decode_digest_canonical third = .ok (.Ok d3)) :
    history.validate_root_page_bytes_loop (page52 lane first second third) (3#u16) (0#usize) true = .ok true := by
  obtain ⟨_,_,_,_,_,r1,r2,r3,_⟩ := page_parts52 lane first second third
  have b0 := page_body52 row (page52 lane first second third) (0#usize) (1#usize)
    (0#usize) (64#usize) (96#usize) first d1 (by scalar_tac)
    (usize_mul3 _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac)) r1 decode1
  have b1 := page_body52 row (page52 lane first second third) (1#usize) (2#usize)
    (32#usize) (96#usize) (128#usize) second d2 (by scalar_tac)
    (usize_mul3 _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac)) r2 decode2
  have b2 := page_body52 row (page52 lane first second third) (2#usize) (3#usize)
    (64#usize) (128#usize) (160#usize) third d3 (by scalar_tac)
    (usize_mul3 _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac))
    (AspisRefine.Parser.usize_wrapping_add_eq _ _ _ (by scalar_tac)) r3 decode3
  unfold history.validate_root_page_bytes_loop
  rw [loop.eq_1]
  dsimp only
  rw [b0,bind_ok]
  dsimp only
  rw [loop.eq_1]
  dsimp only
  rw [b1,bind_ok]
  dsimp only
  rw [loop.eq_1]
  dsimp only
  rw [b2,bind_ok]
  dsimp only
  rw [loop.eq_1]
  dsimp only
  simp only [history.validate_root_page_bytes_loop.body,cast_three52,
    show ¬(3#usize < 3#usize) from by scalar_tac,ite_false,lift,bind_ok]

theorem page_header52
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (resultRow : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (key : solana_pubkey.Pubkey) (lane first second third : Array U8 32#usize) (d1 d2 d3 : Digest12)
    (keyDecode : solana_pubkey.Pubkey.new_from_array lane = .ok key)
    (decode1 : aspis_statement.atomic_statement.decode_digest_canonical first = .ok (.Ok d1))
    (decode2 : aspis_statement.atomic_statement.decode_digest_canonical second = .ok (.Ok d2))
    (decode3 : aspis_statement.atomic_statement.decode_digest_canonical third = .ok (.Ok d3)) :
    history.validate_root_page_bytes (page52 lane first second third) key (0#u64) =
      .ok (.Ok ⟨key,0#u64,0#u64,3#u16⟩) := by
  obtain ⟨pool,number,sequence,filled,reserved,_,_,_,magic,v,capacity,encoding,zero,tail⟩ :=
    page_parts52 lane first second third
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have roots := page_roots52 resultRow lane first second third d1 d2 d3 decode1 decode2 decode3
  have mul := usize_mul3 (3#usize) (32#usize) (96#usize) (by scalar_tac)
  have add := AspisRefine.Parser.usize_wrapping_add_eq (64#usize) (96#usize) (160#usize) (by scalar_tac)
  have cast : UScalar.cast .U64 (256#usize) = 256#u64 := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
    decide
  have multiply : U64.checked_mul (0#u64) (256#u64) = some (0#u64) := by rfl
  have z : core.num.U64.from_le_bytes (zeroBytes3 (8#usize)) = 0#u64 := by
    unfold core.num.U64.from_le_bytes
    rfl
  have three : core.num.U16.from_le_bytes (core.num.U16.to_le_bytes (3#u16)) = 3#u16 := by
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
    core.result.Result.unwrap,keyDecode,z,three,lift,root_capacity,cast,multiply]
  simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,eqRow,
    ne_self_iff_false,decide_false,decide_true,Bool.not_true,Bool.false_eq_true,
    bind_ok,ite_false,bne_self_eq_false,cast_three52,
    show ¬(3#usize > 256#usize) from by scalar_tac]
  simp only [roots,bind_ok,ite_true,cast_three52,mul,history.PAGE_ROOTS_OFFSET,add,tail,
    page_zero3,bind_ok,ite_true]
  simp [lift,bind_tc_eq]

theorem page_read52 (key : solana_pubkey.Pubkey) (lane first second third : Array U8 32#usize)
    (d3 : Digest12)
    (decode3 : aspis_statement.atomic_statement.decode_digest_canonical third = .ok (.Ok d3)) :
    history.read_retained_root (page52 lane first second third) ⟨key,0#u64,0#u64,3#u16⟩ (2#u64) =
      .ok (.Ok d3) := by
  obtain ⟨_,_,_,_,_,_,_,read,_⟩ := page_parts52 lane first second third
  obtain ⟨location,success,page,slot⟩ := root_location_success (2#u64)
  have p : location.page_number = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using page
  have s : location.slot = 2#u16 := by apply UScalar.eq_of_val_eq; simpa using slot
  have cast : core.convert.num.FromUsizeU16.from (2#u16) = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp only [core.convert.num.FromUsizeU16.from_val_eq,UScalar.ofNatCore_val_eq]
  have mul := usize_mul3 (2#usize) (32#usize) (64#usize) (by scalar_tac)
  have add1 := AspisRefine.Parser.usize_wrapping_add_eq (64#usize) (64#usize) (128#usize) (by scalar_tac)
  have add2 := AspisRefine.Parser.usize_wrapping_add_eq (128#usize) (32#usize) (160#usize) (by scalar_tac)
  unfold history.read_retained_root
  simp only [success,bind_ok,p,s,bne_self_eq_false,Bool.false_eq_true,ite_false,
    show ¬(2#u16 ≥ 3#u16) from by scalar_tac,cast,lift,mul,
    history.PAGE_ROOTS_OFFSET,add1,add2,read,shared_array_slice2,core.result.Result.unwrap,
    decode3,core.result.Result.map_err]

/-- The page-image decoding goal for the three-root page: the validator accepts the image with header `filled = 3`, and the
retained root at leaf index 2 is the third root. -/
theorem page_image_decodes52
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (results : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (laneKey : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (first second third : Digest12) (firstBytes secondBytes thirdBytes : Array U8 32#usize)
    (hc1 : CanonicalWords11 first) (hc2 : CanonicalWords11 second) (hc3 : CanonicalWords11 third)
    (keyDecode : solana_pubkey.Pubkey.new_from_array laneBytes = .ok laneKey)
    (enc1 : aspis_statement.atomic_statement.encode_digest_canonical first = .ok firstBytes)
    (enc2 : aspis_statement.atomic_statement.encode_digest_canonical second = .ok secondBytes)
    (enc3 : aspis_statement.atomic_statement.encode_digest_canonical third = .ok thirdBytes) :
    history.validate_root_page_bytes (Array.to_slice (PageImage52 laneBytes firstBytes secondBytes thirdBytes)) laneKey (0#u64) =
      .ok (.Ok ⟨laneKey,0#u64,0#u64,3#u16⟩) ∧
    history.read_retained_root (Array.to_slice (PageImage52 laneBytes firstBytes secondBytes thirdBytes))
      ⟨laneKey,0#u64,0#u64,3#u16⟩ (2#u64) = .ok (.Ok third) := by
  have e1 : firstBytes = digestEncoderBytes first :=
    Result.ok_injective (enc1.symm.trans (digest_encoder_returns first))
  have e2 : secondBytes = digestEncoderBytes second :=
    Result.ok_injective (enc2.symm.trans (digest_encoder_returns second))
  have e3 : thirdBytes = digestEncoderBytes third :=
    Result.ok_injective (enc3.symm.trans (digest_encoder_returns third))
  subst firstBytes secondBytes thirdBytes
  exact ⟨page_header52 row results eqRow laneKey laneBytes _ _ _ first second third keyDecode
      (decode_encoded2 first hc1) (decode_encoded2 second hc2) (decode_encoded2 third hc3),
    page_read52 laneKey laneBytes _ _ _ third (decode_encoded2 third hc3)⟩

/-- Payload at the next slot of the n = 2, filled = 3 page (slot 3: bytes 160 to 192; the filled counter at 56 to 58 becomes 4). -/
def PageAppend52 (rootBytes : Array U8 32#usize) : history.RootPageAppendOneV1 :=
  ⟨160#usize,192#usize,rootBytes,56#usize,58#usize,core.num.U16.to_le_bytes (U16.wrapping_add (3#u16) (1#u16))⟩

theorem page_append_three52 (header : history.RootPageHeaderV1) (root : Digest12)
    (rootBytes : Array U8 32#usize) (filled : header.filled = 3#u16)
    (encoded : aspis_statement.atomic_statement.encode_digest_canonical root = .ok rootBytes) :
    history.root_page_append_one_v1 header root = .ok (PageAppend52 rootBytes) := by
  have mul : Usize.wrapping_mul (3#usize) (32#usize) = 96#usize := by
    apply UScalar.eq_of_val_eq
    simpa only [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq] using small_mod12 96 (by decide)
  have add1 : Usize.wrapping_add (64#usize) (96#usize) = 160#usize := by
    apply UScalar.eq_of_val_eq
    simpa only [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq] using small_mod12 160 (by decide)
  have add2 : Usize.wrapping_add (160#usize) (32#usize) = 192#usize := by
    apply UScalar.eq_of_val_eq
    simpa only [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq] using small_mod12 192 (by decide)
  have cast : core.convert.num.FromUsizeU16.from (3#u16) = 3#usize := cast_three52
  simp [history.root_page_append_one_v1,filled,history.PAGE_ROOTS_OFFSET,
    history.PAGE_FILLED_OFFSET,mul,add1,add2,cast,encoded,PageAppend52,lift,bind_tc_eq]

#print axioms page_parts52
#print axioms page_roots52
#print axioms page_header52
#print axioms page_read52
#print axioms page_image_decodes52
#print axioms page_append_three52
end AspisRefine.PoolHash52
end
