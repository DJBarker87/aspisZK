import AspisRolloverPageDecode30

/-! Round 30. `validate_root_page_bytes` on the full current page returns the
header (page 0, first sequence 0, filled 256); `read_retained_root` at
sequence 255 returns the canonical decoding of the root at slot 255. The
header checks follow POOL-HASH `page_header3`; the root loop is
`page_roots30`. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash30
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.Pool
open AspisRefine.PoolHash27

theorem page_header30
    (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (resultRow : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (key : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (roots : List (Array U8 32#usize)) (full : roots.length = 256)
    (decodes : ∀ r ∈ roots, ∃ d : Digest12,
      aspis_statement.atomic_statement.decode_digest_canonical r = .ok (.Ok d))
    (keyDecode : solana_pubkey.Pubkey.new_from_array laneBytes = .ok key) :
    history.validate_root_page_bytes (page30 laneBytes roots full) key (0#u64) =
      .ok (.Ok ⟨key,0#u64,0#u64,256#u16⟩) := by
  obtain ⟨pool,number,sequence,filled,reserved,magic,v,capacity,encoding,zero,tail⟩ :=
    page_parts30 laneBytes roots full
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have rootsOk := page_roots30 resultRow laneBytes roots full decodes
  have mul := usize_mul3 (256#usize) (32#usize) (8192#usize) (by scalar_tac)
  have add := AspisRefine.Parser.usize_wrapping_add_eq (64#usize) (8192#usize) (8256#usize) (by scalar_tac)
  have cast : UScalar.cast .U64 (256#usize) = 256#u64 := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
    decide
  have multiply : U64.checked_mul (0#u64) (256#u64) = some (0#u64) := by rfl
  have z : core.num.U64.from_le_bytes (zeroBytes3 (8#usize)) = 0#u64 := by
    unfold core.num.U64.from_le_bytes
    rfl
  have two : core.num.U16.from_le_bytes (core.num.U16.to_le_bytes (256#u16)) = 256#u16 :=
    u16_bytes_roundtrip3 _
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
    bind_ok,ite_false,bne_self_eq_false,cast256_30,
    show ¬(256#usize > 256#usize) from by scalar_tac]
  simp only [rootsOk,bind_ok,ite_true,cast256_30,mul,history.PAGE_ROOTS_OFFSET,add,tail,
    page_zero3,bind_ok,ite_true]
  simp [lift,bind_tc_eq]

theorem page_read30 (key : solana_pubkey.Pubkey) (laneBytes : Array U8 32#usize)
    (roots : List (Array U8 32#usize)) (full : roots.length = 256) (d : Digest12)
    (decode : aspis_statement.atomic_statement.decode_digest_canonical (roots[255]'(by omega)) = .ok (.Ok d)) :
    history.read_retained_root (page30 laneBytes roots full) ⟨key,0#u64,0#u64,256#u16⟩ (255#u64) =
      .ok (.Ok d) := by
  have read := root_slice30 laneBytes roots full 255 (by omega)
  have a : u30 (64 + 32*255) = 8224#usize := by
    apply UScalar.eq_of_val_eq; rw [u30_val _ (by omega)]; rfl
  have b : u30 (96 + 32*255) = 8256#usize := by
    apply UScalar.eq_of_val_eq; rw [u30_val _ (by omega)]; rfl
  rw [a,b] at read
  obtain ⟨location,success,page,slot⟩ := root_location_success (255#u64)
  have p : location.page_number = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using page
  have s : location.slot = 255#u16 := by apply UScalar.eq_of_val_eq; simpa using slot
  have mul := usize_mul3 (255#usize) (32#usize) (8160#usize) (by scalar_tac)
  have add1 := AspisRefine.Parser.usize_wrapping_add_eq (64#usize) (8160#usize) (8224#usize) (by scalar_tac)
  have add2 := AspisRefine.Parser.usize_wrapping_add_eq (8224#usize) (32#usize) (8256#usize) (by scalar_tac)
  unfold history.read_retained_root
  simp only [success,bind_ok,p,s,bne_self_eq_false,Bool.false_eq_true,ite_false,
    show ¬(255#u16 ≥ 256#u16) from by scalar_tac,cast255_30,lift,mul,
    history.PAGE_ROOTS_OFFSET,add1,add2,read,shared_array_slice2,core.result.Result.unwrap,
    decode,core.result.Result.map_err]

#print axioms page_header30
#print axioms page_read30
end AspisRefine.PoolHash30
end
