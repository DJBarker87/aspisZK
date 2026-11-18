import AspisDepositMasterEnvironment12

/-! Independent write-stage environment check. It reuses the same lane/page
borrow observations as earlier reads. This is a local source-helper result;
no successful load/selection or whole execution is asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix12
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10

/-- Payload at the next slot of the n=1, filled=2 page. -/
def PageAppend12 (rootBytes : Array U8 32#usize) : history.RootPageAppendOneV1 :=
  ⟨128#usize,160#usize,rootBytes,56#usize,58#usize,Array.make 2#usize [3#u8,0#u8]⟩

/-- Tiny width-generic bound; no platform-width hypothesis. -/
theorem small_mod12 (n : Nat) (h : n < 65536) : n % UScalar.size .Usize = n := by
  apply Nat.mod_eq_of_lt
  have lower : 65536 ≤ UScalar.size .Usize := by
    cases System.Platform.numBits_eq <;> simp [UScalar.size,Usize.size,Usize.numBits, *]
  omega

/-- Composition of the digest-encoding observation with the source offsets. -/
theorem page_append_two12 (header : history.RootPageHeaderV1) (root : Digest12)
    (rootBytes : Array U8 32#usize) (filled : header.filled = 2#u16)
    (encoded : aspis_statement.atomic_statement.encode_digest_canonical root = .ok rootBytes) :
    history.root_page_append_one_v1 header root = .ok (PageAppend12 rootBytes) := by
  have mul : Usize.wrapping_mul (2#usize) (32#usize) = 64#usize := by
    apply UScalar.eq_of_val_eq
    simpa only [Usize.wrapping_mul_val_eq,UScalar.ofNatCore_val_eq] using small_mod12 64 (by decide)
  have add1 : Usize.wrapping_add (64#usize) (64#usize) = 128#usize := by
    apply UScalar.eq_of_val_eq
    simpa only [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq] using small_mod12 128 (by decide)
  have add2 : Usize.wrapping_add (128#usize) (32#usize) = 160#usize := by
    apply UScalar.eq_of_val_eq
    simpa only [Usize.wrapping_add_val_eq,UScalar.ofNatCore_val_eq] using small_mod12 160 (by decide)
  have cast : core.convert.num.FromUsizeU16.from (2#u16) = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp only [core.convert.num.FromUsizeU16.from_val_eq,UScalar.ofNatCore_val_eq]
  have encodedFilled : core.num.U16.to_le_bytes (U16.wrapping_add (2#u16) (1#u16)) =
      Array.make 2#usize [3#u8,0#u8] := by
    have add : U16.wrapping_add (2#u16) (1#u16) = 3#u16 := by decide
    rw [add]
    apply Aeneas.Std.Array.ext
    simp only [core.num.U16.to_le_bytes,Aeneas.Std.Array.from_val,Aeneas.Std.Array.make_val]
    decide
  simp [history.root_page_append_one_v1,filled,history.PAGE_ROOTS_OFFSET,
    history.PAGE_FILLED_OFFSET,mul,add1,add2,cast,encodedFilled,encoded,PageAppend12,lift,bind_tc_eq]

theorem array_len12 {T : Type} {N : Usize} (bytes : Array T N) :
    Slice.len (Array.to_slice bytes) = N := by
  apply UScalar.eq_of_val_eq
  rw [Slice.len_val,Array.length_to_slice]

theorem lane_size12 :
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok (768#usize) := by
  rw [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES,
    aspis_statement.pool_v1.incremental_merkle.POOL_V1_TREE_STATE_ACCOUNT_BYTES,
    aspis_statement.pool_v1.incremental_merkle.POOL_V1_TREE_STATE_HEADER_BYTES,
    aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH,
    aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES]
  rw [AspisRefine.Parser.usize_mul_result 32#usize 20#usize 640#usize (by decide)]
  simp only [bind_ok]
  rw [AspisRefine.Parser.usize_add_result 48#usize 640#usize 688#usize (by decide)]
  simp only [bind_ok]
  exact AspisRefine.Parser.usize_add_result 80#usize 688#usize 768#usize (by decide)

theorem small_sub12 (x y : Usize) (h : y.val ≤ x.val) :
    (Usize.wrapping_sub x y).val = x.val - y.val := by
  rw [Usize.wrapping_sub_val_eq]
  have yBound : y.val < UScalar.size .Usize := by simpa only [UScalar.size] using y.hBounds
  have xBound : x.val < UScalar.size .Usize := by simpa only [UScalar.size] using x.hBounds
  have hy : y.val ≤ UScalar.size .Usize := by omega
  have hx : x.val - y.val < UScalar.size .Usize := by omega
  have sum : x.val + (UScalar.size .Usize - y.val) = (x.val - y.val) + UScalar.size .Usize := by omega
  rw [sum,Nat.add_mod_right,Nat.mod_eq_of_lt hx]

/-- Positive length read from the exact supplied borrow, without a second
snapshot or a post-write byte observation. -/
theorem length_from_borrow12 (info : solana_account_info.AccountInfo)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (bytes : Slice U8)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    pair_forest.account_data_len_v1 info = .ok (.Ok (Slice.len bytes)) := by
  simp [pair_forest.account_data_len_v1,borrow,read]

/-- Actual write helper, with both old byte reads preceding all writes.
The three SDK writes are distinct observations at the defined payloads. -/
theorem write_existing_two12
    (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
    (rootBytes : Array U8 32#usize) (filled : header.filled = 2#u16)
    (encoded : aspis_statement.atomic_statement.encode_digest_canonical inputs.append.root = .ok rootBytes)
    (laneGuard pageGuard : core.cell.Ref (Slice U8))
    (laneRelease pageRelease :
      core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (laneBytes : Array U8 768#usize) (pageBytes : Array U8 8256#usize)
    (laneBorrow : solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok laneGuard,laneRelease))
    (laneRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref laneGuard = .ok (Array.to_slice laneBytes))
    (pageBorrow : solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok pageGuard,pageRelease))
    (pageRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref pageGuard = .ok (Array.to_slice pageBytes))
    (writeLane : account_write.write_account_data_v1 (a 1) 0#usize 768#usize
      (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()))
    (writeRoot : account_write.write_account_data_v1 (a 2) 128#usize 160#usize
      (Array.to_slice rootBytes) = .ok (.Ok ()))
    (writeFilled : account_write.write_account_data_v1 (a 2) 56#usize 58#usize
      (Array.to_slice (Array.make 2#usize [3#u8,0#u8])) = .ok (.Ok ())) :
    pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) 2#usize none (.ExistingSamePage header) inputs =
      .ok (.Ok ()) := by
  have append := page_append_two12 header inputs.append.root rootBytes filled encoded
  have laneLen := length_from_borrow12 (a 1) laneGuard laneRelease _ laneBorrow laneRead
  have pageLen := length_from_borrow12 (a 2) pageGuard pageRelease _ pageBorrow pageRead
  simp only [array_len12] at laneLen pageLen
  have subLane : Usize.wrapping_sub (768#usize) (0#usize) = 768#usize := by
    apply UScalar.eq_of_val_eq
    simpa using small_sub12 (768#usize) (0#usize) (by decide)
  have subRoot : Usize.wrapping_sub (160#usize) (128#usize) = 32#usize := by
    apply UScalar.eq_of_val_eq
    simpa using small_sub12 (160#usize) (128#usize) (by decide)
  have subFilled : Usize.wrapping_sub (58#usize) (56#usize) = 2#usize := by
    apply UScalar.eq_of_val_eq
    simpa using small_sub12 (58#usize) (56#usize) (by decide)
  simp [pair_forest.write_deposit_accounts_v1,EntrySlice10,Slice.index_usize,
    pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX,pair_forest.deposit_page_write_v1,
    append,PageAppend12,laneLen,pageLen,pair_forest.created_or_account_data_len_v1,
    pair_forest.write_range_fits_v1,pair_forest.root_page_write_fits_v1,
    pair_forest.write_root_page_v1,writeLane,writeRoot,writeFilled,
    lane_size12,array_len12,subLane,subRoot,subFilled,lift,bind_tc_eq]

#print axioms array_len12
#print axioms lane_size12
#print axioms small_sub12
#print axioms small_mod12
#print axioms page_append_two12
#print axioms length_from_borrow12
#print axioms write_existing_two12
end AspisRefine.BorrowFix12
end
