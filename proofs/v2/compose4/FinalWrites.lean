import compose4.Handler

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds4.NativePoolHandlers24
open V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

private theorem len {n} (b : Array U8 n) : Slice.len b.to_slice = n := by
  apply UScalar.val_eq_imp
  rw [Slice.len_val]
  change b.to_slice.val.length = _
  rw [Array.val_to_slice,b.property]

private theorem fits (n i j d : Usize) (h : j ≤ n) (w : i.val + d.val = j.val) :
    write_range_fits_24 n i j d = .ok true := by
  have ij : i ≤ j := (UScalar.le_equiv _ _).mpr (by omega)
  have sub : Usize.wrapping_sub j i = d := by
    apply UScalar.val_eq_imp
    have lt := UScalar.hSize i
    rw [Usize.wrapping_sub_val_eq,show j.val + (UScalar.size .Usize - i.val) =
      d.val + UScalar.size .Usize from by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (UScalar.hSize d)]
  unfold write_range_fits_24
  simp only [ite_eq_left ij,lift,bind_ok,sub,↓reduceIte,decide_eq_true h]

theorem page_fits : root_page_write_fits_24 appendRoot 5184#usize = .ok true := by
  unfold root_page_write_fits_24 appendRoot aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
  simp only [page_size,bind_ok,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,lift,page_end,
    len,page_filled_offset_eq,fits 5184#usize 144#usize 184#usize 40#usize (by decide) rfl,
    fits 5184#usize 56#usize 58#usize 2#usize (by decide) rfl]

private theorem copyPart {n : Usize} (a : Array U8 48#usize) (i j : Usize)
    (src : Array U8 n) (size : i.val + n.val = j.val) (bound : j.val ≤ 48) :
    ∃ part back, core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8))
        a {start := i, «end» := j} = .ok (part,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 part src.to_slice = .ok src.to_slice := by
  have length : a.to_slice.val.length = 48 := by rw [Array.val_to_slice,a.property]; rfl
  have range : i ≤ j ∧ j.val ≤ a.to_slice.length :=
    ⟨(UScalar.le_equiv _ _).mpr (by omega),by change j.val ≤ a.to_slice.val.length; omega⟩
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
    core.slice.index.SliceIndexRangeUsizeSlice core.slice.index.SliceIndexRangeUsizeSlice.index_mut
    core.slice.index.Slice.index_mut
  dsimp only
  rw [ite_eq_left range,bind_tc_ok]
  refine ⟨_,_,rfl,?_⟩
  unfold core.slice.Slice.copy_from_slice
  apply ite_eq_left
  rw [len]
  apply UScalar.val_eq_imp
  rw [Slice.len_val]
  simp [List.slice,Slice.length]
  omega

def markerBytes := Slice.from (markerImage24Bytes serialBytes)
  (by rw [markerImage24Bytes_length]; scalar_tac)

theorem write_calls {a : Slice AI} {layout : SpendLayout24} {l pg mark old err created}
    (lane : Slice.index_usize a 2#usize = .ok l)
    (page : Slice.index_usize a 3#usize = .ok pg)
    (marker : Slice.index_usize a layout.marker_index = .ok mark)
    (pick : terminal_page_write_24 layout.page l.key old next_root 2#u64 =
      .ok (.Ok (3#usize,appendRoot,err)))
    (ls : account_data_len_24 l = .ok (.Ok 928#usize))
    (ps : account_data_len_24 pg = .ok (.Ok 5184#usize))
    (ms : created_or_account_data_len_24 created mark = .ok (.Ok 48#usize))
    (lw : account_write.write_account_data_v1 l 0#usize 928#usize laneImage.to_slice = .ok (.Ok ()))
    (rw1 : account_write.write_account_data_v1 pg 144#usize 184#usize newRoot.to_slice = .ok (.Ok ()))
    (rw2 : account_write.write_account_data_v1 pg 56#usize 58#usize count.to_slice = .ok (.Ok ()))
    (mw : account_write.write_account_data_v1 mark 0#usize 48#usize markerBytes = .ok (.Ok ())) :
    write_terminal_state_w24 a old laneImage next_root 2#u64 layout.page serialBytes
      layout.marker_index created = .ok (.Ok ()) := by
  obtain ⟨u,f,h1,h2⟩ := copyPart (Array.repeat 48#usize 0#u8) 0#usize 8#usize
    NULLIFIER_MARKER_24_MAGIC rfl (by decide)
  obtain ⟨v,g,h3,h4⟩ := copyPart (f NULLIFIER_MARKER_24_MAGIC.to_slice) 8#usize 48#usize
    serialBytes rfl (by decide)
  have image : (g serialBytes.to_slice).to_slice = markerBytes := by
    apply (Slice.eq_iff _ _).mpr
    rw [write_terminal_marker_image_val_eq _ _ _ _ _ _ _ h1 h2 h3 h4]
    exact (Slice.from_val _ _).symm
  unfold write_terminal_state_w24
  nextCall lane
  nextCall pick
  nextCall (try_branch_ok _)
  nextCall page
  nextCall marker
  nextCall ls
  nextCall ps
  nextCall ms
  nextCall lane_account_24_bytes_eq
  simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,lift,bind_ok,len,
    fits 928#usize 0#usize 928#usize 928#usize (by decide) rfl,page_fits,
    nullifier_marker_24_bytes_eq_48,fits 48#usize 0#usize 48#usize 48#usize (by decide) rfl,
    lw,page_call pg rw1 rw2]
  nextCall h1
  nextCall h2
  nextCall h3
  nextCall h4
  rw [image]
  exact mw

open AspisV2Pool.aspis_statement.pool_v1.f5w24_types

private theorem capacity : ROOT_PAGE_24_CAPACITY = .ok 128#usize := by
  unfold ROOT_PAGE_24_CAPACITY ROOT_PAGE_24_CAPACITY_LOG2
  change UScalar.shiftLeft 1#usize 7#u8 = .ok 128#usize
  unfold UScalar.shiftLeft
  have bits : (7#u8).val < UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  rw [ite_eq_left bits]
  congr 1
  apply UScalar.eq_of_val_eq
  change ((1#usize).bv <<< (7#u8).val).toNat = 128
  rw [BitVec.toNat_shiftLeft]
  apply Nat.mod_eq_of_lt
  change 128 < 2 ^ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem select_append (l : PK) (old : Digest) (h : history.RootPageHeaderV1)
    (two : h.filled = 2#u16)
    (encoded : aspis_statement.poseidon24.encode_digest24_canonical next_root = .ok newRoot) :
    terminal_page_write_24 (.SamePage h) l old next_root 2#u64 =
      .ok (.Ok (3#usize,appendRoot,error.PoolV1ProgramError.InvalidAccountType)) := by
  have twice : Usize.wrapping_mul 2#usize 40#usize = 80#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_mul_val_eq]
    exact Nat.mod_eq_of_lt (UScalar.hSize 80#usize)
  have start : Usize.wrapping_add 64#usize 80#usize = 144#usize := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (UScalar.hSize 144#usize)
  have cast : core.convert.num.FromUsizeU16.from 2#u16 = 2#usize := by
    apply UScalar.val_eq_imp
    rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl
  unfold terminal_page_write_24 PAGE_ROOTS_OFFSET ROOT_PAGE_24_HEADER_BYTES
    aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
  simp only [encoded,bind_ok,two,lift,cast,capacity,ite_eq_right (show ¬ 2#usize ≥ 128#usize by decide),
    twice,start]
  have three : U16.wrapping_add 2#u16 1#u16 = 3#u16 := by
    apply UScalar.val_eq_imp
    rw [U16.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (UScalar.hSize 3#u16)
  have data : core.num.U16.to_le_bytes 3#u16 = count := by
    apply (Array.eq_iff _ _).mpr
    unfold core.num.U16.to_le_bytes count
    rw [Array.from_val,Array.make_val]
    rw [BitVec.toLEBytes,ite_eq_left (by decide),BitVec.toLEBytes,
      ite_eq_left (by decide),BitVec.toLEBytes,ite_eq_right (by decide)]
    rfl
  rw [three,data]
  rfl

#print axioms select_append
#print axioms page_fits
#print axioms write_calls
end V2.Compose.Step3
