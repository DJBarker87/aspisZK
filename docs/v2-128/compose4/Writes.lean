import compose4.PoolData
import compose4.ReturnLength

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

namespace V2.Compose.Step3
open Pool
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds4.NativePoolHandlers24
open V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample

/-- Choose a state that represents exactly one in-bounds account write. -/
theorem overwrite (s : State) (a : AI) (lo hi : Usize) (b : Slice U8)
    (fits : hi.val ≤ (s a.key).copied_data.val.length)
    (width : lo.val + b.val.length = hi.val) :
    ∃ t, WriteAccountDataEffect24 s t a lo hi b ∧
      (t a.key).copied_data.val.length = (s a.key).copied_data.val.length := by
  let data := spliceBytes (s a.key).copied_data.val lo.val b.val
  have len : data.length = (s a.key).copied_data.val.length :=
    spliceBytes_length (width.le.trans fits)
  let image := alloc.vec.Vec.from data (len.le.trans (s a.key).copied_data.property)
  refine ⟨Function.update s a.key { s a.key with copied_data := image },?_⟩
  unfold WriteAccountDataEffect24
  simp only [Function.update_self,image,alloc.vec.Vec.from_val]
  exact ⟨⟨by omega,fits,by omega,trivial,trivial,rfl,fun _ ne => Function.update_of_ne ne ..⟩,len⟩

private theorem untouched {s t a i j b k} (h : WriteAccountDataEffect24 s t a i j b)
    (ne : k ≠ a.key) : t k = s k := h.2.2.2.2.2.2 k ne

private theorem other {s t pg w k} (h : WriteRootPageEffectLink24 pg w s t)
    (ne : k ≠ pg.key) : t k = s k := by
  cases w with
  | AppendOne _ _ _ =>
    obtain ⟨_,first,second⟩ := h
    exact (untouched second ne).trans (untouched first ne)
  | OneRootPrefix _ | TwoRootPrefix _ => exact untouched h ne

def laneImage : Array U8 928#usize :=
  Array.from (laneHeader.val ++ response.val.drop 40) (by
    rw [List.length_append,List.length_drop,laneHeader.property,response.property]
    rfl)

def count : Array U8 2#usize := Array.make 2#usize [3#u8,0#u8]
def appendRoot := RootPageWrite24.AppendOne 144#usize newRoot count

theorem page_end : Usize.wrapping_add 144#usize 40#usize = 184#usize :=
  by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (UScalar.hSize 184#usize)

/-- On lane 3 the first two page entries already exist. The Pool
writes the next 40 bytes before it increments the two-byte count. -/
theorem append_effect (s : State) (pg : AI)
    (size : (s pg.key).copied_data.val.length = 5184) :
    ∃ t, WriteRootPageEffectLink24 pg appendRoot s t ∧
    (t pg.key).copied_data.val =
      spliceBytes (spliceBytes (s pg.key).copied_data.val 144 newRoot.val) 56 count.val := by
  obtain ⟨u,h,len⟩ := overwrite s pg 144#usize 184#usize newRoot.to_slice
    (by rw [size]; decide) (by rw [Array.val_to_slice,newRoot.property]; rfl)
  obtain ⟨t,j,_⟩ := overwrite u pg 56#usize 58#usize count.to_slice
    (by rw [len,size]; decide) (by rw [Array.val_to_slice,count.property]; rfl)
  refine ⟨t,⟨u,by rw [page_end]; exact h,j⟩,?_⟩
  rw [j.2.2.2.2.2.1,h.2.2.2.2.2.1,Array.val_to_slice,Array.val_to_slice]
  rfl

theorem page_call (pg : AI)
    (root : account_write.write_account_data_v1 pg 144#usize 184#usize newRoot.to_slice = .ok (.Ok ()))
    (filled : account_write.write_account_data_v1 pg 56#usize 58#usize count.to_slice = .ok (.Ok ())) :
    write_root_page_24 pg appendRoot = .ok (.Ok ()) := by
  unfold appendRoot write_root_page_24 aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES
  simp only [page_end, page_filled_offset_eq, lift, bind_ok, root, filled]

/-- The same state works for all decompositions of the selected write.
The index and page plan come from the same translated call. -/
theorem finish {p : PK} {v : Vault} {a : Slice AI} {layout : SpendLayout24}
    {old : Digest} {s : State} {l pg mark : AI} {err : error.PoolV1ProgramError}
    (lane : Slice.index_usize a 2#usize = .ok l)
    (page : Slice.index_usize a 3#usize = .ok pg)
    (marker : Slice.index_usize a layout.marker_index = .ok mark)
    (pick : terminal_page_write_24 layout.page l.key old next_root 2#u64 =
      .ok (.Ok (3#usize,appendRoot,err)))
    (vl : v.key ≠ l.key) (vp : v.key ≠ pg.key) (vm : v.key ≠ mark.key)
    (pl : pg.key ≠ l.key) (ml : mark.key ≠ l.key) (mp : mark.key ≠ pg.key)
    (ls : (s l.key).copied_data.val.length = 928)
    (ps : (s pg.key).copied_data.val.length = 5184)
    (ms : (s mark.key).copied_data.val.length = 48)
    (owner : (s mark.key).copied_owner = p) :
    ∃ t, TerminalWritesAt p v a layout old next_root 2#u64 laneImage serialBytes s t ∧
      t v.key = s v.key ∧ (t l.key).copied_data.val = laneImage.val ∧
      (t pg.key).copied_data.val =
        spliceBytes (spliceBytes (s pg.key).copied_data.val 144 newRoot.val) 56 count.val ∧
      (t mark.key).copied_data.val = markerImage24Bytes serialBytes := by
  obtain ⟨u,h,_⟩ := overwrite s l 0#usize 928#usize laneImage.to_slice
    (by rw [ls]; decide) (by rw [Array.val_to_slice,laneImage.property]; rfl)
  obtain ⟨r,j,bytes⟩ := append_effect u pg (by rw [untouched h pl,ps])
  have msame : r mark.key = s mark.key := (other j mp).trans (untouched h ml)
  let img := Slice.from (markerImage24Bytes serialBytes)
    (by rw [markerImage24Bytes_length]; scalar_tac)
  have im : img.val = markerImage24Bytes serialBytes := Slice.from_val ..
  obtain ⟨t,f,_⟩ := overwrite r mark 0#usize 48#usize img (by rw [msame,ms]; decide)
    (by rw [im,markerImage24Bytes_length]; rfl)
  refine ⟨t,?_,?_,?_,?_,?_⟩
  · rintro l' i plan pg' m' b hl ⟨_,hw⟩ hp hm hb _
    cases Result.ok_injective (lane.symm.trans hl)
    cases core.result.Result.Ok.inj (Result.ok_injective (pick.symm.trans hw))
    cases Result.ok_injective (page.symm.trans hp)
    cases Result.ok_injective (marker.symm.trans hm)
    have eq : b = img := Slice.eq_iff _ _ |>.mpr (hb.trans im.symm)
    exact ⟨vl,vp,vm,u,r,h,j,by rw [msame,owner],by rw [msame,ms],eq.symm ▸ f⟩
  · rw [untouched f vm,other j vp,untouched h vl]
  · rw [untouched f ml.symm,other j pl.symm,h.2.2.2.2.2.1,Array.val_to_slice,
      spliceBytes,laneImage.property,List.drop_eq_nil_of_le (by rw [ls]; decide)]
    simp
  · rw [untouched f mp.symm,bytes,untouched h pl]
  · rw [f.2.2.2.2.2.1,im,spliceBytes,markerImage24Bytes_length,msame,
      List.drop_eq_nil_of_le (by rw [ms]; decide)]
    simp

#print axioms overwrite
#print axioms append_effect
#print axioms page_call
#print axioms finish
end V2.Compose.Step3
