import AspisDepositPage54
import AspisDepositSettle14

/-! Round 54, part 1d. The post-state of the ExistingSamePage deposit, key by key, computed from its entry images.

`FinalAfter10` (AspisDepositSatisfier10.lean:180) is the world after the deposit's token copy and its three splices. `post_images54` computes it at the
eight entry keys and at every other key from the entry data alone:
* lane (`a 1`): the entry record with its data replaced by the written 768-byte image;
* page (`a 2`): the entry record with its data replaced by `pageNext`, where `pageNext.val` is the list the two splices (root bytes over
  [128,160), then the two filled bytes `3, 0` over [56,58)) make of the entry page; `page_post54` instantiates it with
  `PageImage52` at `PageImage13`'s roots plus the new root (`page_splices54`);
* source and vault (`a 4`, `a 6`): `SourceCopy10`, `VaultCopy10`; master, mint and the other two entry accounts: unchanged entry records;
* any key that is no entry key: the background `rest`.
The hypothesis `chosen` is the branch of `Chosen10` that `whole_relative54` proves; `laneCells` and `pageCells` are the entry data of the lane and page
cells (`cellsEq` of the witness). Nothing is evaluated. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix54
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash52
attribute [local instance] Classical.propDecidable

def PostImages54 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (laneNext : Array U8 768#usize) (pageNext : Array U8 8256#usize)
    (rootBytes : Array U8 32#usize) : Prop :=
  let w3 := FinalAfter10 pool token a cells lamports base rest sourceHead vaultHead laneNext rootBytes
  w3 (a 0).key = InfoCopy10 cells lamports (a 0) ∧
  w3 (a 1).key = PutData10 (InfoCopy10 cells lamports (a 1)) (Array.to_slice laneNext) ∧
  w3 (a 2).key = PutData10 (InfoCopy10 cells lamports (a 2)) (Array.to_slice pageNext) ∧
  w3 (a 3).key = InfoCopy10 cells lamports (a 3) ∧
  w3 (a 4).key = SourceCopy10 token a cells lamports base sourceHead ∧
  w3 (a 5).key = InfoCopy10 cells lamports (a 5) ∧
  w3 (a 6).key = VaultCopy10 token a cells lamports base vaultHead ∧
  w3 (a 7).key = InfoCopy10 cells lamports (a 7) ∧
  ∀ key, (∀ i, (a i).key ≠ key) → w3 key = rest key

theorem splice_other54 (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState) (key : solana_pubkey.Pubkey) (ne : key ≠ a.key) :
    Splice10 a start stop bytes before key = before key := by
  unfold Splice10
  simp [ne]

theorem copy_ext54 (x y : account_write.AccountCopyV1) (ho : x.copied_owner = y.copied_owner)
    (hl : x.copied_lamports = y.copied_lamports) (hd : x.copied_data.deref.val = y.copied_data.deref.val) : x = y := by
  rcases x with ⟨xo,xl,⟨xs⟩⟩
  rcases y with ⟨yo,yl,⟨ys⟩⟩
  simp only at ho hl
  subst ho hl
  have same : xs = ys := (Slice.eq_iff _ _).2 (by simpa [alloc.vec.Vec.deref,alloc.vec.Vec.val] using hd)
  subst same
  rfl

theorem splice_fields54 (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState)
    (fits : ((before a.key).copied_data.deref.val.take start.val ++ bytes.val ++
      (before a.key).copied_data.deref.val.drop stop.val).length ≤ Usize.max) :
    (Splice10 a start stop bytes before a.key).copied_owner = (before a.key).copied_owner ∧
    (Splice10 a start stop bytes before a.key).copied_lamports = (before a.key).copied_lamports ∧
    (Splice10 a start stop bytes before a.key).copied_data.deref.val =
      (before a.key).copied_data.deref.val.take start.val ++ bytes.val ++
        (before a.key).copied_data.deref.val.drop stop.val := by
  unfold Splice10
  rw [if_pos rfl,dif_pos fits]
  simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]

theorem lane_splice54 (a : solana_account_info.AccountInfo) (before : PhysicalAccountState)
    (bytes : Array U8 768#usize) (length : (before a.key).copied_data.deref.val.length = 768) :
    (Splice10 a 0#usize 768#usize (Array.to_slice bytes) before a.key).copied_owner = (before a.key).copied_owner ∧
    (Splice10 a 0#usize 768#usize (Array.to_slice bytes) before a.key).copied_lamports = (before a.key).copied_lamports ∧
    (Splice10 a 0#usize 768#usize (Array.to_slice bytes) before a.key).copied_data.deref.val = bytes.val := by
  have fits : ((before a.key).copied_data.deref.val.take (0#usize).val ++ (Array.to_slice bytes).val ++
      (before a.key).copied_data.deref.val.drop (768#usize).val).length ≤ Usize.max := by
    simp [length,Array.to_slice]
    scalar_tac
  obtain ⟨o,l,d⟩ := splice_fields54 a 0#usize 768#usize (Array.to_slice bytes) before fits
  refine ⟨o,l,?_⟩
  rw [d]
  simp [Array.to_slice,length]

theorem page_splice54 (a : solana_account_info.AccountInfo) (before : PhysicalAccountState) (pre : List U8)
    (hpre : (before a.key).copied_data.deref.val = pre) (length : pre.length = 8256)
    (root : Array U8 32#usize) (filled : Array U8 2#usize) (hfilled : filled.val = [3#u8,0#u8]) :
    let s := Splice10 a 56#usize 58#usize (Array.to_slice filled)
      (Splice10 a 128#usize 160#usize (Array.to_slice root) before)
    (s a.key).copied_owner = (before a.key).copied_owner ∧
    (s a.key).copied_lamports = (before a.key).copied_lamports ∧
    (s a.key).copied_data.deref.val =
      (let p1 := pre.take 128 ++ root.val ++ pre.drop 160
       p1.take 56 ++ [3#u8,0#u8] ++ p1.drop 58) := by
  have rl := root.length_eq
  simp only [UScalar.ofNatCore_val_eq] at rl
  have fits1 : ((before a.key).copied_data.deref.val.take (128#usize).val ++ (Array.to_slice root).val ++
      (before a.key).copied_data.deref.val.drop (160#usize).val).length ≤ Usize.max := by
    rw [hpre]
    simp [length,Array.to_slice,rl]
    scalar_tac
  obtain ⟨o1,l1,d1⟩ := splice_fields54 a 128#usize 160#usize (Array.to_slice root) before fits1
  have len1 : ((Splice10 a 128#usize 160#usize (Array.to_slice root) before a.key).copied_data.deref.val).length = 8256 := by
    rw [d1,hpre]
    simp [length,Array.to_slice,rl]
  have fits2 : ((Splice10 a 128#usize 160#usize (Array.to_slice root) before a.key).copied_data.deref.val.take (56#usize).val ++
      (Array.to_slice filled).val ++
      (Splice10 a 128#usize 160#usize (Array.to_slice root) before a.key).copied_data.deref.val.drop (58#usize).val).length ≤ Usize.max := by
    simp [len1,Array.to_slice,hfilled]
    scalar_tac
  obtain ⟨o2,l2,d2⟩ := splice_fields54 a 56#usize 58#usize (Array.to_slice filled)
    (Splice10 a 128#usize 160#usize (Array.to_slice root) before) fits2
  refine ⟨o2.trans o1,l2.trans l1,?_⟩
  rw [d2,d1,hpre]
  simp [Array.to_slice,hfilled]

theorem post_images54 (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (laneImage laneNext : Array U8 768#usize)
    (pageImage pageNext : Array U8 8256#usize) (rootBytes : Array U8 32#usize)
    (laneCells : cells (a 1).data = Array.to_slice laneImage) (pageCells : cells (a 2).data = Array.to_slice pageImage)
    (chosen : (Chosen10 pool token a laneNext rootBytes).2 = (laneNext,PageAppend12 rootBytes))
    (pageValue : pageNext.val =
      let p1 := pageImage.val.take 128 ++ rootBytes.val ++ pageImage.val.drop 160
      p1.take 56 ++ [3#u8,0#u8] ++ p1.drop 58) :
    PostImages54 pool token a cells lamports base rest sourceHead vaultHead laneNext pageNext rootBytes := by
  have ne : ∀ i j : Fin 8, i ≠ j → (a i).key ≠ (a j).key := fun i j h e => h (unique e)
  have world := entry_world_at10 a unique cells lamports rest
  have filled : (core.num.U16.to_le_bytes (U16.wrapping_add (2#u16) (1#u16))).val = [3#u8,0#u8] := by
    have three : U16.wrapping_add (2#u16) (1#u16) = 3#u16 := by decide
    rw [three]
    simp [core.num.U16.to_le_bytes,BitVec.toLEBytes]
    decide
  have laneLen : (cells (a 1).data).val.length = 768 := by
    rw [laneCells]; simp [Array.to_slice]
  have pageLen : (cells (a 2).data).val.length = 8256 := by
    rw [pageCells]; simp [Array.to_slice]
  have chosen3 : (Chosen10 pool token a laneNext rootBytes).2.2 = PageAppend12 rootBytes := by rw [chosen]
  have chosen2 : (Chosen10 pool token a laneNext rootBytes).2.1 = laneNext := by rw [chosen]
  have cpi : ∀ key, key ≠ (a 4).key → key ≠ (a 6).key →
      CpiAfter10 token a cells lamports base rest sourceHead vaultHead key = EntryWorld10 a cells lamports rest key := by
    intro key h4 h6
    simp [CpiAfter10,CopiesPost10,h4,h6]
  have laneAt : ∀ key, key ≠ (a 1).key →
      LaneAfter10 pool token a cells lamports base rest sourceHead vaultHead laneNext rootBytes key =
        CpiAfter10 token a cells lamports base rest sourceHead vaultHead key := fun key h =>
    splice_other54 _ _ _ _ _ _ h
  have rootAt : ∀ key, key ≠ (a 2).key →
      PageRootAfter10 pool token a cells lamports base rest sourceHead vaultHead laneNext rootBytes key =
        LaneAfter10 pool token a cells lamports base rest sourceHead vaultHead laneNext rootBytes key := fun key h =>
    splice_other54 _ _ _ _ _ _ h
  have finalAt : ∀ key, key ≠ (a 2).key →
      FinalAfter10 pool token a cells lamports base rest sourceHead vaultHead laneNext rootBytes key =
        PageRootAfter10 pool token a cells lamports base rest sourceHead vaultHead laneNext rootBytes key := fun key h =>
    splice_other54 _ _ _ _ _ _ h
  have plain : ∀ key, key ≠ (a 1).key → key ≠ (a 2).key → key ≠ (a 4).key → key ≠ (a 6).key →
      FinalAfter10 pool token a cells lamports base rest sourceHead vaultHead laneNext rootBytes key =
        EntryWorld10 a cells lamports rest key := by
    intro key h1 h2 h4 h6
    rw [finalAt key h2,rootAt key h2,laneAt key h1,cpi key h4 h6]
  have fourAt : FinalAfter10 pool token a cells lamports base rest sourceHead vaultHead laneNext rootBytes (a 4).key =
      SourceCopy10 token a cells lamports base sourceHead := by
    rw [finalAt _ (ne 4 2 (by decide)),rootAt _ (ne 4 2 (by decide)),laneAt _ (ne 4 1 (by decide))]
    simp [CpiAfter10,CopiesPost10]
  have sixAt : FinalAfter10 pool token a cells lamports base rest sourceHead vaultHead laneNext rootBytes (a 6).key =
      VaultCopy10 token a cells lamports base vaultHead := by
    rw [finalAt _ (ne 6 2 (by decide)),rootAt _ (ne 6 2 (by decide)),laneAt _ (ne 6 1 (by decide))]
    simp [CpiAfter10,CopiesPost10,ne 6 4 (by decide)]
  refine ⟨?_,?_,?_,?_,fourAt,?_,sixAt,?_,?_⟩
  · rw [plain _ (ne 1 0 (by decide)).symm (ne 2 0 (by decide)).symm (ne 4 0 (by decide)).symm (ne 6 0 (by decide)).symm,world]
  · -- the lane
    rw [finalAt _ (ne 1 2 (by decide)),rootAt _ (ne 1 2 (by decide))]
    have before : CpiAfter10 token a cells lamports base rest sourceHead vaultHead (a 1).key = InfoCopy10 cells lamports (a 1) := by
      rw [cpi _ (ne 1 4 (by decide)) (ne 1 6 (by decide)),world]
    have length768 : (CpiAfter10 token a cells lamports base rest sourceHead vaultHead (a 1).key).copied_data.deref.val.length = 768 := by
      rw [before]; simpa [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val] using laneLen
    unfold LaneAfter10
    rw [chosen2]
    obtain ⟨o,l,d⟩ := lane_splice54 (a 1) (CpiAfter10 token a cells lamports base rest sourceHead vaultHead) laneNext length768
    apply copy_ext54
    · rw [o,before]; rfl
    · rw [l,before]; rfl
    · rw [d]; simp [PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val,Array.to_slice]
  · -- the page
    have beforePage : LaneAfter10 pool token a cells lamports base rest sourceHead vaultHead laneNext rootBytes (a 2).key =
        InfoCopy10 cells lamports (a 2) := by
      rw [laneAt _ (ne 2 1 (by decide)),cpi _ (ne 2 4 (by decide)) (ne 2 6 (by decide)),world]
    have data0 : (LaneAfter10 pool token a cells lamports base rest sourceHead vaultHead laneNext rootBytes (a 2).key).copied_data.deref.val =
        pageImage.val := by
      rw [beforePage]; simp [InfoCopy10,alloc.vec.Vec.deref,alloc.vec.Vec.val,pageCells,Array.to_slice]
    unfold FinalAfter10 PageRootAfter10
    dsimp only
    rw [chosen3]
    simp only [PageAppend12]
    obtain ⟨o,l,d⟩ := page_splice54 (a 2) (LaneAfter10 pool token a cells lamports base rest sourceHead vaultHead laneNext rootBytes)
      pageImage.val data0 (by simpa using pageImage.length_eq) rootBytes _ filled
    apply copy_ext54
    · rw [o,beforePage]; rfl
    · rw [l,beforePage]; rfl
    · have dataPut : ((PutData10 (InfoCopy10 cells lamports (a 2)) (Array.to_slice pageNext)).copied_data.deref).val = pageNext.val := by
        simp [PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val,Array.to_slice]
      rw [d,dataPut]
      exact pageValue.symm
  · rw [plain _ (ne 1 3 (by decide)).symm (ne 2 3 (by decide)).symm (ne 4 3 (by decide)).symm (ne 6 3 (by decide)).symm,world]
  · rw [plain _ (ne 1 5 (by decide)).symm (ne 2 5 (by decide)).symm (ne 4 5 (by decide)).symm (ne 6 5 (by decide)).symm,world]
  · rw [plain _ (ne 1 7 (by decide)).symm (ne 2 7 (by decide)).symm (ne 4 7 (by decide)).symm (ne 6 7 (by decide)).symm,world]
  · intro key notEntry
    rw [plain key (notEntry 1).symm (notEntry 2).symm (notEntry 4).symm (notEntry 6).symm]
    simp only [EntryWorld10]
    rw [dif_neg (by rintro ⟨i,hi⟩; exact notEntry i hi)]

#print axioms post_images54
end AspisRefine.BorrowFix54
end
