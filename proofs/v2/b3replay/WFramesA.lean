import b3replay.WProof

/-!
# W frame bodies, `frameBytes`, lengths, and `keySig` accessors (rows 0..26)
-/

namespace V2Model.B3Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

def wBody_0 : Bytes := []
def wFrame_0 : Bytes := [0, 160] ++ ([0] ++ le32 0) ++ wBody_0
theorem wPieces_0 : Sequential.pieces wProof withdrawalClaims 0 0 = wBody_0 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 0 0 = slice x 53 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_0 : frameBytes wProof withdrawalClaims 0 = some wFrame_0 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_0 0 0 [0] (by decide) wPieces_0 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 0 = 48 by decide]
    have h1 : slice wProof 48 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans (slice_packed 128 0x6269fd2a84b52cc33fcf6c05f4d927fa5b34f6de6c64b80a62fded7764fb5f4000000200100000000000000000000000000000000000000006c323762d2fbfd1ff96321089bd3d9139f69fcc2aa0016376a61f791c581c62800000000000000023546355349505341 48 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_0 : (wFrame_0).length = 7 := by
  unfold wFrame_0 wBody_0
  simp [le32]
theorem wFrame_sig_0 :
    (wFrame_0)[0]?.getD 0 = 0 ∧ (wFrame_0)[1]?.getD 0 = 160 ∧
    (wFrame_0)[2]?.getD 0 = 0 ∧ (wFrame_0)[3]?.getD 0 = 0 ∧
    (wFrame_0)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_0]; decide)]; rfl

def wBody_1 : Bytes := []
def wFrame_1 : Bytes := [0, 161] ++ ([0] ++ le32 0) ++ wBody_1
theorem wPieces_1 : Sequential.pieces wProof withdrawalClaims 1 0 = wBody_1 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 1 0 = slice x 58 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_1 : frameBytes wProof withdrawalClaims 1 = some wFrame_1 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_1 1 0 [0] (by decide) wPieces_1 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 1 = 53 by decide]
    have h1 : slice wProof 53 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans (slice_packed 128 0x6269fd2a84b52cc33fcf6c05f4d927fa5b34f6de6c64b80a62fded7764fb5f4000000200100000000000000000000000000000000000000006c323762d2fbfd1ff96321089bd3d9139f69fcc2aa0016376a61f791c581c62800000000000000023546355349505341 53 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_1 : (wFrame_1).length = 7 := by
  unfold wFrame_1 wBody_1
  simp [le32]
theorem wFrame_sig_1 :
    (wFrame_1)[0]?.getD 0 = 0 ∧ (wFrame_1)[1]?.getD 0 = 161 ∧
    (wFrame_1)[2]?.getD 0 = 0 ∧ (wFrame_1)[3]?.getD 0 = 0 ∧
    (wFrame_1)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_1]; decide)]; rfl

def wBody_2 : Bytes := []
def wFrame_2 : Bytes := [0, 162] ++ ([0] ++ le32 0) ++ wBody_2
theorem wPieces_2 : Sequential.pieces wProof withdrawalClaims 2 0 = wBody_2 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 2 0 = slice x 63 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_2 : frameBytes wProof withdrawalClaims 2 = some wFrame_2 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_2 2 0 [0] (by decide) wPieces_2 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 2 = 58 by decide]
    have h1 : slice wProof 58 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans (slice_packed 128 0x6269fd2a84b52cc33fcf6c05f4d927fa5b34f6de6c64b80a62fded7764fb5f4000000200100000000000000000000000000000000000000006c323762d2fbfd1ff96321089bd3d9139f69fcc2aa0016376a61f791c581c62800000000000000023546355349505341 58 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_2 : (wFrame_2).length = 7 := by
  unfold wFrame_2 wBody_2
  simp [le32]
theorem wFrame_sig_2 :
    (wFrame_2)[0]?.getD 0 = 0 ∧ (wFrame_2)[1]?.getD 0 = 162 ∧
    (wFrame_2)[2]?.getD 0 = 0 ∧ (wFrame_2)[3]?.getD 0 = 0 ∧
    (wFrame_2)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_2]; decide)]; rfl

def wBody_3 : Bytes := []
def wFrame_3 : Bytes := [0, 163] ++ ([0] ++ le32 0) ++ wBody_3
theorem wPieces_3 : Sequential.pieces wProof withdrawalClaims 3 0 = wBody_3 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 3 0 = slice x 68 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_3 : frameBytes wProof withdrawalClaims 3 = some wFrame_3 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_3 3 0 [0] (by decide) wPieces_3 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 3 = 63 by decide]
    have h1 : slice wProof 63 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans (slice_packed 128 0x6269fd2a84b52cc33fcf6c05f4d927fa5b34f6de6c64b80a62fded7764fb5f4000000200100000000000000000000000000000000000000006c323762d2fbfd1ff96321089bd3d9139f69fcc2aa0016376a61f791c581c62800000000000000023546355349505341 63 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_3 : (wFrame_3).length = 7 := by
  unfold wFrame_3 wBody_3
  simp [le32]
theorem wFrame_sig_3 :
    (wFrame_3)[0]?.getD 0 = 0 ∧ (wFrame_3)[1]?.getD 0 = 163 ∧
    (wFrame_3)[2]?.getD 0 = 0 ∧ (wFrame_3)[3]?.getD 0 = 0 ∧
    (wFrame_3)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_3]; decide)]; rfl

def wBody_4 : Bytes := (Blob.packed 32 0x6269fd2a84b52cc33fcf6c05f4d927fa5b34f6de6c64b80a62fded7764fb5f4).data
def wFrame_4 : Bytes := [0, 164] ++ ([1] ++ le32 32) ++ wBody_4
theorem wPieces_4 : Sequential.pieces wProof withdrawalClaims 4 32 = wBody_4 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 4 32 = slice x 73 32 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_4
  refine (((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans (slice_packed 128 0x6269fd2a84b52cc33fcf6c05f4d927fa5b34f6de6c64b80a62fded7764fb5f4000000200100000000000000000000000000000000000000006c323762d2fbfd1ff96321089bd3d9139f69fcc2aa0016376a61f791c581c62800000000000000023546355349505341 73 32 0x6269fd2a84b52cc33fcf6c05f4d927fa5b34f6de6c64b80a62fded7764fb5f4 (by decide) rfl)))))))))).trans ?_
  rfl
theorem wFrameBytes_4 : frameBytes wProof withdrawalClaims 4 = some wFrame_4 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_4 4 32 [1] (by decide) wPieces_4 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 4 = 68 by decide]
    have h1 : slice wProof 68 5 = (Blob.packed 5 0x2001).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans (slice_packed 128 0x6269fd2a84b52cc33fcf6c05f4d927fa5b34f6de6c64b80a62fded7764fb5f4000000200100000000000000000000000000000000000000006c323762d2fbfd1ff96321089bd3d9139f69fcc2aa0016376a61f791c581c62800000000000000023546355349505341 68 5 0x2001 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([1] ++ le32 32) = (Blob.packed 5 0x2001).data :=
      eq_packed_of_check _ 5 0x2001 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_4; exact Blob.Sized_size _
  · intro h; exact absurd rfl h
theorem wFrame_len_4 : (wFrame_4).length = 39 := by
  unfold wFrame_4 wBody_4
  simp [le32, Blob.Sized_size]
theorem wFrame_sig_4 :
    (wFrame_4)[0]?.getD 0 = 0 ∧ (wFrame_4)[1]?.getD 0 = 164 ∧
    (wFrame_4)[2]?.getD 0 = 1 ∧ (wFrame_4)[3]?.getD 0 = 32 ∧
    (wFrame_4)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_4]; decide)]; rfl

def wBody_5 : Bytes := []
def wFrame_5 : Bytes := [0, 165] ++ ([0] ++ le32 0) ++ wBody_5
theorem wPieces_5 : Sequential.pieces wProof withdrawalClaims 5 0 = wBody_5 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 5 0 = slice x 110 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_5 : frameBytes wProof withdrawalClaims 5 = some wFrame_5 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_5 5 0 [0] (by decide) wPieces_5 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 5 = 105 by decide]
    have h1 : slice wProof 105 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans (slice_packed 128 0x6269fd2a84b52cc33fcf6c05f4d927fa5b34f6de6c64b80a62fded7764fb5f4000000200100000000000000000000000000000000000000006c323762d2fbfd1ff96321089bd3d9139f69fcc2aa0016376a61f791c581c62800000000000000023546355349505341 105 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_5 : (wFrame_5).length = 7 := by
  unfold wFrame_5 wBody_5
  simp [le32]
theorem wFrame_sig_5 :
    (wFrame_5)[0]?.getD 0 = 0 ∧ (wFrame_5)[1]?.getD 0 = 165 ∧
    (wFrame_5)[2]?.getD 0 = 0 ∧ (wFrame_5)[3]?.getD 0 = 0 ∧
    (wFrame_5)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_5]; decide)]; rfl

def wBody_6 : Bytes := []
def wFrame_6 : Bytes := [0, 166] ++ ([0] ++ le32 0) ++ wBody_6
theorem wPieces_6 : Sequential.pieces wProof withdrawalClaims 6 0 = wBody_6 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 6 0 = slice x 115 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_6 : frameBytes wProof withdrawalClaims 6 = some wFrame_6 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_6 6 0 [0] (by decide) wPieces_6 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 6 = 110 by decide]
    have h1 : slice wProof 110 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans (slice_packed 128 0x6269fd2a84b52cc33fcf6c05f4d927fa5b34f6de6c64b80a62fded7764fb5f4000000200100000000000000000000000000000000000000006c323762d2fbfd1ff96321089bd3d9139f69fcc2aa0016376a61f791c581c62800000000000000023546355349505341 110 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_6 : (wFrame_6).length = 7 := by
  unfold wFrame_6 wBody_6
  simp [le32]
theorem wFrame_sig_6 :
    (wFrame_6)[0]?.getD 0 = 0 ∧ (wFrame_6)[1]?.getD 0 = 166 ∧
    (wFrame_6)[2]?.getD 0 = 0 ∧ (wFrame_6)[3]?.getD 0 = 0 ∧
    (wFrame_6)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_6]; decide)]; rfl

def wBody_7 : Bytes := []
def wFrame_7 : Bytes := [0, 167] ++ ([0] ++ le32 0) ++ wBody_7
theorem wPieces_7 : Sequential.pieces wProof withdrawalClaims 7 0 = wBody_7 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 7 0 = slice x 120 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_7 : frameBytes wProof withdrawalClaims 7 = some wFrame_7 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_7 7 0 [0] (by decide) wPieces_7 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 7 = 115 by decide]
    have h1 : slice wProof 115 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans (slice_packed 128 0x6269fd2a84b52cc33fcf6c05f4d927fa5b34f6de6c64b80a62fded7764fb5f4000000200100000000000000000000000000000000000000006c323762d2fbfd1ff96321089bd3d9139f69fcc2aa0016376a61f791c581c62800000000000000023546355349505341 115 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_7 : (wFrame_7).length = 7 := by
  unfold wFrame_7 wBody_7
  simp [le32]
theorem wFrame_sig_7 :
    (wFrame_7)[0]?.getD 0 = 0 ∧ (wFrame_7)[1]?.getD 0 = 167 ∧
    (wFrame_7)[2]?.getD 0 = 0 ∧ (wFrame_7)[3]?.getD 0 = 0 ∧
    (wFrame_7)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_7]; decide)]; rfl

def wBody_8 : Bytes := []
def wFrame_8 : Bytes := [0, 168] ++ ([0] ++ le32 0) ++ wBody_8
theorem wPieces_8 : Sequential.pieces wProof withdrawalClaims 8 0 = wBody_8 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 8 0 = slice x 125 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_8 : frameBytes wProof withdrawalClaims 8 = some wFrame_8 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_8 8 0 [0] (by decide) wPieces_8 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 8 = 120 by decide]
    have h1 : slice wProof 120 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans (slice_packed 128 0x6269fd2a84b52cc33fcf6c05f4d927fa5b34f6de6c64b80a62fded7764fb5f4000000200100000000000000000000000000000000000000006c323762d2fbfd1ff96321089bd3d9139f69fcc2aa0016376a61f791c581c62800000000000000023546355349505341 120 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_8 : (wFrame_8).length = 7 := by
  unfold wFrame_8 wBody_8
  simp [le32]
theorem wFrame_sig_8 :
    (wFrame_8)[0]?.getD 0 = 0 ∧ (wFrame_8)[1]?.getD 0 = 168 ∧
    (wFrame_8)[2]?.getD 0 = 0 ∧ (wFrame_8)[3]?.getD 0 = 0 ∧
    (wFrame_8)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_8]; decide)]; rfl

def wBody_9 : Bytes := []
def wFrame_9 : Bytes := [0, 169] ++ ([0] ++ le32 0) ++ wBody_9
theorem wPieces_9 : Sequential.pieces wProof withdrawalClaims 9 0 = wBody_9 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 9 0 = slice x 130 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_9 : frameBytes wProof withdrawalClaims 9 = some wFrame_9 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_9 9 0 [0] (by decide) wPieces_9 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 9 = 125 by decide]
    have h1 : slice wProof 125 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_split_eq _ _ 125 5 3 2 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x6269fd2a84b52cc33fcf6c05f4d927fa5b34f6de6c64b80a62fded7764fb5f4000000200100000000000000000000000000000000000000006c323762d2fbfd1ff96321089bd3d9139f69fcc2aa0016376a61f791c581c62800000000000000023546355349505341 125 3 0x0 (by decide) rfl) ((slice_cat_left _ _ 0 2 (by decide)).trans (slice_packed 128 0x83be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe0000021c02760146831fa658e017289b7c54c4ce0246e6685700000014020000000000000000000000000000000000000000000000000000000000000000 0 2 0x0 (by decide) rfl)))))))))))).trans ?_
      refine (packed_append_k (m := 3) (n := 2) (k := 5) (x := 0x0) (y := 0x0) (z := 0x0) rfl rfl).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_9 : (wFrame_9).length = 7 := by
  unfold wFrame_9 wBody_9
  simp [le32]
theorem wFrame_sig_9 :
    (wFrame_9)[0]?.getD 0 = 0 ∧ (wFrame_9)[1]?.getD 0 = 169 ∧
    (wFrame_9)[2]?.getD 0 = 0 ∧ (wFrame_9)[3]?.getD 0 = 0 ∧
    (wFrame_9)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_9]; decide)]; rfl

def wBody_10 : Bytes := []
def wFrame_10 : Bytes := [0, 170] ++ ([0] ++ le32 0) ++ wBody_10
theorem wPieces_10 : Sequential.pieces wProof withdrawalClaims 10 0 = wBody_10 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 10 0 = slice x 135 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_10 : frameBytes wProof withdrawalClaims 10 = some wFrame_10 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_10 10 0 [0] (by decide) wPieces_10 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 10 = 130 by decide]
    have h1 : slice wProof 130 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_right_eq _ _ 130 5 2 (by decide) (by decide)).trans ((slice_cat_left _ _ 2 5 (by decide)).trans (slice_packed 128 0x83be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe0000021c02760146831fa658e017289b7c54c4ce0246e6685700000014020000000000000000000000000000000000000000000000000000000000000000 2 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_10 : (wFrame_10).length = 7 := by
  unfold wFrame_10 wBody_10
  simp [le32]
theorem wFrame_sig_10 :
    (wFrame_10)[0]?.getD 0 = 0 ∧ (wFrame_10)[1]?.getD 0 = 170 ∧
    (wFrame_10)[2]?.getD 0 = 0 ∧ (wFrame_10)[3]?.getD 0 = 0 ∧
    (wFrame_10)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_10]; decide)]; rfl

def wBody_11 : Bytes := []
def wFrame_11 : Bytes := [0, 171] ++ ([0] ++ le32 0) ++ wBody_11
theorem wPieces_11 : Sequential.pieces wProof withdrawalClaims 11 0 = wBody_11 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 11 0 = slice x 140 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_11 : frameBytes wProof withdrawalClaims 11 = some wFrame_11 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_11 11 0 [0] (by decide) wPieces_11 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 11 = 135 by decide]
    have h1 : slice wProof 135 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_right_eq _ _ 135 5 7 (by decide) (by decide)).trans ((slice_cat_left _ _ 7 5 (by decide)).trans (slice_packed 128 0x83be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe0000021c02760146831fa658e017289b7c54c4ce0246e6685700000014020000000000000000000000000000000000000000000000000000000000000000 7 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_11 : (wFrame_11).length = 7 := by
  unfold wFrame_11 wBody_11
  simp [le32]
theorem wFrame_sig_11 :
    (wFrame_11)[0]?.getD 0 = 0 ∧ (wFrame_11)[1]?.getD 0 = 171 ∧
    (wFrame_11)[2]?.getD 0 = 0 ∧ (wFrame_11)[3]?.getD 0 = 0 ∧
    (wFrame_11)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_11]; decide)]; rfl

def wBody_12 : Bytes := []
def wFrame_12 : Bytes := [0, 172] ++ ([0] ++ le32 0) ++ wBody_12
theorem wPieces_12 : Sequential.pieces wProof withdrawalClaims 12 0 = wBody_12 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 12 0 = slice x 145 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_12 : frameBytes wProof withdrawalClaims 12 = some wFrame_12 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_12 12 0 [0] (by decide) wPieces_12 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 12 = 140 by decide]
    have h1 : slice wProof 140 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_right_eq _ _ 140 5 12 (by decide) (by decide)).trans ((slice_cat_left _ _ 12 5 (by decide)).trans (slice_packed 128 0x83be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe0000021c02760146831fa658e017289b7c54c4ce0246e6685700000014020000000000000000000000000000000000000000000000000000000000000000 12 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_12 : (wFrame_12).length = 7 := by
  unfold wFrame_12 wBody_12
  simp [le32]
theorem wFrame_sig_12 :
    (wFrame_12)[0]?.getD 0 = 0 ∧ (wFrame_12)[1]?.getD 0 = 172 ∧
    (wFrame_12)[2]?.getD 0 = 0 ∧ (wFrame_12)[3]?.getD 0 = 0 ∧
    (wFrame_12)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_12]; decide)]; rfl

def wBody_13 : Bytes := []
def wFrame_13 : Bytes := [0, 173] ++ ([0] ++ le32 0) ++ wBody_13
theorem wPieces_13 : Sequential.pieces wProof withdrawalClaims 13 0 = wBody_13 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 13 0 = slice x 150 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_13 : frameBytes wProof withdrawalClaims 13 = some wFrame_13 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_13 13 0 [0] (by decide) wPieces_13 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 13 = 145 by decide]
    have h1 : slice wProof 145 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_right_eq _ _ 145 5 17 (by decide) (by decide)).trans ((slice_cat_left _ _ 17 5 (by decide)).trans (slice_packed 128 0x83be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe0000021c02760146831fa658e017289b7c54c4ce0246e6685700000014020000000000000000000000000000000000000000000000000000000000000000 17 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_13 : (wFrame_13).length = 7 := by
  unfold wFrame_13 wBody_13
  simp [le32]
theorem wFrame_sig_13 :
    (wFrame_13)[0]?.getD 0 = 0 ∧ (wFrame_13)[1]?.getD 0 = 173 ∧
    (wFrame_13)[2]?.getD 0 = 0 ∧ (wFrame_13)[3]?.getD 0 = 0 ∧
    (wFrame_13)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_13]; decide)]; rfl

def wBody_14 : Bytes := []
def wFrame_14 : Bytes := [0, 174] ++ ([0] ++ le32 0) ++ wBody_14
theorem wPieces_14 : Sequential.pieces wProof withdrawalClaims 14 0 = wBody_14 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 14 0 = slice x 155 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_14 : frameBytes wProof withdrawalClaims 14 = some wFrame_14 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_14 14 0 [0] (by decide) wPieces_14 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 14 = 150 by decide]
    have h1 : slice wProof 150 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_right_eq _ _ 150 5 22 (by decide) (by decide)).trans ((slice_cat_left _ _ 22 5 (by decide)).trans (slice_packed 128 0x83be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe0000021c02760146831fa658e017289b7c54c4ce0246e6685700000014020000000000000000000000000000000000000000000000000000000000000000 22 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_14 : (wFrame_14).length = 7 := by
  unfold wFrame_14 wBody_14
  simp [le32]
theorem wFrame_sig_14 :
    (wFrame_14)[0]?.getD 0 = 0 ∧ (wFrame_14)[1]?.getD 0 = 174 ∧
    (wFrame_14)[2]?.getD 0 = 0 ∧ (wFrame_14)[3]?.getD 0 = 0 ∧
    (wFrame_14)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_14]; decide)]; rfl

def wBody_15 : Bytes := []
def wFrame_15 : Bytes := [0, 175] ++ ([0] ++ le32 0) ++ wBody_15
theorem wPieces_15 : Sequential.pieces wProof withdrawalClaims 15 0 = wBody_15 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 15 0 = slice x 160 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem wFrameBytes_15 : frameBytes wProof withdrawalClaims 15 = some wFrame_15 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_15 15 0 [0] (by decide) wPieces_15 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 15 = 155 by decide]
    have h1 : slice wProof 155 5 = (Blob.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_right_eq _ _ 155 5 27 (by decide) (by decide)).trans ((slice_cat_left _ _ 27 5 (by decide)).trans (slice_packed 128 0x83be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe0000021c02760146831fa658e017289b7c54c4ce0246e6685700000014020000000000000000000000000000000000000000000000000000000000000000 27 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem wFrame_len_15 : (wFrame_15).length = 7 := by
  unfold wFrame_15 wBody_15
  simp [le32]
theorem wFrame_sig_15 :
    (wFrame_15)[0]?.getD 0 = 0 ∧ (wFrame_15)[1]?.getD 0 = 175 ∧
    (wFrame_15)[2]?.getD 0 = 0 ∧ (wFrame_15)[3]?.getD 0 = 0 ∧
    (wFrame_15)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_15]; decide)]; rfl

def wBody_16 : Bytes := (Blob.packed 20 0x760146831fa658e017289b7c54c4ce0246e66857).data
def wFrame_16 : Bytes := [0, 176] ++ ([2] ++ le32 20) ++ wBody_16
theorem wPieces_16 : Sequential.pieces wProof withdrawalClaims 16 20 = wBody_16 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 16 20 = slice x 165 20 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_16
  refine (((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_right_eq _ _ 165 20 37 (by decide) (by decide)).trans ((slice_cat_left _ _ 37 20 (by decide)).trans (slice_packed 128 0x83be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe0000021c02760146831fa658e017289b7c54c4ce0246e6685700000014020000000000000000000000000000000000000000000000000000000000000000 37 20 0x760146831fa658e017289b7c54c4ce0246e66857 (by decide) rfl))))))))))).trans ?_
  rfl
theorem wFrameBytes_16 : frameBytes wProof withdrawalClaims 16 = some wFrame_16 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_16 16 20 [2] (by decide) wPieces_16 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 16 = 160 by decide]
    have h1 : slice wProof 160 5 = (Blob.packed 5 0x1402).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_right_eq _ _ 160 5 32 (by decide) (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans (slice_packed 128 0x83be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe0000021c02760146831fa658e017289b7c54c4ce0246e6685700000014020000000000000000000000000000000000000000000000000000000000000000 32 5 0x1402 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 20) = (Blob.packed 5 0x1402).data :=
      eq_packed_of_check _ 5 0x1402 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_16; exact Blob.Sized_size _
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_16; exact (wordsOK_packed 5 0x760146831fa658e017289b7c54c4ce0246e66857 (by decide))
theorem wFrame_len_16 : (wFrame_16).length = 27 := by
  unfold wFrame_16 wBody_16
  simp [le32, Blob.Sized_size]
theorem wFrame_sig_16 :
    (wFrame_16)[0]?.getD 0 = 0 ∧ (wFrame_16)[1]?.getD 0 = 176 ∧
    (wFrame_16)[2]?.getD 0 = 2 ∧ (wFrame_16)[3]?.getD 0 = 20 ∧
    (wFrame_16)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_16]; decide)]; rfl

def wBody_17 : Bytes := ((Blob.packed 128 0x48d97b5269ffc34c16687bfa239afce208e66f123200f7f44616c76a7873e38a2295d5ac7f0f918059336fde687cce9c3d5af8437143f3d15701fa967eb883be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe).data ++ ((Blob.packed 128 0x363f94a4160bf9d77c93ac66257c337e7e716bb9248492e11a757e3e237014a477630c09319e96c871c386ad554b92e17240df3d2ae1886f4f55adbc09a47eda36a2954f01f285347241b45407e2807041c93e2d2dc761ca3949e0877f48687d240566aa7259ad497d62254332032bd818bab99e31cb3a185855f9b50362a511).data ++ ((Blob.packed 128 0x63d5d9fd6f455a3868974f7768430b596563629f26daaaa25a0e83811c25acf112632a302650c6784d324fe273abf6033dd9063f67e44b891776e5c03ffafa4042115046774e6e283aab73d71494a89f67a258626eeb0a3f345caccb6c71a3dd4adc4b6330c44d81719c471c08d598c25f7893fe571100127d940908248f38d7).data ++ ((Blob.packed 128 0x2c08730a31d3aa972fdefad3036ee82b3c24f96f5cef5dc235dfec7c6f1f69bf13137d4b2a77b996138474275a6eec6a10c8ade812c58d51139e7334715d610c53397f4144d431bd06822e03696b318624e16bef3514a38c059b0f654d4816060e0b3aa11cf660a90667b6822b92f62e4eb5b22a33882b194b8f84cf4efdb94e).data ++ (Blob.packed 28 0x73a8684f654ebaa561d10cf224a9cf6a090021817b23fc5b59f9c342).data))))
def wFrame_17 : Bytes := [0, 177] ++ ([2] ++ le32 540) ++ wBody_17
theorem wPieces_17 : Sequential.pieces wProof withdrawalClaims 17 540 = wBody_17 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 17 540 = slice x 190 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_17
  refine (((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_split_eq _ _ 190 540 194 346 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 190 194 62 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 62 194 66 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x83be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe0000021c02760146831fa658e017289b7c54c4ce0246e6685700000014020000000000000000000000000000000000000000000000000000000000000000 62 66 0x83be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe (by decide) rfl) (slice_packed 128 0x7eda36a2954f01f285347241b45407e2807041c93e2d2dc761ca3949e0877f48687d240566aa7259ad497d62254332032bd818bab99e31cb3a185855f9b50362a51148d97b5269ffc34c16687bfa239afce208e66f123200f7f44616c76a7873e38a2295d5ac7f0f918059336fde687cce9c3d5af8437143f3d15701fa967eb8 0 128 0x7eda36a2954f01f285347241b45407e2807041c93e2d2dc761ca3949e0877f48687d240566aa7259ad497d62254332032bd818bab99e31cb3a185855f9b50362a51148d97b5269ffc34c16687bfa239afce208e66f123200f7f44616c76a7873e38a2295d5ac7f0f918059336fde687cce9c3d5af8437143f3d15701fa967eb8 (by decide) rfl)))) ((slice_cat_split_eq _ _ 0 346 256 90 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xfa4042115046774e6e283aab73d71494a89f67a258626eeb0a3f345caccb6c71a3dd4adc4b6330c44d81719c471c08d598c25f7893fe571100127d940908248f38d7363f94a4160bf9d77c93ac66257c337e7e716bb9248492e11a757e3e237014a477630c09319e96c871c386ad554b92e17240df3d2ae1886f4f55adbc09a4 0 128 0xfa4042115046774e6e283aab73d71494a89f67a258626eeb0a3f345caccb6c71a3dd4adc4b6330c44d81719c471c08d598c25f7893fe571100127d940908248f38d7363f94a4160bf9d77c93ac66257c337e7e716bb9248492e11a757e3e237014a477630c09319e96c871c386ad554b92e17240df3d2ae1886f4f55adbc09a4 (by decide) rfl) (slice_packed 128 0x610c53397f4144d431bd06822e03696b318624e16bef3514a38c059b0f654d4816060e0b3aa11cf660a90667b6822b92f62e4eb5b22a33882b194b8f84cf4efdb94e63d5d9fd6f455a3868974f7768430b596563629f26daaaa25a0e83811c25acf112632a302650c6784d324fe273abf6033dd9063f67e44b891776e5c03ffa 0 128 0x610c53397f4144d431bd06822e03696b318624e16bef3514a38c059b0f654d4816060e0b3aa11cf660a90667b6822b92f62e4eb5b22a33882b194b8f84cf4efdb94e63d5d9fd6f455a3868974f7768430b596563629f26daaaa25a0e83811c25acf112632a302650c6784d324fe273abf6033dd9063f67e44b891776e5c03ffa (by decide) rfl))) ((slice_cat_left _ _ 0 90 (by decide)).trans (slice_packed 128 0xff7dfbfc445d5d727375f8b3eb3b1981057ae31cd0389fbc815c0009d46b263f810000021c0273a8684f654ebaa561d10cf224a9cf6a090021817b23fc5b59f9c3422c08730a31d3aa972fdefad3036ee82b3c24f96f5cef5dc235dfec7c6f1f69bf13137d4b2a77b996138474275a6eec6a10c8ade812c58d51139e7334715d 0 90 0x73a8684f654ebaa561d10cf224a9cf6a090021817b23fc5b59f9c3422c08730a31d3aa972fdefad3036ee82b3c24f96f5cef5dc235dfec7c6f1f69bf13137d4b2a77b996138474275a6eec6a10c8ade812c58d51139e7334715d (by decide) rfl))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 62) (n := 66) (k := 128) (x := 0x7eda36a2954f01f285347241b45407e2807041c93e2d2dc761ca3949e0877f48687d240566aa7259ad497d62254332032bd818bab99e31cb3a185855f9b50362a51148d97b5269ffc34c16687bfa239afce208e66f123200f7f44616c76a7873e38a2295d5ac7f0f918059336fde687cce9c3d5af8437143f3d15701fa967eb8) (lo := 0x48d97b5269ffc34c16687bfa239afce208e66f123200f7f44616c76a7873e38a2295d5ac7f0f918059336fde687cce9c3d5af8437143f3d15701fa967eb8) (hi := 0x7eda36a2954f01f285347241b45407e2807041c93e2d2dc761ca3949e0877f48687d240566aa7259ad497d62254332032bd818bab99e31cb3a185855f9b50362a511) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0x83be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe) (y := 0x48d97b5269ffc34c16687bfa239afce208e66f123200f7f44616c76a7873e38a2295d5ac7f0f918059336fde687cce9c3d5af8437143f3d15701fa967eb8) (z := 0x48d97b5269ffc34c16687bfa239afce208e66f123200f7f44616c76a7873e38a2295d5ac7f0f918059336fde687cce9c3d5af8437143f3d15701fa967eb883be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 62) (n := 66) (k := 128) (x := 0xfa4042115046774e6e283aab73d71494a89f67a258626eeb0a3f345caccb6c71a3dd4adc4b6330c44d81719c471c08d598c25f7893fe571100127d940908248f38d7363f94a4160bf9d77c93ac66257c337e7e716bb9248492e11a757e3e237014a477630c09319e96c871c386ad554b92e17240df3d2ae1886f4f55adbc09a4) (lo := 0x363f94a4160bf9d77c93ac66257c337e7e716bb9248492e11a757e3e237014a477630c09319e96c871c386ad554b92e17240df3d2ae1886f4f55adbc09a4) (hi := 0xfa4042115046774e6e283aab73d71494a89f67a258626eeb0a3f345caccb6c71a3dd4adc4b6330c44d81719c471c08d598c25f7893fe571100127d940908248f38d7) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0x7eda36a2954f01f285347241b45407e2807041c93e2d2dc761ca3949e0877f48687d240566aa7259ad497d62254332032bd818bab99e31cb3a185855f9b50362a511) (y := 0x363f94a4160bf9d77c93ac66257c337e7e716bb9248492e11a757e3e237014a477630c09319e96c871c386ad554b92e17240df3d2ae1886f4f55adbc09a4) (z := 0x363f94a4160bf9d77c93ac66257c337e7e716bb9248492e11a757e3e237014a477630c09319e96c871c386ad554b92e17240df3d2ae1886f4f55adbc09a47eda36a2954f01f285347241b45407e2807041c93e2d2dc761ca3949e0877f48687d240566aa7259ad497d62254332032bd818bab99e31cb3a185855f9b50362a511) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 62) (n := 66) (k := 128) (x := 0x610c53397f4144d431bd06822e03696b318624e16bef3514a38c059b0f654d4816060e0b3aa11cf660a90667b6822b92f62e4eb5b22a33882b194b8f84cf4efdb94e63d5d9fd6f455a3868974f7768430b596563629f26daaaa25a0e83811c25acf112632a302650c6784d324fe273abf6033dd9063f67e44b891776e5c03ffa) (lo := 0x63d5d9fd6f455a3868974f7768430b596563629f26daaaa25a0e83811c25acf112632a302650c6784d324fe273abf6033dd9063f67e44b891776e5c03ffa) (hi := 0x610c53397f4144d431bd06822e03696b318624e16bef3514a38c059b0f654d4816060e0b3aa11cf660a90667b6822b92f62e4eb5b22a33882b194b8f84cf4efdb94e) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0xfa4042115046774e6e283aab73d71494a89f67a258626eeb0a3f345caccb6c71a3dd4adc4b6330c44d81719c471c08d598c25f7893fe571100127d940908248f38d7) (y := 0x63d5d9fd6f455a3868974f7768430b596563629f26daaaa25a0e83811c25acf112632a302650c6784d324fe273abf6033dd9063f67e44b891776e5c03ffa) (z := 0x63d5d9fd6f455a3868974f7768430b596563629f26daaaa25a0e83811c25acf112632a302650c6784d324fe273abf6033dd9063f67e44b891776e5c03ffafa4042115046774e6e283aab73d71494a89f67a258626eeb0a3f345caccb6c71a3dd4adc4b6330c44d81719c471c08d598c25f7893fe571100127d940908248f38d7) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 62) (n := 28) (k := 90) (x := 0x73a8684f654ebaa561d10cf224a9cf6a090021817b23fc5b59f9c3422c08730a31d3aa972fdefad3036ee82b3c24f96f5cef5dc235dfec7c6f1f69bf13137d4b2a77b996138474275a6eec6a10c8ade812c58d51139e7334715d) (lo := 0x2c08730a31d3aa972fdefad3036ee82b3c24f96f5cef5dc235dfec7c6f1f69bf13137d4b2a77b996138474275a6eec6a10c8ade812c58d51139e7334715d) (hi := 0x73a8684f654ebaa561d10cf224a9cf6a090021817b23fc5b59f9c342) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0x610c53397f4144d431bd06822e03696b318624e16bef3514a38c059b0f654d4816060e0b3aa11cf660a90667b6822b92f62e4eb5b22a33882b194b8f84cf4efdb94e) (y := 0x2c08730a31d3aa972fdefad3036ee82b3c24f96f5cef5dc235dfec7c6f1f69bf13137d4b2a77b996138474275a6eec6a10c8ade812c58d51139e7334715d) (z := 0x2c08730a31d3aa972fdefad3036ee82b3c24f96f5cef5dc235dfec7c6f1f69bf13137d4b2a77b996138474275a6eec6a10c8ade812c58d51139e7334715d610c53397f4144d431bd06822e03696b318624e16bef3514a38c059b0f654d4816060e0b3aa11cf660a90667b6822b92f62e4eb5b22a33882b194b8f84cf4efdb94e) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_17 : frameBytes wProof withdrawalClaims 17 = some wFrame_17 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_17 17 540 [2] (by decide) wPieces_17 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 17 = 185 by decide]
    have h1 : slice wProof 185 5 = (Blob.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_right_eq _ _ 185 5 57 (by decide) (by decide)).trans ((slice_cat_left _ _ 57 5 (by decide)).trans (slice_packed 128 0x83be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe0000021c02760146831fa658e017289b7c54c4ce0246e6685700000014020000000000000000000000000000000000000000000000000000000000000000 57 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_17; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_17; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x48d97b5269ffc34c16687bfa239afce208e66f123200f7f44616c76a7873e38a2295d5ac7f0f918059336fde687cce9c3d5af8437143f3d15701fa967eb883be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x363f94a4160bf9d77c93ac66257c337e7e716bb9248492e11a757e3e237014a477630c09319e96c871c386ad554b92e17240df3d2ae1886f4f55adbc09a47eda36a2954f01f285347241b45407e2807041c93e2d2dc761ca3949e0877f48687d240566aa7259ad497d62254332032bd818bab99e31cb3a185855f9b50362a511 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x63d5d9fd6f455a3868974f7768430b596563629f26daaaa25a0e83811c25acf112632a302650c6784d324fe273abf6033dd9063f67e44b891776e5c03ffafa4042115046774e6e283aab73d71494a89f67a258626eeb0a3f345caccb6c71a3dd4adc4b6330c44d81719c471c08d598c25f7893fe571100127d940908248f38d7 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x2c08730a31d3aa972fdefad3036ee82b3c24f96f5cef5dc235dfec7c6f1f69bf13137d4b2a77b996138474275a6eec6a10c8ade812c58d51139e7334715d610c53397f4144d431bd06822e03696b318624e16bef3514a38c059b0f654d4816060e0b3aa11cf660a90667b6822b92f62e4eb5b22a33882b194b8f84cf4efdb94e (by decide)) (wordsOK_packed 7 0x73a8684f654ebaa561d10cf224a9cf6a090021817b23fc5b59f9c342 (by decide))))))
theorem wFrame_len_17 : (wFrame_17).length = 547 := by
  unfold wFrame_17 wBody_17
  simp [le32, Blob.Sized_size]
theorem wFrame_sig_17 :
    (wFrame_17)[0]?.getD 0 = 0 ∧ (wFrame_17)[1]?.getD 0 = 177 ∧
    (wFrame_17)[2]?.getD 0 = 2 ∧ (wFrame_17)[3]?.getD 0 = 28 ∧
    (wFrame_17)[56]?.getD 0 = 65 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_17 wBody_17
  have hpre : ([0, 177] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x48d97b5269ffc34c16687bfa239afce208e66f123200f7f44616c76a7873e38a2295d5ac7f0f918059336fde687cce9c3d5af8437143f3d15701fa967eb883be5f3d59856a95bb2f6df6e548766141f4454e942a6d68c5cc25f7f0670128569147b628e84ac3d4b666e41f6f304e94c96170058431b7c48b0d51613d07bc56fe 49]; decide

def wBody_18 : Bytes := ((Blob.packed 128 0x51356f990839cf4317a368cd722bb5c02fcf65771ad7e49a5520aa4a5bdcd66844a54f660cc8f21513da147b189b0d1b5e4b1d7920402af023ff64231665eafb384cddf03213b42056a3d2cb3c42c35d26a33b0f483bbd177822e5fc0f8e1cff7dfbfc445d5d727375f8b3eb3b1981057ae31cd0389fbc815c0009d46b263f81).data ++ ((Blob.packed 128 0xee150ec46e006ac609db87e4cfaeb6d7dd31cc568b3fc9154a0d26e27410404198c15c20f739c244c16f2917054d9984dc3fcad7f7935055707e5f30f85953b171487851d9fd1724c382c8769a077f675be0df962babdb3106ca8c70a2ee8775fd1ac0060425d3a5107e46a4fe6645d36d4fdf00f27d5fa309e93bb12614c41).data ++ ((Blob.packed 128 0x3694d5027d06f5393c744e553788e639422fc4910b8cccae78b3d1d531c7c9d56daa64400d3fd81a773ff42450402e5308eb51d0432c5ead3a0a56de26a1b4332d71000470c63e4a5d736dc73902abc970432709232d89d5523eba887b7266bd4aaef7c47228535c0c293bc7792e86b546cd2af76f13074511b30a905cb14b56).data ++ ((Blob.packed 128 0x79eb56b95dd931cf74bac65f02ec4efa2e5e859e732f13bc3f184b975270482a17c6ef1a0034206b773c4b4f78c075c2687cd5b40d18b9bd1d2f628b40e7ac174abfed502123009f220c8693516cd4ca2f594c24351647d943ddd6795bb35c20074b9675054c749953d4532c676c0a6442ce8f9b2394f25a54bd316e6698d7be).data ++ (Blob.packed 28 0x2eac086e2e8b812c48ad67a17e127d15546f367634bf30d62c670805).data))))
def wFrame_18 : Bytes := [0, 178] ++ ([2] ++ le32 540) ++ wBody_18
theorem wPieces_18 : Sequential.pieces wProof withdrawalClaims 18 540 = wBody_18 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 18 540 = slice x 735 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_18
  refine (((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_split_eq _ _ 735 540 161 379 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 735 161 351 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 351 161 95 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 95 161 33 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xff7dfbfc445d5d727375f8b3eb3b1981057ae31cd0389fbc815c0009d46b263f810000021c0273a8684f654ebaa561d10cf224a9cf6a090021817b23fc5b59f9c3422c08730a31d3aa972fdefad3036ee82b3c24f96f5cef5dc235dfec7c6f1f69bf13137d4b2a77b996138474275a6eec6a10c8ade812c58d51139e7334715d 95 33 0xff7dfbfc445d5d727375f8b3eb3b1981057ae31cd0389fbc815c0009d46b263f81 (by decide) rfl) (slice_packed 128 0x775fd1ac0060425d3a5107e46a4fe6645d36d4fdf00f27d5fa309e93bb12614c4151356f990839cf4317a368cd722bb5c02fcf65771ad7e49a5520aa4a5bdcd66844a54f660cc8f21513da147b189b0d1b5e4b1d7920402af023ff64231665eafb384cddf03213b42056a3d2cb3c42c35d26a33b0f483bbd177822e5fc0f8e1c 0 128 0x775fd1ac0060425d3a5107e46a4fe6645d36d4fdf00f27d5fa309e93bb12614c4151356f990839cf4317a368cd722bb5c02fcf65771ad7e49a5520aa4a5bdcd66844a54f660cc8f21513da147b189b0d1b5e4b1d7920402af023ff64231665eafb384cddf03213b42056a3d2cb3c42c35d26a33b0f483bbd177822e5fc0f8e1c (by decide) rfl))))) ((slice_cat_left _ _ 0 379 (by decide)).trans ((slice_cat_split_eq _ _ 0 379 256 123 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xbd4aaef7c47228535c0c293bc7792e86b546cd2af76f13074511b30a905cb14b560ee150ec46e006ac609db87e4cfaeb6d7dd31cc568b3fc9154a0d26e27410404198c15c20f739c244c16f2917054d9984dc3fcad7f7935055707e5f30f85953b171487851d9fd1724c382c8769a077f675be0df962babdb3106ca8c70a2ee8 0 128 0xbd4aaef7c47228535c0c293bc7792e86b546cd2af76f13074511b30a905cb14b560ee150ec46e006ac609db87e4cfaeb6d7dd31cc568b3fc9154a0d26e27410404198c15c20f739c244c16f2917054d9984dc3fcad7f7935055707e5f30f85953b171487851d9fd1724c382c8769a077f675be0df962babdb3106ca8c70a2ee8 (by decide) rfl) (slice_packed 128 0x20074b9675054c749953d4532c676c0a6442ce8f9b2394f25a54bd316e6698d7be3694d5027d06f5393c744e553788e639422fc4910b8cccae78b3d1d531c7c9d56daa64400d3fd81a773ff42450402e5308eb51d0432c5ead3a0a56de26a1b4332d71000470c63e4a5d736dc73902abc970432709232d89d5523eba887b7266 0 128 0x20074b9675054c749953d4532c676c0a6442ce8f9b2394f25a54bd316e6698d7be3694d5027d06f5393c744e553788e639422fc4910b8cccae78b3d1d531c7c9d56daa64400d3fd81a773ff42450402e5308eb51d0432c5ead3a0a56de26a1b4332d71000470c63e4a5d736dc73902abc970432709232d89d5523eba887b7266 (by decide) rfl))) ((slice_cat_left _ _ 0 123 (by decide)).trans (slice_packed 128 0x21c022eac086e2e8b812c48ad67a17e127d15546f367634bf30d62c67080579eb56b95dd931cf74bac65f02ec4efa2e5e859e732f13bc3f184b975270482a17c6ef1a0034206b773c4b4f78c075c2687cd5b40d18b9bd1d2f628b40e7ac174abfed502123009f220c8693516cd4ca2f594c24351647d943ddd6795bb35c 0 123 0x2eac086e2e8b812c48ad67a17e127d15546f367634bf30d62c67080579eb56b95dd931cf74bac65f02ec4efa2e5e859e732f13bc3f184b975270482a17c6ef1a0034206b773c4b4f78c075c2687cd5b40d18b9bd1d2f628b40e7ac174abfed502123009f220c8693516cd4ca2f594c24351647d943ddd6795bb35c (by decide) rfl))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 95) (n := 33) (k := 128) (x := 0x775fd1ac0060425d3a5107e46a4fe6645d36d4fdf00f27d5fa309e93bb12614c4151356f990839cf4317a368cd722bb5c02fcf65771ad7e49a5520aa4a5bdcd66844a54f660cc8f21513da147b189b0d1b5e4b1d7920402af023ff64231665eafb384cddf03213b42056a3d2cb3c42c35d26a33b0f483bbd177822e5fc0f8e1c) (lo := 0x51356f990839cf4317a368cd722bb5c02fcf65771ad7e49a5520aa4a5bdcd66844a54f660cc8f21513da147b189b0d1b5e4b1d7920402af023ff64231665eafb384cddf03213b42056a3d2cb3c42c35d26a33b0f483bbd177822e5fc0f8e1c) (hi := 0x775fd1ac0060425d3a5107e46a4fe6645d36d4fdf00f27d5fa309e93bb12614c41) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0xff7dfbfc445d5d727375f8b3eb3b1981057ae31cd0389fbc815c0009d46b263f81) (y := 0x51356f990839cf4317a368cd722bb5c02fcf65771ad7e49a5520aa4a5bdcd66844a54f660cc8f21513da147b189b0d1b5e4b1d7920402af023ff64231665eafb384cddf03213b42056a3d2cb3c42c35d26a33b0f483bbd177822e5fc0f8e1c) (z := 0x51356f990839cf4317a368cd722bb5c02fcf65771ad7e49a5520aa4a5bdcd66844a54f660cc8f21513da147b189b0d1b5e4b1d7920402af023ff64231665eafb384cddf03213b42056a3d2cb3c42c35d26a33b0f483bbd177822e5fc0f8e1cff7dfbfc445d5d727375f8b3eb3b1981057ae31cd0389fbc815c0009d46b263f81) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 95) (n := 33) (k := 128) (x := 0xbd4aaef7c47228535c0c293bc7792e86b546cd2af76f13074511b30a905cb14b560ee150ec46e006ac609db87e4cfaeb6d7dd31cc568b3fc9154a0d26e27410404198c15c20f739c244c16f2917054d9984dc3fcad7f7935055707e5f30f85953b171487851d9fd1724c382c8769a077f675be0df962babdb3106ca8c70a2ee8) (lo := 0xee150ec46e006ac609db87e4cfaeb6d7dd31cc568b3fc9154a0d26e27410404198c15c20f739c244c16f2917054d9984dc3fcad7f7935055707e5f30f85953b171487851d9fd1724c382c8769a077f675be0df962babdb3106ca8c70a2ee8) (hi := 0xbd4aaef7c47228535c0c293bc7792e86b546cd2af76f13074511b30a905cb14b56) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0x775fd1ac0060425d3a5107e46a4fe6645d36d4fdf00f27d5fa309e93bb12614c41) (y := 0xee150ec46e006ac609db87e4cfaeb6d7dd31cc568b3fc9154a0d26e27410404198c15c20f739c244c16f2917054d9984dc3fcad7f7935055707e5f30f85953b171487851d9fd1724c382c8769a077f675be0df962babdb3106ca8c70a2ee8) (z := 0xee150ec46e006ac609db87e4cfaeb6d7dd31cc568b3fc9154a0d26e27410404198c15c20f739c244c16f2917054d9984dc3fcad7f7935055707e5f30f85953b171487851d9fd1724c382c8769a077f675be0df962babdb3106ca8c70a2ee8775fd1ac0060425d3a5107e46a4fe6645d36d4fdf00f27d5fa309e93bb12614c41) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 95) (n := 33) (k := 128) (x := 0x20074b9675054c749953d4532c676c0a6442ce8f9b2394f25a54bd316e6698d7be3694d5027d06f5393c744e553788e639422fc4910b8cccae78b3d1d531c7c9d56daa64400d3fd81a773ff42450402e5308eb51d0432c5ead3a0a56de26a1b4332d71000470c63e4a5d736dc73902abc970432709232d89d5523eba887b7266) (lo := 0x3694d5027d06f5393c744e553788e639422fc4910b8cccae78b3d1d531c7c9d56daa64400d3fd81a773ff42450402e5308eb51d0432c5ead3a0a56de26a1b4332d71000470c63e4a5d736dc73902abc970432709232d89d5523eba887b7266) (hi := 0x20074b9675054c749953d4532c676c0a6442ce8f9b2394f25a54bd316e6698d7be) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0xbd4aaef7c47228535c0c293bc7792e86b546cd2af76f13074511b30a905cb14b56) (y := 0x3694d5027d06f5393c744e553788e639422fc4910b8cccae78b3d1d531c7c9d56daa64400d3fd81a773ff42450402e5308eb51d0432c5ead3a0a56de26a1b4332d71000470c63e4a5d736dc73902abc970432709232d89d5523eba887b7266) (z := 0x3694d5027d06f5393c744e553788e639422fc4910b8cccae78b3d1d531c7c9d56daa64400d3fd81a773ff42450402e5308eb51d0432c5ead3a0a56de26a1b4332d71000470c63e4a5d736dc73902abc970432709232d89d5523eba887b7266bd4aaef7c47228535c0c293bc7792e86b546cd2af76f13074511b30a905cb14b56) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 95) (n := 28) (k := 123) (x := 0x2eac086e2e8b812c48ad67a17e127d15546f367634bf30d62c67080579eb56b95dd931cf74bac65f02ec4efa2e5e859e732f13bc3f184b975270482a17c6ef1a0034206b773c4b4f78c075c2687cd5b40d18b9bd1d2f628b40e7ac174abfed502123009f220c8693516cd4ca2f594c24351647d943ddd6795bb35c) (lo := 0x79eb56b95dd931cf74bac65f02ec4efa2e5e859e732f13bc3f184b975270482a17c6ef1a0034206b773c4b4f78c075c2687cd5b40d18b9bd1d2f628b40e7ac174abfed502123009f220c8693516cd4ca2f594c24351647d943ddd6795bb35c) (hi := 0x2eac086e2e8b812c48ad67a17e127d15546f367634bf30d62c670805) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0x20074b9675054c749953d4532c676c0a6442ce8f9b2394f25a54bd316e6698d7be) (y := 0x79eb56b95dd931cf74bac65f02ec4efa2e5e859e732f13bc3f184b975270482a17c6ef1a0034206b773c4b4f78c075c2687cd5b40d18b9bd1d2f628b40e7ac174abfed502123009f220c8693516cd4ca2f594c24351647d943ddd6795bb35c) (z := 0x79eb56b95dd931cf74bac65f02ec4efa2e5e859e732f13bc3f184b975270482a17c6ef1a0034206b773c4b4f78c075c2687cd5b40d18b9bd1d2f628b40e7ac174abfed502123009f220c8693516cd4ca2f594c24351647d943ddd6795bb35c20074b9675054c749953d4532c676c0a6442ce8f9b2394f25a54bd316e6698d7be) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_18 : frameBytes wProof withdrawalClaims 18 = some wFrame_18 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_18 18 540 [2] (by decide) wPieces_18 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 18 = 730 by decide]
    have h1 : slice wProof 730 5 = (Blob.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_right_eq _ _ 730 5 346 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 346 5 90 (by decide) (by decide)).trans ((slice_cat_left _ _ 90 5 (by decide)).trans (slice_packed 128 0xff7dfbfc445d5d727375f8b3eb3b1981057ae31cd0389fbc815c0009d46b263f810000021c0273a8684f654ebaa561d10cf224a9cf6a090021817b23fc5b59f9c3422c08730a31d3aa972fdefad3036ee82b3c24f96f5cef5dc235dfec7c6f1f69bf13137d4b2a77b996138474275a6eec6a10c8ade812c58d51139e7334715d 90 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_18; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_18; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x51356f990839cf4317a368cd722bb5c02fcf65771ad7e49a5520aa4a5bdcd66844a54f660cc8f21513da147b189b0d1b5e4b1d7920402af023ff64231665eafb384cddf03213b42056a3d2cb3c42c35d26a33b0f483bbd177822e5fc0f8e1cff7dfbfc445d5d727375f8b3eb3b1981057ae31cd0389fbc815c0009d46b263f81 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0xee150ec46e006ac609db87e4cfaeb6d7dd31cc568b3fc9154a0d26e27410404198c15c20f739c244c16f2917054d9984dc3fcad7f7935055707e5f30f85953b171487851d9fd1724c382c8769a077f675be0df962babdb3106ca8c70a2ee8775fd1ac0060425d3a5107e46a4fe6645d36d4fdf00f27d5fa309e93bb12614c41 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x3694d5027d06f5393c744e553788e639422fc4910b8cccae78b3d1d531c7c9d56daa64400d3fd81a773ff42450402e5308eb51d0432c5ead3a0a56de26a1b4332d71000470c63e4a5d736dc73902abc970432709232d89d5523eba887b7266bd4aaef7c47228535c0c293bc7792e86b546cd2af76f13074511b30a905cb14b56 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x79eb56b95dd931cf74bac65f02ec4efa2e5e859e732f13bc3f184b975270482a17c6ef1a0034206b773c4b4f78c075c2687cd5b40d18b9bd1d2f628b40e7ac174abfed502123009f220c8693516cd4ca2f594c24351647d943ddd6795bb35c20074b9675054c749953d4532c676c0a6442ce8f9b2394f25a54bd316e6698d7be (by decide)) (wordsOK_packed 7 0x2eac086e2e8b812c48ad67a17e127d15546f367634bf30d62c670805 (by decide))))))
theorem wFrame_len_18 : (wFrame_18).length = 547 := by
  unfold wFrame_18 wBody_18
  simp [le32, Blob.Sized_size]
theorem wFrame_sig_18 :
    (wFrame_18)[0]?.getD 0 = 0 ∧ (wFrame_18)[1]?.getD 0 = 178 ∧
    (wFrame_18)[2]?.getD 0 = 2 ∧ (wFrame_18)[3]?.getD 0 = 28 ∧
    (wFrame_18)[56]?.getD 0 = 195 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_18 wBody_18
  have hpre : ([0, 178] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x51356f990839cf4317a368cd722bb5c02fcf65771ad7e49a5520aa4a5bdcd66844a54f660cc8f21513da147b189b0d1b5e4b1d7920402af023ff64231665eafb384cddf03213b42056a3d2cb3c42c35d26a33b0f483bbd177822e5fc0f8e1cff7dfbfc445d5d727375f8b3eb3b1981057ae31cd0389fbc815c0009d46b263f81 49]; decide

def wBody_19 : Bytes := ((Blob.packed 128 0x598c3c601d5f11bb02bff1c34e51a1d04a81688d01b8088c27a0f5851e107b6879c44bb95f1953b65603f4b940315346220e2f117e7a700727920aa60b815c537f3581bb330e156342c7a031769feb523d2fb4965e6161b00d5bdbf82eb214562144b95f7bc54f7a2e8ae4665b07af9e0e6636305ac438bf72b172651cec0c74).data ++ ((Blob.packed 128 0x47173dbb3fe4868a6cbced0d4b625c5b1343ba404626c5541bae88c527ebd2eb5708ec1136a4befe21187f27620c23fb7d3ee02b23a03342702bdec76e3e7f7a065d6a6c4a23c9c109ede4e072138c3d3d512c1475b5e8fc0336678b43e8bb5316dcda270eb192e146f35de93c65c0053ee0fafc62c62fa24d73a0b7744a79b8).data ++ ((Blob.packed 128 0x1cb010653b6f01f820fc5df80de1b32e0a2e24827b4ff30f2d48dc75427976ad476f0534477264a95e89a119537610b53c3366e70c5c69fa6d993ae3187811a27f25e07555b220d24f9befc124caeefe224da9f81e1657df7fd1d1d06a84c7c1357dbf035f6a0c200d094f0b3990666b3f9088195674567013fc2e1143fff0bb).data ++ ((Blob.packed 128 0x215b65aa35476d8c091636b437ae2ec2609f4d5f607cbdeb7ab0b02d1a72d8a7054f2a9c5fd2a38554611ef80676c1006324c5e56e6b05fd1b46af3334b9494b5d409ff21a3dbeb52286e12a5c2d21737a42b8f20e4650a20d4c1f9154d9b9017d28f58d0f63b3c216a54b0f5c8c4177701332f20cb8f97556890d7057c03b91).data ++ (Blob.packed 28 0x39e169067bc08f9542909baf34185d801c5317e378e0e7cf70df3fb7).data))))
def wFrame_19 : Bytes := [0, 179] ++ ([2] ++ le32 540) ++ wBody_19
theorem wPieces_19 : Sequential.pieces wProof withdrawalClaims 19 540 = wBody_19 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 19 540 = slice x 1280 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_19
  refine (((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_right_eq _ _ 1280 540 384 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 384 540 128 412 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 384 128 128 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 128 128 0 (by decide) (by decide)).trans (slice_packed 128 0x598c3c601d5f11bb02bff1c34e51a1d04a81688d01b8088c27a0f5851e107b6879c44bb95f1953b65603f4b940315346220e2f117e7a700727920aa60b815c537f3581bb330e156342c7a031769feb523d2fb4965e6161b00d5bdbf82eb214562144b95f7bc54f7a2e8ae4665b07af9e0e6636305ac438bf72b172651cec0c74 0 128 0x598c3c601d5f11bb02bff1c34e51a1d04a81688d01b8088c27a0f5851e107b6879c44bb95f1953b65603f4b940315346220e2f117e7a700727920aa60b815c537f3581bb330e156342c7a031769feb523d2fb4965e6161b00d5bdbf82eb214562144b95f7bc54f7a2e8ae4665b07af9e0e6636305ac438bf72b172651cec0c74 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 412 256 156 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x47173dbb3fe4868a6cbced0d4b625c5b1343ba404626c5541bae88c527ebd2eb5708ec1136a4befe21187f27620c23fb7d3ee02b23a03342702bdec76e3e7f7a065d6a6c4a23c9c109ede4e072138c3d3d512c1475b5e8fc0336678b43e8bb5316dcda270eb192e146f35de93c65c0053ee0fafc62c62fa24d73a0b7744a79b8 0 128 0x47173dbb3fe4868a6cbced0d4b625c5b1343ba404626c5541bae88c527ebd2eb5708ec1136a4befe21187f27620c23fb7d3ee02b23a03342702bdec76e3e7f7a065d6a6c4a23c9c109ede4e072138c3d3d512c1475b5e8fc0336678b43e8bb5316dcda270eb192e146f35de93c65c0053ee0fafc62c62fa24d73a0b7744a79b8 (by decide) rfl) (slice_packed 128 0x1cb010653b6f01f820fc5df80de1b32e0a2e24827b4ff30f2d48dc75427976ad476f0534477264a95e89a119537610b53c3366e70c5c69fa6d993ae3187811a27f25e07555b220d24f9befc124caeefe224da9f81e1657df7fd1d1d06a84c7c1357dbf035f6a0c200d094f0b3990666b3f9088195674567013fc2e1143fff0bb 0 128 0x1cb010653b6f01f820fc5df80de1b32e0a2e24827b4ff30f2d48dc75427976ad476f0534477264a95e89a119537610b53c3366e70c5c69fa6d993ae3187811a27f25e07555b220d24f9befc124caeefe224da9f81e1657df7fd1d1d06a84c7c1357dbf035f6a0c200d094f0b3990666b3f9088195674567013fc2e1143fff0bb (by decide) rfl))) ((slice_cat_split_eq _ _ 0 156 128 28 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x215b65aa35476d8c091636b437ae2ec2609f4d5f607cbdeb7ab0b02d1a72d8a7054f2a9c5fd2a38554611ef80676c1006324c5e56e6b05fd1b46af3334b9494b5d409ff21a3dbeb52286e12a5c2d21737a42b8f20e4650a20d4c1f9154d9b9017d28f58d0f63b3c216a54b0f5c8c4177701332f20cb8f97556890d7057c03b91 0 128 0x215b65aa35476d8c091636b437ae2ec2609f4d5f607cbdeb7ab0b02d1a72d8a7054f2a9c5fd2a38554611ef80676c1006324c5e56e6b05fd1b46af3334b9494b5d409ff21a3dbeb52286e12a5c2d21737a42b8f20e4650a20d4c1f9154d9b9017d28f58d0f63b3c216a54b0f5c8c4177701332f20cb8f97556890d7057c03b91 (by decide) rfl) (slice_packed 128 0x2c3cfb7b1dc349700ffcf82d4412f043e9b121185810fd2ce248aa02d3333e4f6b0344019051f91b22409400d4ade71e06158a0167343472bd6b905052c0e22d5595570c12ffc95ec70cd10ac315376edc63e96c2f497b3259513d3d02989f0000021c0239e169067bc08f9542909baf34185d801c5317e378e0e7cf70df3fb7 0 28 0x39e169067bc08f9542909baf34185d801c5317e378e0e7cf70df3fb7 (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  try rfl
theorem wFrameBytes_19 : frameBytes wProof withdrawalClaims 19 = some wFrame_19 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_19 19 540 [2] (by decide) wPieces_19 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 19 = 1275 by decide]
    have h1 : slice wProof 1275 5 = (Blob.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_right_eq _ _ 1275 5 379 (by decide) (by decide)).trans ((slice_cat_left _ _ 379 5 (by decide)).trans ((slice_cat_right_eq _ _ 379 5 123 (by decide) (by decide)).trans ((slice_cat_left _ _ 123 5 (by decide)).trans (slice_packed 128 0x21c022eac086e2e8b812c48ad67a17e127d15546f367634bf30d62c67080579eb56b95dd931cf74bac65f02ec4efa2e5e859e732f13bc3f184b975270482a17c6ef1a0034206b773c4b4f78c075c2687cd5b40d18b9bd1d2f628b40e7ac174abfed502123009f220c8693516cd4ca2f594c24351647d943ddd6795bb35c 123 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_19; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_19; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x598c3c601d5f11bb02bff1c34e51a1d04a81688d01b8088c27a0f5851e107b6879c44bb95f1953b65603f4b940315346220e2f117e7a700727920aa60b815c537f3581bb330e156342c7a031769feb523d2fb4965e6161b00d5bdbf82eb214562144b95f7bc54f7a2e8ae4665b07af9e0e6636305ac438bf72b172651cec0c74 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x47173dbb3fe4868a6cbced0d4b625c5b1343ba404626c5541bae88c527ebd2eb5708ec1136a4befe21187f27620c23fb7d3ee02b23a03342702bdec76e3e7f7a065d6a6c4a23c9c109ede4e072138c3d3d512c1475b5e8fc0336678b43e8bb5316dcda270eb192e146f35de93c65c0053ee0fafc62c62fa24d73a0b7744a79b8 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x1cb010653b6f01f820fc5df80de1b32e0a2e24827b4ff30f2d48dc75427976ad476f0534477264a95e89a119537610b53c3366e70c5c69fa6d993ae3187811a27f25e07555b220d24f9befc124caeefe224da9f81e1657df7fd1d1d06a84c7c1357dbf035f6a0c200d094f0b3990666b3f9088195674567013fc2e1143fff0bb (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x215b65aa35476d8c091636b437ae2ec2609f4d5f607cbdeb7ab0b02d1a72d8a7054f2a9c5fd2a38554611ef80676c1006324c5e56e6b05fd1b46af3334b9494b5d409ff21a3dbeb52286e12a5c2d21737a42b8f20e4650a20d4c1f9154d9b9017d28f58d0f63b3c216a54b0f5c8c4177701332f20cb8f97556890d7057c03b91 (by decide)) (wordsOK_packed 7 0x39e169067bc08f9542909baf34185d801c5317e378e0e7cf70df3fb7 (by decide))))))
theorem wFrame_len_19 : (wFrame_19).length = 547 := by
  unfold wFrame_19 wBody_19
  simp [le32, Blob.Sized_size]
theorem wFrame_sig_19 :
    (wFrame_19)[0]?.getD 0 = 0 ∧ (wFrame_19)[1]?.getD 0 = 179 ∧
    (wFrame_19)[2]?.getD 0 = 2 ∧ (wFrame_19)[3]?.getD 0 = 28 ∧
    (wFrame_19)[56]?.getD 0 = 235 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_19 wBody_19
  have hpre : ([0, 179] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x598c3c601d5f11bb02bff1c34e51a1d04a81688d01b8088c27a0f5851e107b6879c44bb95f1953b65603f4b940315346220e2f117e7a700727920aa60b815c537f3581bb330e156342c7a031769feb523d2fb4965e6161b00d5bdbf82eb214562144b95f7bc54f7a2e8ae4665b07af9e0e6636305ac438bf72b172651cec0c74 49]; decide

def wBody_20 : Bytes := ((Blob.packed 128 0xa0bd6da0493bc450dec8d4a3b7d2552019916b844cb33c1759c10c850467b84232c3cfb7b1dc349700ffcf82d4412f043e9b121185810fd2ce248aa02d3333e4f6b0344019051f91b22409400d4ade71e06158a0167343472bd6b905052c0e22d5595570c12ffc95ec70cd10ac315376edc63e96c2f497b3259513d3d02989f).data ++ ((Blob.packed 128 0x418c46375cb7616509501f1d5972f4646ee808f221a3f8600598946c6767e2a9222380402cd356674e18946078473c3a7ff711041f6dc40f7d167e4f227a013b0ee963837cd3c6f24e68aab964c1d8f16e6431620397f2ad2e2856422609e44e5ad5bd55667134f644a276564fa04395426721962b481de10935931435b798cc).data ++ ((Blob.packed 128 0x8b9cdf2a58ffdf287f87d21d64bea97832893e41df680605dfa74a1a5a7e2260d0073b79c9c10d25ae1beb76314217218ba4de419c33db400ba5814e3f068913f1edac41f0ff63474e0ce21c19151b43f56a3c677747995d67624919e1e928796352f66be033a967b92da0412611fa0c47a8b6349b54d544e87a8b6c93888b).data ++ ((Blob.packed 128 0x3a3a2da0b84d8874d5cdfcf476d7a70295bbfed69f72c9d40482d87408836b74c5a32577d6363142893e06d535dd5af2dccc044529e243c6afa9f2c1eb2b0b256c093926470c9be64b4f1a019290512133d344329748aeb1ffdf6cc1eb2a1146225acad6b438d5c073f580060fd82b12f2453b72c2a4bb81614d78e1771231b).data ++ (Blob.packed 28 0x72bdefdc36bbe176473dcb1d37b7fe25548ac9ca6e2be76e0ae4b738).data))))
def wFrame_20 : Bytes := [0, 180] ++ ([2] ++ le32 540) ++ wBody_20
theorem wPieces_20 : Sequential.pieces wProof withdrawalClaims 20 540 = wBody_20 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 20 540 = slice x 1825 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_20
  refine (((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_split_eq _ _ 1825 540 95 445 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 1825 95 929 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 929 95 417 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 417 95 161 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 161 95 33 (by decide) (by decide)).trans (slice_packed 128 0x2c3cfb7b1dc349700ffcf82d4412f043e9b121185810fd2ce248aa02d3333e4f6b0344019051f91b22409400d4ade71e06158a0167343472bd6b905052c0e22d5595570c12ffc95ec70cd10ac315376edc63e96c2f497b3259513d3d02989f0000021c0239e169067bc08f9542909baf34185d801c5317e378e0e7cf70df3fb7 33 95 0x2c3cfb7b1dc349700ffcf82d4412f043e9b121185810fd2ce248aa02d3333e4f6b0344019051f91b22409400d4ade71e06158a0167343472bd6b905052c0e22d5595570c12ffc95ec70cd10ac315376edc63e96c2f497b3259513d3d02989f (by decide) rfl))))) ((slice_cat_left _ _ 0 445 (by decide)).trans ((slice_cat_left _ _ 0 445 (by decide)).trans ((slice_cat_split_eq _ _ 0 445 256 189 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x2380402cd356674e18946078473c3a7ff711041f6dc40f7d167e4f227a013b0ee963837cd3c6f24e68aab964c1d8f16e6431620397f2ad2e2856422609e44e5ad5bd55667134f644a276564fa04395426721962b481de10935931435b798cc0a0bd6da0493bc450dec8d4a3b7d2552019916b844cb33c1759c10c850467b8423 0 128 0x2380402cd356674e18946078473c3a7ff711041f6dc40f7d167e4f227a013b0ee963837cd3c6f24e68aab964c1d8f16e6431620397f2ad2e2856422609e44e5ad5bd55667134f644a276564fa04395426721962b481de10935931435b798cc0a0bd6da0493bc450dec8d4a3b7d2552019916b844cb33c1759c10c850467b8423 (by decide) rfl) (slice_packed 128 0xd0073b79c9c10d25ae1beb76314217218ba4de419c33db400ba5814e3f068913f1edac41f0ff63474e0ce21c19151b43f56a3c677747995d67624919e1e928796352f66be033a967b92da0412611fa0c47a8b6349b54d544e87a8b6c93888b418c46375cb7616509501f1d5972f4646ee808f221a3f8600598946c6767e2a922 0 128 0xd0073b79c9c10d25ae1beb76314217218ba4de419c33db400ba5814e3f068913f1edac41f0ff63474e0ce21c19151b43f56a3c677747995d67624919e1e928796352f66be033a967b92da0412611fa0c47a8b6349b54d544e87a8b6c93888b418c46375cb7616509501f1d5972f4646ee808f221a3f8600598946c6767e2a922 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 189 128 61 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x5a32577d6363142893e06d535dd5af2dccc044529e243c6afa9f2c1eb2b0b256c093926470c9be64b4f1a019290512133d344329748aeb1ffdf6cc1eb2a1146225acad6b438d5c073f580060fd82b12f2453b72c2a4bb81614d78e1771231b008b9cdf2a58ffdf287f87d21d64bea97832893e41df680605dfa74a1a5a7e2260 0 128 0x5a32577d6363142893e06d535dd5af2dccc044529e243c6afa9f2c1eb2b0b256c093926470c9be64b4f1a019290512133d344329748aeb1ffdf6cc1eb2a1146225acad6b438d5c073f580060fd82b12f2453b72c2a4bb81614d78e1771231b008b9cdf2a58ffdf287f87d21d64bea97832893e41df680605dfa74a1a5a7e2260 (by decide) rfl) (slice_packed 128 0xc7a65be7932a126a85623d78430e0220a639547029c83827a2c66dce2502488c74902a0c87ed3f91970e43be4e2727421ead7f0a167f4d40228e07ebe6900000021c0272bdefdc36bbe176473dcb1d37b7fe25548ac9ca6e2be76e0ae4b73803a3a2da0b84d8874d5cdfcf476d7a70295bbfed69f72c9d40482d87408836b74c 0 61 0x72bdefdc36bbe176473dcb1d37b7fe25548ac9ca6e2be76e0ae4b73803a3a2da0b84d8874d5cdfcf476d7a70295bbfed69f72c9d40482d87408836b74c (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 33) (n := 95) (k := 128) (x := 0x2380402cd356674e18946078473c3a7ff711041f6dc40f7d167e4f227a013b0ee963837cd3c6f24e68aab964c1d8f16e6431620397f2ad2e2856422609e44e5ad5bd55667134f644a276564fa04395426721962b481de10935931435b798cc0a0bd6da0493bc450dec8d4a3b7d2552019916b844cb33c1759c10c850467b8423) (lo := 0xa0bd6da0493bc450dec8d4a3b7d2552019916b844cb33c1759c10c850467b8423) (hi := 0x2380402cd356674e18946078473c3a7ff711041f6dc40f7d167e4f227a013b0ee963837cd3c6f24e68aab964c1d8f16e6431620397f2ad2e2856422609e44e5ad5bd55667134f644a276564fa04395426721962b481de10935931435b798cc) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0x2c3cfb7b1dc349700ffcf82d4412f043e9b121185810fd2ce248aa02d3333e4f6b0344019051f91b22409400d4ade71e06158a0167343472bd6b905052c0e22d5595570c12ffc95ec70cd10ac315376edc63e96c2f497b3259513d3d02989f) (y := 0xa0bd6da0493bc450dec8d4a3b7d2552019916b844cb33c1759c10c850467b8423) (z := 0xa0bd6da0493bc450dec8d4a3b7d2552019916b844cb33c1759c10c850467b84232c3cfb7b1dc349700ffcf82d4412f043e9b121185810fd2ce248aa02d3333e4f6b0344019051f91b22409400d4ade71e06158a0167343472bd6b905052c0e22d5595570c12ffc95ec70cd10ac315376edc63e96c2f497b3259513d3d02989f) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 33) (n := 95) (k := 128) (x := 0xd0073b79c9c10d25ae1beb76314217218ba4de419c33db400ba5814e3f068913f1edac41f0ff63474e0ce21c19151b43f56a3c677747995d67624919e1e928796352f66be033a967b92da0412611fa0c47a8b6349b54d544e87a8b6c93888b418c46375cb7616509501f1d5972f4646ee808f221a3f8600598946c6767e2a922) (lo := 0x418c46375cb7616509501f1d5972f4646ee808f221a3f8600598946c6767e2a922) (hi := 0xd0073b79c9c10d25ae1beb76314217218ba4de419c33db400ba5814e3f068913f1edac41f0ff63474e0ce21c19151b43f56a3c677747995d67624919e1e928796352f66be033a967b92da0412611fa0c47a8b6349b54d544e87a8b6c93888b) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0x2380402cd356674e18946078473c3a7ff711041f6dc40f7d167e4f227a013b0ee963837cd3c6f24e68aab964c1d8f16e6431620397f2ad2e2856422609e44e5ad5bd55667134f644a276564fa04395426721962b481de10935931435b798cc) (y := 0x418c46375cb7616509501f1d5972f4646ee808f221a3f8600598946c6767e2a922) (z := 0x418c46375cb7616509501f1d5972f4646ee808f221a3f8600598946c6767e2a9222380402cd356674e18946078473c3a7ff711041f6dc40f7d167e4f227a013b0ee963837cd3c6f24e68aab964c1d8f16e6431620397f2ad2e2856422609e44e5ad5bd55667134f644a276564fa04395426721962b481de10935931435b798cc) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 33) (n := 95) (k := 128) (x := 0x5a32577d6363142893e06d535dd5af2dccc044529e243c6afa9f2c1eb2b0b256c093926470c9be64b4f1a019290512133d344329748aeb1ffdf6cc1eb2a1146225acad6b438d5c073f580060fd82b12f2453b72c2a4bb81614d78e1771231b008b9cdf2a58ffdf287f87d21d64bea97832893e41df680605dfa74a1a5a7e2260) (lo := 0x8b9cdf2a58ffdf287f87d21d64bea97832893e41df680605dfa74a1a5a7e2260) (hi := 0x5a32577d6363142893e06d535dd5af2dccc044529e243c6afa9f2c1eb2b0b256c093926470c9be64b4f1a019290512133d344329748aeb1ffdf6cc1eb2a1146225acad6b438d5c073f580060fd82b12f2453b72c2a4bb81614d78e1771231b) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0xd0073b79c9c10d25ae1beb76314217218ba4de419c33db400ba5814e3f068913f1edac41f0ff63474e0ce21c19151b43f56a3c677747995d67624919e1e928796352f66be033a967b92da0412611fa0c47a8b6349b54d544e87a8b6c93888b) (y := 0x8b9cdf2a58ffdf287f87d21d64bea97832893e41df680605dfa74a1a5a7e2260) (z := 0x8b9cdf2a58ffdf287f87d21d64bea97832893e41df680605dfa74a1a5a7e2260d0073b79c9c10d25ae1beb76314217218ba4de419c33db400ba5814e3f068913f1edac41f0ff63474e0ce21c19151b43f56a3c677747995d67624919e1e928796352f66be033a967b92da0412611fa0c47a8b6349b54d544e87a8b6c93888b) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 33) (n := 28) (k := 61) (x := 0x72bdefdc36bbe176473dcb1d37b7fe25548ac9ca6e2be76e0ae4b73803a3a2da0b84d8874d5cdfcf476d7a70295bbfed69f72c9d40482d87408836b74c) (lo := 0x3a3a2da0b84d8874d5cdfcf476d7a70295bbfed69f72c9d40482d87408836b74c) (hi := 0x72bdefdc36bbe176473dcb1d37b7fe25548ac9ca6e2be76e0ae4b738) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0x5a32577d6363142893e06d535dd5af2dccc044529e243c6afa9f2c1eb2b0b256c093926470c9be64b4f1a019290512133d344329748aeb1ffdf6cc1eb2a1146225acad6b438d5c073f580060fd82b12f2453b72c2a4bb81614d78e1771231b) (y := 0x3a3a2da0b84d8874d5cdfcf476d7a70295bbfed69f72c9d40482d87408836b74c) (z := 0x3a3a2da0b84d8874d5cdfcf476d7a70295bbfed69f72c9d40482d87408836b74c5a32577d6363142893e06d535dd5af2dccc044529e243c6afa9f2c1eb2b0b256c093926470c9be64b4f1a019290512133d344329748aeb1ffdf6cc1eb2a1146225acad6b438d5c073f580060fd82b12f2453b72c2a4bb81614d78e1771231b) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_20 : frameBytes wProof withdrawalClaims 20 = some wFrame_20 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_20 20 540 [2] (by decide) wPieces_20 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 20 = 1820 by decide]
    have h1 : slice wProof 1820 5 = (Blob.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_right_eq _ _ 1820 5 924 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 924 5 412 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 412 5 156 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 156 5 28 (by decide) (by decide)).trans (slice_packed 128 0x2c3cfb7b1dc349700ffcf82d4412f043e9b121185810fd2ce248aa02d3333e4f6b0344019051f91b22409400d4ade71e06158a0167343472bd6b905052c0e22d5595570c12ffc95ec70cd10ac315376edc63e96c2f497b3259513d3d02989f0000021c0239e169067bc08f9542909baf34185d801c5317e378e0e7cf70df3fb7 28 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_20; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_20; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0xa0bd6da0493bc450dec8d4a3b7d2552019916b844cb33c1759c10c850467b84232c3cfb7b1dc349700ffcf82d4412f043e9b121185810fd2ce248aa02d3333e4f6b0344019051f91b22409400d4ade71e06158a0167343472bd6b905052c0e22d5595570c12ffc95ec70cd10ac315376edc63e96c2f497b3259513d3d02989f (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x418c46375cb7616509501f1d5972f4646ee808f221a3f8600598946c6767e2a9222380402cd356674e18946078473c3a7ff711041f6dc40f7d167e4f227a013b0ee963837cd3c6f24e68aab964c1d8f16e6431620397f2ad2e2856422609e44e5ad5bd55667134f644a276564fa04395426721962b481de10935931435b798cc (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x8b9cdf2a58ffdf287f87d21d64bea97832893e41df680605dfa74a1a5a7e2260d0073b79c9c10d25ae1beb76314217218ba4de419c33db400ba5814e3f068913f1edac41f0ff63474e0ce21c19151b43f56a3c677747995d67624919e1e928796352f66be033a967b92da0412611fa0c47a8b6349b54d544e87a8b6c93888b (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x3a3a2da0b84d8874d5cdfcf476d7a70295bbfed69f72c9d40482d87408836b74c5a32577d6363142893e06d535dd5af2dccc044529e243c6afa9f2c1eb2b0b256c093926470c9be64b4f1a019290512133d344329748aeb1ffdf6cc1eb2a1146225acad6b438d5c073f580060fd82b12f2453b72c2a4bb81614d78e1771231b (by decide)) (wordsOK_packed 7 0x72bdefdc36bbe176473dcb1d37b7fe25548ac9ca6e2be76e0ae4b738 (by decide))))))
theorem wFrame_len_20 : (wFrame_20).length = 547 := by
  unfold wFrame_20 wBody_20
  simp [le32, Blob.Sized_size]
theorem wFrame_sig_20 :
    (wFrame_20)[0]?.getD 0 = 0 ∧ (wFrame_20)[1]?.getD 0 = 180 ∧
    (wFrame_20)[2]?.getD 0 = 2 ∧ (wFrame_20)[3]?.getD 0 = 28 ∧
    (wFrame_20)[56]?.getD 0 = 173 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_20 wBody_20
  have hpre : ([0, 180] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0xa0bd6da0493bc450dec8d4a3b7d2552019916b844cb33c1759c10c850467b84232c3cfb7b1dc349700ffcf82d4412f043e9b121185810fd2ce248aa02d3333e4f6b0344019051f91b22409400d4ade71e06158a0167343472bd6b905052c0e22d5595570c12ffc95ec70cd10ac315376edc63e96c2f497b3259513d3d02989f 49]; decide

def wBody_21 : Bytes := ((Blob.packed 128 0x93d7dd2635e1bf630bf626e1dab68b7434ef1c249ed87975a5668cf5448824922865d9b3a711dad1df760f4465a51e71e9a814f195d9660420f3b97714ca73f1ae1c7a65be7932a126a85623d78430e0220a639547029c83827a2c66dce2502488c74902a0c87ed3f91970e43be4e2727421ead7f0a167f4d40228e07ebe690).data ++ ((Blob.packed 128 0x4c6663be55dbb2f91c055de25b8fc9dd30e95e2e62b5ba912107e01054fd3eea73a51c9120857fb909b757e2557763d24d89d6ec492c545d7903c0342273a79319cbea1c79b86240720670e94d7a8c9102e9df9970c96519266e61873d18e8360c6d4af22e8c4a4f3038870c560fdb1a282a04145936ff6e318c50173f629e78).data ++ ((Blob.packed 128 0x2fcc0aa3555ea0006f001577304bc7074c21fb85dcda71e6df156c302bdac3d47f8bfed4f1cdb662dd625d868f55835233e4df439b2929407e1b58e3405a4e54ff6d0f52dfe7c241a2dd0f73acc54e75e5ed83070ebcb400aa11025146617f06249b71e76cd75017648f6e06f683730789d80fb63a9efe9343a7be126e770c6).data ++ ((Blob.packed 128 0x14cb7be03815fb7319c7c9f12d2d134c326550b43009c5ca009ed3dd439d0c76788c1a03326bf7e0563714f67b350f802e79589a2e477a3f72bc80b1666e9c9539bf22b0637ad2f2476067597998485529ba14597f3741b9261f87372732c8942544cc096533821348e86ea17fd832f20d400a304ab90bdd61f2e1c8464588bb).data ++ (Blob.packed 28 0x29a2656165240a5703a684f2045dad770222bb751fb18e467cf54258).data))))
def wFrame_21 : Bytes := [0, 181] ++ ([2] ++ le32 540) ++ wBody_21
theorem wPieces_21 : Sequential.pieces wProof withdrawalClaims 21 540 = wBody_21 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 21 540 = slice x 2370 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_21
  refine (((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_right_eq _ _ 2370 540 450 (by decide) (by decide)).trans ((slice_cat_left _ _ 450 540 (by decide)).trans ((slice_cat_split_eq _ _ 450 540 62 478 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 450 62 194 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 194 62 66 (by decide) (by decide)).trans (slice_packed 128 0xc7a65be7932a126a85623d78430e0220a639547029c83827a2c66dce2502488c74902a0c87ed3f91970e43be4e2727421ead7f0a167f4d40228e07ebe6900000021c0272bdefdc36bbe176473dcb1d37b7fe25548ac9ca6e2be76e0ae4b73803a3a2da0b84d8874d5cdfcf476d7a70295bbfed69f72c9d40482d87408836b74c 66 62 0xc7a65be7932a126a85623d78430e0220a639547029c83827a2c66dce2502488c74902a0c87ed3f91970e43be4e2727421ead7f0a167f4d40228e07ebe690 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 478 256 222 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xea1c79b86240720670e94d7a8c9102e9df9970c96519266e61873d18e8360c6d4af22e8c4a4f3038870c560fdb1a282a04145936ff6e318c50173f629e78093d7dd2635e1bf630bf626e1dab68b7434ef1c249ed87975a5668cf5448824922865d9b3a711dad1df760f4465a51e71e9a814f195d9660420f3b97714ca73f1ae1 0 128 0xea1c79b86240720670e94d7a8c9102e9df9970c96519266e61873d18e8360c6d4af22e8c4a4f3038870c560fdb1a282a04145936ff6e318c50173f629e78093d7dd2635e1bf630bf626e1dab68b7434ef1c249ed87975a5668cf5448824922865d9b3a711dad1df760f4465a51e71e9a814f195d9660420f3b97714ca73f1ae1 (by decide) rfl) (slice_packed 128 0xd0f52dfe7c241a2dd0f73acc54e75e5ed83070ebcb400aa11025146617f06249b71e76cd75017648f6e06f683730789d80fb63a9efe9343a7be126e770c64c6663be55dbb2f91c055de25b8fc9dd30e95e2e62b5ba912107e01054fd3eea73a51c9120857fb909b757e2557763d24d89d6ec492c545d7903c0342273a79319cb 0 128 0xd0f52dfe7c241a2dd0f73acc54e75e5ed83070ebcb400aa11025146617f06249b71e76cd75017648f6e06f683730789d80fb63a9efe9343a7be126e770c64c6663be55dbb2f91c055de25b8fc9dd30e95e2e62b5ba912107e01054fd3eea73a51c9120857fb909b757e2557763d24d89d6ec492c545d7903c0342273a79319cb (by decide) rfl))) ((slice_cat_split_eq _ _ 0 222 128 94 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x22b0637ad2f2476067597998485529ba14597f3741b9261f87372732c8942544cc096533821348e86ea17fd832f20d400a304ab90bdd61f2e1c8464588bb02fcc0aa3555ea0006f001577304bc7074c21fb85dcda71e6df156c302bdac3d47f8bfed4f1cdb662dd625d868f55835233e4df439b2929407e1b58e3405a4e54ff6 0 128 0x22b0637ad2f2476067597998485529ba14597f3741b9261f87372732c8942544cc096533821348e86ea17fd832f20d400a304ab90bdd61f2e1c8464588bb02fcc0aa3555ea0006f001577304bc7074c21fb85dcda71e6df156c302bdac3d47f8bfed4f1cdb662dd625d868f55835233e4df439b2929407e1b58e3405a4e54ff6 (by decide) rfl) (slice_packed 128 0x7a5538cf452aec37c43869f6d144db2c0f6f5af68d1306ed8d041761830000021c0229a2656165240a5703a684f2045dad770222bb751fb18e467cf5425814cb7be03815fb7319c7c9f12d2d134c326550b43009c5ca009ed3dd439d0c76788c1a03326bf7e0563714f67b350f802e79589a2e477a3f72bc80b1666e9c9539bf 0 94 0x29a2656165240a5703a684f2045dad770222bb751fb18e467cf5425814cb7be03815fb7319c7c9f12d2d134c326550b43009c5ca009ed3dd439d0c76788c1a03326bf7e0563714f67b350f802e79589a2e477a3f72bc80b1666e9c9539bf (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 66) (n := 62) (k := 128) (x := 0xea1c79b86240720670e94d7a8c9102e9df9970c96519266e61873d18e8360c6d4af22e8c4a4f3038870c560fdb1a282a04145936ff6e318c50173f629e78093d7dd2635e1bf630bf626e1dab68b7434ef1c249ed87975a5668cf5448824922865d9b3a711dad1df760f4465a51e71e9a814f195d9660420f3b97714ca73f1ae1) (lo := 0x93d7dd2635e1bf630bf626e1dab68b7434ef1c249ed87975a5668cf5448824922865d9b3a711dad1df760f4465a51e71e9a814f195d9660420f3b97714ca73f1ae1) (hi := 0xea1c79b86240720670e94d7a8c9102e9df9970c96519266e61873d18e8360c6d4af22e8c4a4f3038870c560fdb1a282a04145936ff6e318c50173f629e78) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0xc7a65be7932a126a85623d78430e0220a639547029c83827a2c66dce2502488c74902a0c87ed3f91970e43be4e2727421ead7f0a167f4d40228e07ebe690) (y := 0x93d7dd2635e1bf630bf626e1dab68b7434ef1c249ed87975a5668cf5448824922865d9b3a711dad1df760f4465a51e71e9a814f195d9660420f3b97714ca73f1ae1) (z := 0x93d7dd2635e1bf630bf626e1dab68b7434ef1c249ed87975a5668cf5448824922865d9b3a711dad1df760f4465a51e71e9a814f195d9660420f3b97714ca73f1ae1c7a65be7932a126a85623d78430e0220a639547029c83827a2c66dce2502488c74902a0c87ed3f91970e43be4e2727421ead7f0a167f4d40228e07ebe690) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 66) (n := 62) (k := 128) (x := 0xd0f52dfe7c241a2dd0f73acc54e75e5ed83070ebcb400aa11025146617f06249b71e76cd75017648f6e06f683730789d80fb63a9efe9343a7be126e770c64c6663be55dbb2f91c055de25b8fc9dd30e95e2e62b5ba912107e01054fd3eea73a51c9120857fb909b757e2557763d24d89d6ec492c545d7903c0342273a79319cb) (lo := 0x4c6663be55dbb2f91c055de25b8fc9dd30e95e2e62b5ba912107e01054fd3eea73a51c9120857fb909b757e2557763d24d89d6ec492c545d7903c0342273a79319cb) (hi := 0xd0f52dfe7c241a2dd0f73acc54e75e5ed83070ebcb400aa11025146617f06249b71e76cd75017648f6e06f683730789d80fb63a9efe9343a7be126e770c6) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0xea1c79b86240720670e94d7a8c9102e9df9970c96519266e61873d18e8360c6d4af22e8c4a4f3038870c560fdb1a282a04145936ff6e318c50173f629e78) (y := 0x4c6663be55dbb2f91c055de25b8fc9dd30e95e2e62b5ba912107e01054fd3eea73a51c9120857fb909b757e2557763d24d89d6ec492c545d7903c0342273a79319cb) (z := 0x4c6663be55dbb2f91c055de25b8fc9dd30e95e2e62b5ba912107e01054fd3eea73a51c9120857fb909b757e2557763d24d89d6ec492c545d7903c0342273a79319cbea1c79b86240720670e94d7a8c9102e9df9970c96519266e61873d18e8360c6d4af22e8c4a4f3038870c560fdb1a282a04145936ff6e318c50173f629e78) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 66) (n := 62) (k := 128) (x := 0x22b0637ad2f2476067597998485529ba14597f3741b9261f87372732c8942544cc096533821348e86ea17fd832f20d400a304ab90bdd61f2e1c8464588bb02fcc0aa3555ea0006f001577304bc7074c21fb85dcda71e6df156c302bdac3d47f8bfed4f1cdb662dd625d868f55835233e4df439b2929407e1b58e3405a4e54ff6) (lo := 0x2fcc0aa3555ea0006f001577304bc7074c21fb85dcda71e6df156c302bdac3d47f8bfed4f1cdb662dd625d868f55835233e4df439b2929407e1b58e3405a4e54ff6) (hi := 0x22b0637ad2f2476067597998485529ba14597f3741b9261f87372732c8942544cc096533821348e86ea17fd832f20d400a304ab90bdd61f2e1c8464588bb) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0xd0f52dfe7c241a2dd0f73acc54e75e5ed83070ebcb400aa11025146617f06249b71e76cd75017648f6e06f683730789d80fb63a9efe9343a7be126e770c6) (y := 0x2fcc0aa3555ea0006f001577304bc7074c21fb85dcda71e6df156c302bdac3d47f8bfed4f1cdb662dd625d868f55835233e4df439b2929407e1b58e3405a4e54ff6) (z := 0x2fcc0aa3555ea0006f001577304bc7074c21fb85dcda71e6df156c302bdac3d47f8bfed4f1cdb662dd625d868f55835233e4df439b2929407e1b58e3405a4e54ff6d0f52dfe7c241a2dd0f73acc54e75e5ed83070ebcb400aa11025146617f06249b71e76cd75017648f6e06f683730789d80fb63a9efe9343a7be126e770c6) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 66) (n := 28) (k := 94) (x := 0x29a2656165240a5703a684f2045dad770222bb751fb18e467cf5425814cb7be03815fb7319c7c9f12d2d134c326550b43009c5ca009ed3dd439d0c76788c1a03326bf7e0563714f67b350f802e79589a2e477a3f72bc80b1666e9c9539bf) (lo := 0x14cb7be03815fb7319c7c9f12d2d134c326550b43009c5ca009ed3dd439d0c76788c1a03326bf7e0563714f67b350f802e79589a2e477a3f72bc80b1666e9c9539bf) (hi := 0x29a2656165240a5703a684f2045dad770222bb751fb18e467cf54258) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0x22b0637ad2f2476067597998485529ba14597f3741b9261f87372732c8942544cc096533821348e86ea17fd832f20d400a304ab90bdd61f2e1c8464588bb) (y := 0x14cb7be03815fb7319c7c9f12d2d134c326550b43009c5ca009ed3dd439d0c76788c1a03326bf7e0563714f67b350f802e79589a2e477a3f72bc80b1666e9c9539bf) (z := 0x14cb7be03815fb7319c7c9f12d2d134c326550b43009c5ca009ed3dd439d0c76788c1a03326bf7e0563714f67b350f802e79589a2e477a3f72bc80b1666e9c9539bf22b0637ad2f2476067597998485529ba14597f3741b9261f87372732c8942544cc096533821348e86ea17fd832f20d400a304ab90bdd61f2e1c8464588bb) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_21 : frameBytes wProof withdrawalClaims 21 = some wFrame_21 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_21 21 540 [2] (by decide) wPieces_21 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 21 = 2365 by decide]
    have h1 : slice wProof 2365 5 = (Blob.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_right_eq _ _ 2365 5 445 (by decide) (by decide)).trans ((slice_cat_left _ _ 445 5 (by decide)).trans ((slice_cat_left _ _ 445 5 (by decide)).trans ((slice_cat_right_eq _ _ 445 5 189 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 189 5 61 (by decide) (by decide)).trans (slice_packed 128 0xc7a65be7932a126a85623d78430e0220a639547029c83827a2c66dce2502488c74902a0c87ed3f91970e43be4e2727421ead7f0a167f4d40228e07ebe6900000021c0272bdefdc36bbe176473dcb1d37b7fe25548ac9ca6e2be76e0ae4b73803a3a2da0b84d8874d5cdfcf476d7a70295bbfed69f72c9d40482d87408836b74c 61 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_21; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_21; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x93d7dd2635e1bf630bf626e1dab68b7434ef1c249ed87975a5668cf5448824922865d9b3a711dad1df760f4465a51e71e9a814f195d9660420f3b97714ca73f1ae1c7a65be7932a126a85623d78430e0220a639547029c83827a2c66dce2502488c74902a0c87ed3f91970e43be4e2727421ead7f0a167f4d40228e07ebe690 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x4c6663be55dbb2f91c055de25b8fc9dd30e95e2e62b5ba912107e01054fd3eea73a51c9120857fb909b757e2557763d24d89d6ec492c545d7903c0342273a79319cbea1c79b86240720670e94d7a8c9102e9df9970c96519266e61873d18e8360c6d4af22e8c4a4f3038870c560fdb1a282a04145936ff6e318c50173f629e78 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x2fcc0aa3555ea0006f001577304bc7074c21fb85dcda71e6df156c302bdac3d47f8bfed4f1cdb662dd625d868f55835233e4df439b2929407e1b58e3405a4e54ff6d0f52dfe7c241a2dd0f73acc54e75e5ed83070ebcb400aa11025146617f06249b71e76cd75017648f6e06f683730789d80fb63a9efe9343a7be126e770c6 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x14cb7be03815fb7319c7c9f12d2d134c326550b43009c5ca009ed3dd439d0c76788c1a03326bf7e0563714f67b350f802e79589a2e477a3f72bc80b1666e9c9539bf22b0637ad2f2476067597998485529ba14597f3741b9261f87372732c8942544cc096533821348e86ea17fd832f20d400a304ab90bdd61f2e1c8464588bb (by decide)) (wordsOK_packed 7 0x29a2656165240a5703a684f2045dad770222bb751fb18e467cf54258 (by decide))))))
theorem wFrame_len_21 : (wFrame_21).length = 547 := by
  unfold wFrame_21 wBody_21
  simp [le32, Blob.Sized_size]
theorem wFrame_sig_21 :
    (wFrame_21)[0]?.getD 0 = 0 ∧ (wFrame_21)[1]?.getD 0 = 181 ∧
    (wFrame_21)[2]?.getD 0 = 2 ∧ (wFrame_21)[3]?.getD 0 = 28 ∧
    (wFrame_21)[56]?.getD 0 = 67 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_21 wBody_21
  have hpre : ([0, 181] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x93d7dd2635e1bf630bf626e1dab68b7434ef1c249ed87975a5668cf5448824922865d9b3a711dad1df760f4465a51e71e9a814f195d9660420f3b97714ca73f1ae1c7a65be7932a126a85623d78430e0220a639547029c83827a2c66dce2502488c74902a0c87ed3f91970e43be4e2727421ead7f0a167f4d40228e07ebe690 49]; decide

def wBody_22 : Bytes := ((Blob.packed 128 0x779a17fc562f74ae12e94b7861fcda5b09350392426376696246b60b62078e8903df10ba48109753575453ed3331ed7d1a49e4e803c221526f3da5e77d679c56021469917951fc8a0ab1c6be082b7a05070ec5a847a09ee761aae5577dc2f5c80e32fc7a5538cf452aec37c43869f6d144db2c0f6f5af68d1306ed8d04176183).data ++ ((Blob.packed 128 0x395c64e82f51c10e445814a42cea494244f8229705504d6801e54de235058ce308f9fe6004769798504cc1ac1e5f20c00f82f0d552183a0b5d00037c7ec0d36661da66e273c286157f7cf0506830d2012ab1c806777420be04d55aa34cb792b307eecf7c7425c2623e6df1291f0b03de27b3e12d5019af3865fc455f5e9fd135).data ++ ((Blob.packed 128 0xdddc2fe5587309d09ea465b09058a9c5308b23f49050ac5390ad5815e08cf02692e694e34a15ee143bfd67c54efb84764323bb773a76afb1abb709138d6a14b4d38339e4c69cbe30e4647f3625bbf4c6495fddd61447b103a83b93c39562e0d4d637f6a3ae567db0453ce1e5f6707cb5ca48c3e7885df85750614555f781b00).data ++ ((Blob.packed 128 0x68e7ec6d02195ee4502f03d3404d964048d76f4c6dfc53cd77aae6e3624d56a17ae4adc8696f46520e8d58f676d3b4bc3e7b3ecf5a281bb92800fb2030daaf4e032b25e8710ad85874df64b92f79f9c32922f369065ad43306791e842545bacf04db9a4538d20dc113447222795fec837206df9e4d4945a50f54383111b1c7ce).data ++ (Blob.packed 28 0x15012fc8709e31d31d773dcd5790a303290ab4042c014f365273b34d).data))))
def wFrame_22 : Bytes := [0, 182] ++ ([2] ++ le32 540) ++ wBody_22
theorem wPieces_22 : Sequential.pieces wProof withdrawalClaims 22 540 = wBody_22 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 22 540 = slice x 2915 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_22
  refine (((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_right_eq _ _ 2915 540 995 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 995 540 29 511 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 995 29 483 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 483 29 227 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 227 29 99 (by decide) (by decide)).trans (slice_packed 128 0x7a5538cf452aec37c43869f6d144db2c0f6f5af68d1306ed8d041761830000021c0229a2656165240a5703a684f2045dad770222bb751fb18e467cf5425814cb7be03815fb7319c7c9f12d2d134c326550b43009c5ca009ed3dd439d0c76788c1a03326bf7e0563714f67b350f802e79589a2e477a3f72bc80b1666e9c9539bf 99 29 0x7a5538cf452aec37c43869f6d144db2c0f6f5af68d1306ed8d04176183 (by decide) rfl)))) ((slice_cat_left _ _ 0 511 (by decide)).trans ((slice_cat_split_eq _ _ 0 511 256 255 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x7c7425c2623e6df1291f0b03de27b3e12d5019af3865fc455f5e9fd135779a17fc562f74ae12e94b7861fcda5b09350392426376696246b60b62078e8903df10ba48109753575453ed3331ed7d1a49e4e803c221526f3da5e77d679c56021469917951fc8a0ab1c6be082b7a05070ec5a847a09ee761aae5577dc2f5c80e32fc 0 128 0x7c7425c2623e6df1291f0b03de27b3e12d5019af3865fc455f5e9fd135779a17fc562f74ae12e94b7861fcda5b09350392426376696246b60b62078e8903df10ba48109753575453ed3331ed7d1a49e4e803c221526f3da5e77d679c56021469917951fc8a0ab1c6be082b7a05070ec5a847a09ee761aae5577dc2f5c80e32fc (by decide) rfl) (slice_packed 128 0x6a3ae567db0453ce1e5f6707cb5ca48c3e7885df85750614555f781b00395c64e82f51c10e445814a42cea494244f8229705504d6801e54de235058ce308f9fe6004769798504cc1ac1e5f20c00f82f0d552183a0b5d00037c7ec0d36661da66e273c286157f7cf0506830d2012ab1c806777420be04d55aa34cb792b307eecf 0 128 0x6a3ae567db0453ce1e5f6707cb5ca48c3e7885df85750614555f781b00395c64e82f51c10e445814a42cea494244f8229705504d6801e54de235058ce308f9fe6004769798504cc1ac1e5f20c00f82f0d552183a0b5d00037c7ec0d36661da66e273c286157f7cf0506830d2012ab1c806777420be04d55aa34cb792b307eecf (by decide) rfl))) ((slice_cat_split_eq _ _ 0 255 128 127 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x4538d20dc113447222795fec837206df9e4d4945a50f54383111b1c7ce0dddc2fe5587309d09ea465b09058a9c5308b23f49050ac5390ad5815e08cf02692e694e34a15ee143bfd67c54efb84764323bb773a76afb1abb709138d6a14b4d38339e4c69cbe30e4647f3625bbf4c6495fddd61447b103a83b93c39562e0d4d637f 0 128 0x4538d20dc113447222795fec837206df9e4d4945a50f54383111b1c7ce0dddc2fe5587309d09ea465b09058a9c5308b23f49050ac5390ad5815e08cf02692e694e34a15ee143bfd67c54efb84764323bb773a76afb1abb709138d6a14b4d38339e4c69cbe30e4647f3625bbf4c6495fddd61447b103a83b93c39562e0d4d637f (by decide) rfl) (slice_packed 128 0x215012fc8709e31d31d773dcd5790a303290ab4042c014f365273b34d68e7ec6d02195ee4502f03d3404d964048d76f4c6dfc53cd77aae6e3624d56a17ae4adc8696f46520e8d58f676d3b4bc3e7b3ecf5a281bb92800fb2030daaf4e032b25e8710ad85874df64b92f79f9c32922f369065ad43306791e842545bacf04db9a 0 127 0x15012fc8709e31d31d773dcd5790a303290ab4042c014f365273b34d68e7ec6d02195ee4502f03d3404d964048d76f4c6dfc53cd77aae6e3624d56a17ae4adc8696f46520e8d58f676d3b4bc3e7b3ecf5a281bb92800fb2030daaf4e032b25e8710ad85874df64b92f79f9c32922f369065ad43306791e842545bacf04db9a (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 99) (n := 29) (k := 128) (x := 0x7c7425c2623e6df1291f0b03de27b3e12d5019af3865fc455f5e9fd135779a17fc562f74ae12e94b7861fcda5b09350392426376696246b60b62078e8903df10ba48109753575453ed3331ed7d1a49e4e803c221526f3da5e77d679c56021469917951fc8a0ab1c6be082b7a05070ec5a847a09ee761aae5577dc2f5c80e32fc) (lo := 0x779a17fc562f74ae12e94b7861fcda5b09350392426376696246b60b62078e8903df10ba48109753575453ed3331ed7d1a49e4e803c221526f3da5e77d679c56021469917951fc8a0ab1c6be082b7a05070ec5a847a09ee761aae5577dc2f5c80e32fc) (hi := 0x7c7425c2623e6df1291f0b03de27b3e12d5019af3865fc455f5e9fd135) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0x7a5538cf452aec37c43869f6d144db2c0f6f5af68d1306ed8d04176183) (y := 0x779a17fc562f74ae12e94b7861fcda5b09350392426376696246b60b62078e8903df10ba48109753575453ed3331ed7d1a49e4e803c221526f3da5e77d679c56021469917951fc8a0ab1c6be082b7a05070ec5a847a09ee761aae5577dc2f5c80e32fc) (z := 0x779a17fc562f74ae12e94b7861fcda5b09350392426376696246b60b62078e8903df10ba48109753575453ed3331ed7d1a49e4e803c221526f3da5e77d679c56021469917951fc8a0ab1c6be082b7a05070ec5a847a09ee761aae5577dc2f5c80e32fc7a5538cf452aec37c43869f6d144db2c0f6f5af68d1306ed8d04176183) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 99) (n := 29) (k := 128) (x := 0x6a3ae567db0453ce1e5f6707cb5ca48c3e7885df85750614555f781b00395c64e82f51c10e445814a42cea494244f8229705504d6801e54de235058ce308f9fe6004769798504cc1ac1e5f20c00f82f0d552183a0b5d00037c7ec0d36661da66e273c286157f7cf0506830d2012ab1c806777420be04d55aa34cb792b307eecf) (lo := 0x395c64e82f51c10e445814a42cea494244f8229705504d6801e54de235058ce308f9fe6004769798504cc1ac1e5f20c00f82f0d552183a0b5d00037c7ec0d36661da66e273c286157f7cf0506830d2012ab1c806777420be04d55aa34cb792b307eecf) (hi := 0x6a3ae567db0453ce1e5f6707cb5ca48c3e7885df85750614555f781b00) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0x7c7425c2623e6df1291f0b03de27b3e12d5019af3865fc455f5e9fd135) (y := 0x395c64e82f51c10e445814a42cea494244f8229705504d6801e54de235058ce308f9fe6004769798504cc1ac1e5f20c00f82f0d552183a0b5d00037c7ec0d36661da66e273c286157f7cf0506830d2012ab1c806777420be04d55aa34cb792b307eecf) (z := 0x395c64e82f51c10e445814a42cea494244f8229705504d6801e54de235058ce308f9fe6004769798504cc1ac1e5f20c00f82f0d552183a0b5d00037c7ec0d36661da66e273c286157f7cf0506830d2012ab1c806777420be04d55aa34cb792b307eecf7c7425c2623e6df1291f0b03de27b3e12d5019af3865fc455f5e9fd135) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 99) (n := 29) (k := 128) (x := 0x4538d20dc113447222795fec837206df9e4d4945a50f54383111b1c7ce0dddc2fe5587309d09ea465b09058a9c5308b23f49050ac5390ad5815e08cf02692e694e34a15ee143bfd67c54efb84764323bb773a76afb1abb709138d6a14b4d38339e4c69cbe30e4647f3625bbf4c6495fddd61447b103a83b93c39562e0d4d637f) (lo := 0xdddc2fe5587309d09ea465b09058a9c5308b23f49050ac5390ad5815e08cf02692e694e34a15ee143bfd67c54efb84764323bb773a76afb1abb709138d6a14b4d38339e4c69cbe30e4647f3625bbf4c6495fddd61447b103a83b93c39562e0d4d637f) (hi := 0x4538d20dc113447222795fec837206df9e4d4945a50f54383111b1c7ce) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0x6a3ae567db0453ce1e5f6707cb5ca48c3e7885df85750614555f781b00) (y := 0xdddc2fe5587309d09ea465b09058a9c5308b23f49050ac5390ad5815e08cf02692e694e34a15ee143bfd67c54efb84764323bb773a76afb1abb709138d6a14b4d38339e4c69cbe30e4647f3625bbf4c6495fddd61447b103a83b93c39562e0d4d637f) (z := 0xdddc2fe5587309d09ea465b09058a9c5308b23f49050ac5390ad5815e08cf02692e694e34a15ee143bfd67c54efb84764323bb773a76afb1abb709138d6a14b4d38339e4c69cbe30e4647f3625bbf4c6495fddd61447b103a83b93c39562e0d4d637f6a3ae567db0453ce1e5f6707cb5ca48c3e7885df85750614555f781b00) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 99) (n := 28) (k := 127) (x := 0x15012fc8709e31d31d773dcd5790a303290ab4042c014f365273b34d68e7ec6d02195ee4502f03d3404d964048d76f4c6dfc53cd77aae6e3624d56a17ae4adc8696f46520e8d58f676d3b4bc3e7b3ecf5a281bb92800fb2030daaf4e032b25e8710ad85874df64b92f79f9c32922f369065ad43306791e842545bacf04db9a) (lo := 0x68e7ec6d02195ee4502f03d3404d964048d76f4c6dfc53cd77aae6e3624d56a17ae4adc8696f46520e8d58f676d3b4bc3e7b3ecf5a281bb92800fb2030daaf4e032b25e8710ad85874df64b92f79f9c32922f369065ad43306791e842545bacf04db9a) (hi := 0x15012fc8709e31d31d773dcd5790a303290ab4042c014f365273b34d) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0x4538d20dc113447222795fec837206df9e4d4945a50f54383111b1c7ce) (y := 0x68e7ec6d02195ee4502f03d3404d964048d76f4c6dfc53cd77aae6e3624d56a17ae4adc8696f46520e8d58f676d3b4bc3e7b3ecf5a281bb92800fb2030daaf4e032b25e8710ad85874df64b92f79f9c32922f369065ad43306791e842545bacf04db9a) (z := 0x68e7ec6d02195ee4502f03d3404d964048d76f4c6dfc53cd77aae6e3624d56a17ae4adc8696f46520e8d58f676d3b4bc3e7b3ecf5a281bb92800fb2030daaf4e032b25e8710ad85874df64b92f79f9c32922f369065ad43306791e842545bacf04db9a4538d20dc113447222795fec837206df9e4d4945a50f54383111b1c7ce) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_22 : frameBytes wProof withdrawalClaims 22 = some wFrame_22 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_22 22 540 [2] (by decide) wPieces_22 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 22 = 2910 by decide]
    have h1 : slice wProof 2910 5 = (Blob.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_right_eq _ _ 2910 5 990 (by decide) (by decide)).trans ((slice_cat_left _ _ 990 5 (by decide)).trans ((slice_cat_right_eq _ _ 990 5 478 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 478 5 222 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 222 5 94 (by decide) (by decide)).trans (slice_packed 128 0x7a5538cf452aec37c43869f6d144db2c0f6f5af68d1306ed8d041761830000021c0229a2656165240a5703a684f2045dad770222bb751fb18e467cf5425814cb7be03815fb7319c7c9f12d2d134c326550b43009c5ca009ed3dd439d0c76788c1a03326bf7e0563714f67b350f802e79589a2e477a3f72bc80b1666e9c9539bf 94 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_22; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_22; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x779a17fc562f74ae12e94b7861fcda5b09350392426376696246b60b62078e8903df10ba48109753575453ed3331ed7d1a49e4e803c221526f3da5e77d679c56021469917951fc8a0ab1c6be082b7a05070ec5a847a09ee761aae5577dc2f5c80e32fc7a5538cf452aec37c43869f6d144db2c0f6f5af68d1306ed8d04176183 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x395c64e82f51c10e445814a42cea494244f8229705504d6801e54de235058ce308f9fe6004769798504cc1ac1e5f20c00f82f0d552183a0b5d00037c7ec0d36661da66e273c286157f7cf0506830d2012ab1c806777420be04d55aa34cb792b307eecf7c7425c2623e6df1291f0b03de27b3e12d5019af3865fc455f5e9fd135 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0xdddc2fe5587309d09ea465b09058a9c5308b23f49050ac5390ad5815e08cf02692e694e34a15ee143bfd67c54efb84764323bb773a76afb1abb709138d6a14b4d38339e4c69cbe30e4647f3625bbf4c6495fddd61447b103a83b93c39562e0d4d637f6a3ae567db0453ce1e5f6707cb5ca48c3e7885df85750614555f781b00 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x68e7ec6d02195ee4502f03d3404d964048d76f4c6dfc53cd77aae6e3624d56a17ae4adc8696f46520e8d58f676d3b4bc3e7b3ecf5a281bb92800fb2030daaf4e032b25e8710ad85874df64b92f79f9c32922f369065ad43306791e842545bacf04db9a4538d20dc113447222795fec837206df9e4d4945a50f54383111b1c7ce (by decide)) (wordsOK_packed 7 0x15012fc8709e31d31d773dcd5790a303290ab4042c014f365273b34d (by decide))))))
theorem wFrame_len_22 : (wFrame_22).length = 547 := by
  unfold wFrame_22 wBody_22
  simp [le32, Blob.Sized_size]
theorem wFrame_sig_22 :
    (wFrame_22)[0]?.getD 0 = 0 ∧ (wFrame_22)[1]?.getD 0 = 182 ∧
    (wFrame_22)[2]?.getD 0 = 2 ∧ (wFrame_22)[3]?.getD 0 = 28 ∧
    (wFrame_22)[56]?.getD 0 = 122 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_22 wBody_22
  have hpre : ([0, 182] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x779a17fc562f74ae12e94b7861fcda5b09350392426376696246b60b62078e8903df10ba48109753575453ed3331ed7d1a49e4e803c221526f3da5e77d679c56021469917951fc8a0ab1c6be082b7a05070ec5a847a09ee761aae5577dc2f5c80e32fc7a5538cf452aec37c43869f6d144db2c0f6f5af68d1306ed8d04176183 49]; decide

def wBody_23 : Bytes := ((Blob.packed 128 0x37608b004f6cdd50226032e8652d97922d035ac7259fbbbd26766a826fd5f939044643be1d62509e7c7922bd0f3d2df80b55de386657416c1371c0600e1eabde6412c7457c98ef3d3b1c5b6021ed413b7b662dd5665fa17d27e593dd3281cef96f05270118889dcd3b4eb5903a454dc64427f8667bc9194b68b7f2f31c0ce354).data ++ ((Blob.packed 128 0x70e2b3635137698878f5fc4b3109f5726c70d7b42247bc69094c981f531f11bd1ebd770d189839415ea2bcad205a4d8d342d54953c91468f1cf368e624e21d3c539403167c9ed11d70a0138358844d7455d2d39424e87f7434a861dc495ce4d249e021d4344603fe37db9dab4d8c449f46a826c36634304d3cefc872693e8067).data ++ ((Blob.packed 128 0x5f78b7a645acd7c677a1fbbd4ba5c33f7ce409fa113739eb49d6ca85592bd0ca6cc2fcfb4f9863e21ba8579374ff05aa50e14c8a56f53b2329fa011e380f410c777868622bfa36517e8f072917418e301024d57c2695759b6968bda975e71bba3ef85d540f8fcd21043c564562ef980b1fbb5948250e141c5464961e0f0b3aed).data ++ ((Blob.packed 128 0x46a95ee5e4630d829dc4eb876f5cea40187b5e13c4e478777f51080659b940d5b91e5a77bb9df6b4b87d22155066c707199a72f65f7cda765588aff6f7775747163dae95e20be6e4d85c3b642ba2d3339403e9e0edbbf20558af5ce2a93cde640e1d6eb5105f5c97d1b1b0c6160541d4e17fd883c010ed376a57c2b72248bb2).data ++ (Blob.packed 28 0x432b3d0b2dd9e7dd6ff2789c0d441c5b2280ce3808cbb4ef70b344be).data))))
def wFrame_23 : Bytes := [0, 183] ++ ([2] ++ le32 540) ++ wBody_23
theorem wPieces_23 : Sequential.pieces wProof withdrawalClaims 23 540 = wBody_23 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 23 540 = slice x 3460 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_23
  refine (((slice_cat_left _ _ 3460 540 (by decide)).trans ((slice_cat_left _ _ 3460 540 (by decide)).trans ((slice_cat_left _ _ 3460 540 (by decide)).trans ((slice_cat_split_eq _ _ 3460 540 508 32 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 3460 508 1540 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 1540 508 516 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 516 508 4 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 4 508 252 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 4 252 124 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x4f6cdd50226032e8652d97922d035ac7259fbbbd26766a826fd5f939044643be1d62509e7c7922bd0f3d2df80b55de386657416c1371c0600e1eabde6412c7457c98ef3d3b1c5b6021ed413b7b662dd5665fa17d27e593dd3281cef96f05270118889dcd3b4eb5903a454dc64427f8667bc9194b68b7f2f31c0ce3540000021c 4 124 0x4f6cdd50226032e8652d97922d035ac7259fbbbd26766a826fd5f939044643be1d62509e7c7922bd0f3d2df80b55de386657416c1371c0600e1eabde6412c7457c98ef3d3b1c5b6021ed413b7b662dd5665fa17d27e593dd3281cef96f05270118889dcd3b4eb5903a454dc64427f8667bc9194b68b7f2f31c0ce354 (by decide) rfl) (slice_packed 128 0x5137698878f5fc4b3109f5726c70d7b42247bc69094c981f531f11bd1ebd770d189839415ea2bcad205a4d8d342d54953c91468f1cf368e624e21d3c539403167c9ed11d70a0138358844d7455d2d39424e87f7434a861dc495ce4d249e021d4344603fe37db9dab4d8c449f46a826c36634304d3cefc872693e806737608b00 0 128 0x5137698878f5fc4b3109f5726c70d7b42247bc69094c981f531f11bd1ebd770d189839415ea2bcad205a4d8d342d54953c91468f1cf368e624e21d3c539403167c9ed11d70a0138358844d7455d2d39424e87f7434a861dc495ce4d249e021d4344603fe37db9dab4d8c449f46a826c36634304d3cefc872693e806737608b00 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x45acd7c677a1fbbd4ba5c33f7ce409fa113739eb49d6ca85592bd0ca6cc2fcfb4f9863e21ba8579374ff05aa50e14c8a56f53b2329fa011e380f410c777868622bfa36517e8f072917418e301024d57c2695759b6968bda975e71bba3ef85d540f8fcd21043c564562ef980b1fbb5948250e141c5464961e0f0b3aed70e2b363 0 128 0x45acd7c677a1fbbd4ba5c33f7ce409fa113739eb49d6ca85592bd0ca6cc2fcfb4f9863e21ba8579374ff05aa50e14c8a56f53b2329fa011e380f410c777868622bfa36517e8f072917418e301024d57c2695759b6968bda975e71bba3ef85d540f8fcd21043c564562ef980b1fbb5948250e141c5464961e0f0b3aed70e2b363 (by decide) rfl) (slice_packed 128 0x5e4630d829dc4eb876f5cea40187b5e13c4e478777f51080659b940d5b91e5a77bb9df6b4b87d22155066c707199a72f65f7cda765588aff6f7775747163dae95e20be6e4d85c3b642ba2d3339403e9e0edbbf20558af5ce2a93cde640e1d6eb5105f5c97d1b1b0c6160541d4e17fd883c010ed376a57c2b72248bb25f78b7a6 0 128 0x5e4630d829dc4eb876f5cea40187b5e13c4e478777f51080659b940d5b91e5a77bb9df6b4b87d22155066c707199a72f65f7cda765588aff6f7775747163dae95e20be6e4d85c3b642ba2d3339403e9e0edbbf20558af5ce2a93cde640e1d6eb5105f5c97d1b1b0c6160541d4e17fd883c010ed376a57c2b72248bb25f78b7a6 (by decide) rfl)))))))) ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans (slice_packed 128 0xaa317e202a76865ad9655e4695e9b7255cacf73d1f2d7d53135eda1974750163f6140250dd420b6f77c12b7f4bb78f348ecd0c72c553bd69bf2efb09e4ed1b0e1c7bfa6599418d6844885578d4a6e222c162d734de22e177267f430000021c02432b3d0b2dd9e7dd6ff2789c0d441c5b2280ce3808cbb4ef70b344be046a95ee 0 32 0x432b3d0b2dd9e7dd6ff2789c0d441c5b2280ce3808cbb4ef70b344be046a95ee (by decide) rfl)))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 4) (n := 124) (k := 128) (x := 0x5137698878f5fc4b3109f5726c70d7b42247bc69094c981f531f11bd1ebd770d189839415ea2bcad205a4d8d342d54953c91468f1cf368e624e21d3c539403167c9ed11d70a0138358844d7455d2d39424e87f7434a861dc495ce4d249e021d4344603fe37db9dab4d8c449f46a826c36634304d3cefc872693e806737608b00) (lo := 0x37608b00) (hi := 0x5137698878f5fc4b3109f5726c70d7b42247bc69094c981f531f11bd1ebd770d189839415ea2bcad205a4d8d342d54953c91468f1cf368e624e21d3c539403167c9ed11d70a0138358844d7455d2d39424e87f7434a861dc495ce4d249e021d4344603fe37db9dab4d8c449f46a826c36634304d3cefc872693e8067) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x4f6cdd50226032e8652d97922d035ac7259fbbbd26766a826fd5f939044643be1d62509e7c7922bd0f3d2df80b55de386657416c1371c0600e1eabde6412c7457c98ef3d3b1c5b6021ed413b7b662dd5665fa17d27e593dd3281cef96f05270118889dcd3b4eb5903a454dc64427f8667bc9194b68b7f2f31c0ce354) (y := 0x37608b00) (z := 0x37608b004f6cdd50226032e8652d97922d035ac7259fbbbd26766a826fd5f939044643be1d62509e7c7922bd0f3d2df80b55de386657416c1371c0600e1eabde6412c7457c98ef3d3b1c5b6021ed413b7b662dd5665fa17d27e593dd3281cef96f05270118889dcd3b4eb5903a454dc64427f8667bc9194b68b7f2f31c0ce354) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 4) (n := 124) (k := 128) (x := 0x45acd7c677a1fbbd4ba5c33f7ce409fa113739eb49d6ca85592bd0ca6cc2fcfb4f9863e21ba8579374ff05aa50e14c8a56f53b2329fa011e380f410c777868622bfa36517e8f072917418e301024d57c2695759b6968bda975e71bba3ef85d540f8fcd21043c564562ef980b1fbb5948250e141c5464961e0f0b3aed70e2b363) (lo := 0x70e2b363) (hi := 0x45acd7c677a1fbbd4ba5c33f7ce409fa113739eb49d6ca85592bd0ca6cc2fcfb4f9863e21ba8579374ff05aa50e14c8a56f53b2329fa011e380f410c777868622bfa36517e8f072917418e301024d57c2695759b6968bda975e71bba3ef85d540f8fcd21043c564562ef980b1fbb5948250e141c5464961e0f0b3aed) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x5137698878f5fc4b3109f5726c70d7b42247bc69094c981f531f11bd1ebd770d189839415ea2bcad205a4d8d342d54953c91468f1cf368e624e21d3c539403167c9ed11d70a0138358844d7455d2d39424e87f7434a861dc495ce4d249e021d4344603fe37db9dab4d8c449f46a826c36634304d3cefc872693e8067) (y := 0x70e2b363) (z := 0x70e2b3635137698878f5fc4b3109f5726c70d7b42247bc69094c981f531f11bd1ebd770d189839415ea2bcad205a4d8d342d54953c91468f1cf368e624e21d3c539403167c9ed11d70a0138358844d7455d2d39424e87f7434a861dc495ce4d249e021d4344603fe37db9dab4d8c449f46a826c36634304d3cefc872693e8067) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 4) (n := 124) (k := 128) (x := 0x5e4630d829dc4eb876f5cea40187b5e13c4e478777f51080659b940d5b91e5a77bb9df6b4b87d22155066c707199a72f65f7cda765588aff6f7775747163dae95e20be6e4d85c3b642ba2d3339403e9e0edbbf20558af5ce2a93cde640e1d6eb5105f5c97d1b1b0c6160541d4e17fd883c010ed376a57c2b72248bb25f78b7a6) (lo := 0x5f78b7a6) (hi := 0x5e4630d829dc4eb876f5cea40187b5e13c4e478777f51080659b940d5b91e5a77bb9df6b4b87d22155066c707199a72f65f7cda765588aff6f7775747163dae95e20be6e4d85c3b642ba2d3339403e9e0edbbf20558af5ce2a93cde640e1d6eb5105f5c97d1b1b0c6160541d4e17fd883c010ed376a57c2b72248bb2) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x45acd7c677a1fbbd4ba5c33f7ce409fa113739eb49d6ca85592bd0ca6cc2fcfb4f9863e21ba8579374ff05aa50e14c8a56f53b2329fa011e380f410c777868622bfa36517e8f072917418e301024d57c2695759b6968bda975e71bba3ef85d540f8fcd21043c564562ef980b1fbb5948250e141c5464961e0f0b3aed) (y := 0x5f78b7a6) (z := 0x5f78b7a645acd7c677a1fbbd4ba5c33f7ce409fa113739eb49d6ca85592bd0ca6cc2fcfb4f9863e21ba8579374ff05aa50e14c8a56f53b2329fa011e380f410c777868622bfa36517e8f072917418e301024d57c2695759b6968bda975e71bba3ef85d540f8fcd21043c564562ef980b1fbb5948250e141c5464961e0f0b3aed) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 4) (n := 28) (k := 32) (x := 0x432b3d0b2dd9e7dd6ff2789c0d441c5b2280ce3808cbb4ef70b344be046a95ee) (lo := 0x46a95ee) (hi := 0x432b3d0b2dd9e7dd6ff2789c0d441c5b2280ce3808cbb4ef70b344be) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x5e4630d829dc4eb876f5cea40187b5e13c4e478777f51080659b940d5b91e5a77bb9df6b4b87d22155066c707199a72f65f7cda765588aff6f7775747163dae95e20be6e4d85c3b642ba2d3339403e9e0edbbf20558af5ce2a93cde640e1d6eb5105f5c97d1b1b0c6160541d4e17fd883c010ed376a57c2b72248bb2) (y := 0x46a95ee) (z := 0x46a95ee5e4630d829dc4eb876f5cea40187b5e13c4e478777f51080659b940d5b91e5a77bb9df6b4b87d22155066c707199a72f65f7cda765588aff6f7775747163dae95e20be6e4d85c3b642ba2d3339403e9e0edbbf20558af5ce2a93cde640e1d6eb5105f5c97d1b1b0c6160541d4e17fd883c010ed376a57c2b72248bb2) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_23 : frameBytes wProof withdrawalClaims 23 = some wFrame_23 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_23 23 540 [2] (by decide) wPieces_23 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 23 = 3455 by decide]
    have h1 : slice wProof 3455 5 = (Blob.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_right_eq _ _ 3455 5 1535 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 1535 5 511 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 511 5 1 4 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 511 1 255 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 255 1 127 (by decide) (by decide)).trans (slice_packed 128 0x215012fc8709e31d31d773dcd5790a303290ab4042c014f365273b34d68e7ec6d02195ee4502f03d3404d964048d76f4c6dfc53cd77aae6e3624d56a17ae4adc8696f46520e8d58f676d3b4bc3e7b3ecf5a281bb92800fb2030daaf4e032b25e8710ad85874df64b92f79f9c32922f369065ad43306791e842545bacf04db9a 127 1 0x2 (by decide) rfl))) ((slice_cat_left _ _ 0 4 (by decide)).trans ((slice_cat_left _ _ 0 4 (by decide)).trans (slice_packed 128 0x4f6cdd50226032e8652d97922d035ac7259fbbbd26766a826fd5f939044643be1d62509e7c7922bd0f3d2df80b55de386657416c1371c0600e1eabde6412c7457c98ef3d3b1c5b6021ed413b7b662dd5665fa17d27e593dd3281cef96f05270118889dcd3b4eb5903a454dc64427f8667bc9194b68b7f2f31c0ce3540000021c 0 4 0x21c (by decide) rfl)))))))))))).trans ?_
      refine (packed_append_k (m := 1) (n := 4) (k := 5) (x := 0x2) (y := 0x21c) (z := 0x21c02) rfl rfl).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_23; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_23; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x37608b004f6cdd50226032e8652d97922d035ac7259fbbbd26766a826fd5f939044643be1d62509e7c7922bd0f3d2df80b55de386657416c1371c0600e1eabde6412c7457c98ef3d3b1c5b6021ed413b7b662dd5665fa17d27e593dd3281cef96f05270118889dcd3b4eb5903a454dc64427f8667bc9194b68b7f2f31c0ce354 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x70e2b3635137698878f5fc4b3109f5726c70d7b42247bc69094c981f531f11bd1ebd770d189839415ea2bcad205a4d8d342d54953c91468f1cf368e624e21d3c539403167c9ed11d70a0138358844d7455d2d39424e87f7434a861dc495ce4d249e021d4344603fe37db9dab4d8c449f46a826c36634304d3cefc872693e8067 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x5f78b7a645acd7c677a1fbbd4ba5c33f7ce409fa113739eb49d6ca85592bd0ca6cc2fcfb4f9863e21ba8579374ff05aa50e14c8a56f53b2329fa011e380f410c777868622bfa36517e8f072917418e301024d57c2695759b6968bda975e71bba3ef85d540f8fcd21043c564562ef980b1fbb5948250e141c5464961e0f0b3aed (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x46a95ee5e4630d829dc4eb876f5cea40187b5e13c4e478777f51080659b940d5b91e5a77bb9df6b4b87d22155066c707199a72f65f7cda765588aff6f7775747163dae95e20be6e4d85c3b642ba2d3339403e9e0edbbf20558af5ce2a93cde640e1d6eb5105f5c97d1b1b0c6160541d4e17fd883c010ed376a57c2b72248bb2 (by decide)) (wordsOK_packed 7 0x432b3d0b2dd9e7dd6ff2789c0d441c5b2280ce3808cbb4ef70b344be (by decide))))))
theorem wFrame_len_23 : (wFrame_23).length = 547 := by
  unfold wFrame_23 wBody_23
  simp [le32, Blob.Sized_size]
theorem wFrame_sig_23 :
    (wFrame_23)[0]?.getD 0 = 0 ∧ (wFrame_23)[1]?.getD 0 = 183 ∧
    (wFrame_23)[2]?.getD 0 = 2 ∧ (wFrame_23)[3]?.getD 0 = 28 ∧
    (wFrame_23)[56]?.getD 0 = 65 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_23 wBody_23
  have hpre : ([0, 183] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x37608b004f6cdd50226032e8652d97922d035ac7259fbbbd26766a826fd5f939044643be1d62509e7c7922bd0f3d2df80b55de386657416c1371c0600e1eabde6412c7457c98ef3d3b1c5b6021ed413b7b662dd5665fa17d27e593dd3281cef96f05270118889dcd3b4eb5903a454dc64427f8667bc9194b68b7f2f31c0ce354 49]; decide

def wBody_24 : Bytes := ((Blob.packed 128 0x98a44921bf627020ca9b5cf2175c5565f0b3ef5631372f11f8806ab6fc1153e5953038673aa317e202a76865ad9655e4695e9b7255cacf73d1f2d7d53135eda1974750163f6140250dd420b6f77c12b7f4bb78f348ecd0c72c553bd69bf2efb09e4ed1b0e1c7bfa6599418d6844885578d4a6e222c162d734de22e177267f43).data ++ ((Blob.packed 128 0x197f350a34073c5a3ff57d5312d229c8349508042937eff96003cd775b02490907a28b97727b65b01d6b4fce52f13ada2f80aab971a2ed054e4033f400a42aec395c0c7c296ab99f11ec79e1352c3cfe33d85e86251935702c10db37688d9ad712090b3b74708ddc4c53c0492fa483d133685d512871e015345a21d565f3db01).data ++ ((Blob.packed 128 0x4664c4972d4e74756af206a2581cc91036e9407e64b435f45119cea458248425067967205e93fb07636bb6180d7b1fca1a26344913553c1543f451d94b42fc4f5cf4da455239d5fe5ed59cb5634ffc8c194987496d640fb86b17b8746943e9397e67438804384b8f19facf26701f0e1a38d092e9245cc78d3500915926d41957).data ++ ((Blob.packed 128 0x527cf36e097f00ca084e89e9662dc69324410b0d60ef7804327940e930febaaf4135aba8325ebb3739cddff67f0e68987ba338af55c82d300e1cb1ff7a48691b2b30503d6578c7ba154c372f5fd9c84075b9daad5778415b4234dd717c93a18e5c3036fb79f9702138534fc65f6bbbb2169376f270187b134dd5d1f50c4341d5).data ++ (Blob.packed 28 0x1af1c6a61c41ce4f6d92f0573247389f1e05482d064fe2f7364990d2).data))))
def wFrame_24 : Bytes := [0, 184] ++ ([2] ++ le32 540) ++ wBody_24
theorem wPieces_24 : Sequential.pieces wProof withdrawalClaims 24 540 = wBody_24 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 24 540 = slice x 4005 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_24
  refine (((slice_cat_left _ _ 4005 540 (by decide)).trans ((slice_cat_left _ _ 4005 540 (by decide)).trans ((slice_cat_left _ _ 4005 540 (by decide)).trans ((slice_cat_right_eq _ _ 4005 540 37 (by decide) (by decide)).trans ((slice_cat_left _ _ 37 540 (by decide)).trans ((slice_cat_left _ _ 37 540 (by decide)).trans ((slice_cat_split_eq _ _ 37 540 475 65 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 37 475 219 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 37 219 91 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xaa317e202a76865ad9655e4695e9b7255cacf73d1f2d7d53135eda1974750163f6140250dd420b6f77c12b7f4bb78f348ecd0c72c553bd69bf2efb09e4ed1b0e1c7bfa6599418d6844885578d4a6e222c162d734de22e177267f430000021c02432b3d0b2dd9e7dd6ff2789c0d441c5b2280ce3808cbb4ef70b344be046a95ee 37 91 0xaa317e202a76865ad9655e4695e9b7255cacf73d1f2d7d53135eda1974750163f6140250dd420b6f77c12b7f4bb78f348ecd0c72c553bd69bf2efb09e4ed1b0e1c7bfa6599418d6844885578d4a6e222c162d734de22e177267f43 (by decide) rfl) (slice_packed 128 0x7b65b01d6b4fce52f13ada2f80aab971a2ed054e4033f400a42aec395c0c7c296ab99f11ec79e1352c3cfe33d85e86251935702c10db37688d9ad712090b3b74708ddc4c53c0492fa483d133685d512871e015345a21d565f3db01098a44921bf627020ca9b5cf2175c5565f0b3ef5631372f11f8806ab6fc1153e5953038673 0 128 0x7b65b01d6b4fce52f13ada2f80aab971a2ed054e4033f400a42aec395c0c7c296ab99f11ec79e1352c3cfe33d85e86251935702c10db37688d9ad712090b3b74708ddc4c53c0492fa483d133685d512871e015345a21d565f3db01098a44921bf627020ca9b5cf2175c5565f0b3ef5631372f11f8806ab6fc1153e5953038673 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x93fb07636bb6180d7b1fca1a26344913553c1543f451d94b42fc4f5cf4da455239d5fe5ed59cb5634ffc8c194987496d640fb86b17b8746943e9397e67438804384b8f19facf26701f0e1a38d092e9245cc78d3500915926d41957197f350a34073c5a3ff57d5312d229c8349508042937eff96003cd775b02490907a28b9772 0 128 0x93fb07636bb6180d7b1fca1a26344913553c1543f451d94b42fc4f5cf4da455239d5fe5ed59cb5634ffc8c194987496d640fb86b17b8746943e9397e67438804384b8f19facf26701f0e1a38d092e9245cc78d3500915926d41957197f350a34073c5a3ff57d5312d229c8349508042937eff96003cd775b02490907a28b9772 (by decide) rfl) (slice_packed 128 0x5ebb3739cddff67f0e68987ba338af55c82d300e1cb1ff7a48691b2b30503d6578c7ba154c372f5fd9c84075b9daad5778415b4234dd717c93a18e5c3036fb79f9702138534fc65f6bbbb2169376f270187b134dd5d1f50c4341d54664c4972d4e74756af206a2581cc91036e9407e64b435f45119cea458248425067967205e 0 128 0x5ebb3739cddff67f0e68987ba338af55c82d300e1cb1ff7a48691b2b30503d6578c7ba154c372f5fd9c84075b9daad5778415b4234dd717c93a18e5c3036fb79f9702138534fc65f6bbbb2169376f270187b134dd5d1f50c4341d54664c4972d4e74756af206a2581cc91036e9407e64b435f45119cea458248425067967205e (by decide) rfl))))) ((slice_cat_left _ _ 0 65 (by decide)).trans ((slice_cat_left _ _ 0 65 (by decide)).trans (slice_packed 128 0x5a603aa24031488548e856e627887d768f9c3c7799225b891ac84214690e67474cab3ff8b2ba04ed2f042e58ff991fef4512614afb802d345d2c0000021c021af1c6a61c41ce4f6d92f0573247389f1e05482d064fe2f7364990d2527cf36e097f00ca084e89e9662dc69324410b0d60ef7804327940e930febaaf4135aba832 0 65 0x1af1c6a61c41ce4f6d92f0573247389f1e05482d064fe2f7364990d2527cf36e097f00ca084e89e9662dc69324410b0d60ef7804327940e930febaaf4135aba832 (by decide) rfl)))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 37) (n := 91) (k := 128) (x := 0x7b65b01d6b4fce52f13ada2f80aab971a2ed054e4033f400a42aec395c0c7c296ab99f11ec79e1352c3cfe33d85e86251935702c10db37688d9ad712090b3b74708ddc4c53c0492fa483d133685d512871e015345a21d565f3db01098a44921bf627020ca9b5cf2175c5565f0b3ef5631372f11f8806ab6fc1153e5953038673) (lo := 0x98a44921bf627020ca9b5cf2175c5565f0b3ef5631372f11f8806ab6fc1153e5953038673) (hi := 0x7b65b01d6b4fce52f13ada2f80aab971a2ed054e4033f400a42aec395c0c7c296ab99f11ec79e1352c3cfe33d85e86251935702c10db37688d9ad712090b3b74708ddc4c53c0492fa483d133685d512871e015345a21d565f3db01) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0xaa317e202a76865ad9655e4695e9b7255cacf73d1f2d7d53135eda1974750163f6140250dd420b6f77c12b7f4bb78f348ecd0c72c553bd69bf2efb09e4ed1b0e1c7bfa6599418d6844885578d4a6e222c162d734de22e177267f43) (y := 0x98a44921bf627020ca9b5cf2175c5565f0b3ef5631372f11f8806ab6fc1153e5953038673) (z := 0x98a44921bf627020ca9b5cf2175c5565f0b3ef5631372f11f8806ab6fc1153e5953038673aa317e202a76865ad9655e4695e9b7255cacf73d1f2d7d53135eda1974750163f6140250dd420b6f77c12b7f4bb78f348ecd0c72c553bd69bf2efb09e4ed1b0e1c7bfa6599418d6844885578d4a6e222c162d734de22e177267f43) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 37) (n := 91) (k := 128) (x := 0x93fb07636bb6180d7b1fca1a26344913553c1543f451d94b42fc4f5cf4da455239d5fe5ed59cb5634ffc8c194987496d640fb86b17b8746943e9397e67438804384b8f19facf26701f0e1a38d092e9245cc78d3500915926d41957197f350a34073c5a3ff57d5312d229c8349508042937eff96003cd775b02490907a28b9772) (lo := 0x197f350a34073c5a3ff57d5312d229c8349508042937eff96003cd775b02490907a28b9772) (hi := 0x93fb07636bb6180d7b1fca1a26344913553c1543f451d94b42fc4f5cf4da455239d5fe5ed59cb5634ffc8c194987496d640fb86b17b8746943e9397e67438804384b8f19facf26701f0e1a38d092e9245cc78d3500915926d41957) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0x7b65b01d6b4fce52f13ada2f80aab971a2ed054e4033f400a42aec395c0c7c296ab99f11ec79e1352c3cfe33d85e86251935702c10db37688d9ad712090b3b74708ddc4c53c0492fa483d133685d512871e015345a21d565f3db01) (y := 0x197f350a34073c5a3ff57d5312d229c8349508042937eff96003cd775b02490907a28b9772) (z := 0x197f350a34073c5a3ff57d5312d229c8349508042937eff96003cd775b02490907a28b97727b65b01d6b4fce52f13ada2f80aab971a2ed054e4033f400a42aec395c0c7c296ab99f11ec79e1352c3cfe33d85e86251935702c10db37688d9ad712090b3b74708ddc4c53c0492fa483d133685d512871e015345a21d565f3db01) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 37) (n := 91) (k := 128) (x := 0x5ebb3739cddff67f0e68987ba338af55c82d300e1cb1ff7a48691b2b30503d6578c7ba154c372f5fd9c84075b9daad5778415b4234dd717c93a18e5c3036fb79f9702138534fc65f6bbbb2169376f270187b134dd5d1f50c4341d54664c4972d4e74756af206a2581cc91036e9407e64b435f45119cea458248425067967205e) (lo := 0x4664c4972d4e74756af206a2581cc91036e9407e64b435f45119cea458248425067967205e) (hi := 0x5ebb3739cddff67f0e68987ba338af55c82d300e1cb1ff7a48691b2b30503d6578c7ba154c372f5fd9c84075b9daad5778415b4234dd717c93a18e5c3036fb79f9702138534fc65f6bbbb2169376f270187b134dd5d1f50c4341d5) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0x93fb07636bb6180d7b1fca1a26344913553c1543f451d94b42fc4f5cf4da455239d5fe5ed59cb5634ffc8c194987496d640fb86b17b8746943e9397e67438804384b8f19facf26701f0e1a38d092e9245cc78d3500915926d41957) (y := 0x4664c4972d4e74756af206a2581cc91036e9407e64b435f45119cea458248425067967205e) (z := 0x4664c4972d4e74756af206a2581cc91036e9407e64b435f45119cea458248425067967205e93fb07636bb6180d7b1fca1a26344913553c1543f451d94b42fc4f5cf4da455239d5fe5ed59cb5634ffc8c194987496d640fb86b17b8746943e9397e67438804384b8f19facf26701f0e1a38d092e9245cc78d3500915926d41957) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 37) (n := 28) (k := 65) (x := 0x1af1c6a61c41ce4f6d92f0573247389f1e05482d064fe2f7364990d2527cf36e097f00ca084e89e9662dc69324410b0d60ef7804327940e930febaaf4135aba832) (lo := 0x527cf36e097f00ca084e89e9662dc69324410b0d60ef7804327940e930febaaf4135aba832) (hi := 0x1af1c6a61c41ce4f6d92f0573247389f1e05482d064fe2f7364990d2) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0x5ebb3739cddff67f0e68987ba338af55c82d300e1cb1ff7a48691b2b30503d6578c7ba154c372f5fd9c84075b9daad5778415b4234dd717c93a18e5c3036fb79f9702138534fc65f6bbbb2169376f270187b134dd5d1f50c4341d5) (y := 0x527cf36e097f00ca084e89e9662dc69324410b0d60ef7804327940e930febaaf4135aba832) (z := 0x527cf36e097f00ca084e89e9662dc69324410b0d60ef7804327940e930febaaf4135aba8325ebb3739cddff67f0e68987ba338af55c82d300e1cb1ff7a48691b2b30503d6578c7ba154c372f5fd9c84075b9daad5778415b4234dd717c93a18e5c3036fb79f9702138534fc65f6bbbb2169376f270187b134dd5d1f50c4341d5) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_24 : frameBytes wProof withdrawalClaims 24 = some wFrame_24 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_24 24 540 [2] (by decide) wPieces_24 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 24 = 4000 by decide]
    have h1 : slice wProof 4000 5 = (Blob.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 4000 5 (by decide)).trans ((slice_cat_left _ _ 4000 5 (by decide)).trans ((slice_cat_left _ _ 4000 5 (by decide)).trans ((slice_cat_right_eq _ _ 4000 5 32 (by decide) (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans (slice_packed 128 0xaa317e202a76865ad9655e4695e9b7255cacf73d1f2d7d53135eda1974750163f6140250dd420b6f77c12b7f4bb78f348ecd0c72c553bd69bf2efb09e4ed1b0e1c7bfa6599418d6844885578d4a6e222c162d734de22e177267f430000021c02432b3d0b2dd9e7dd6ff2789c0d441c5b2280ce3808cbb4ef70b344be046a95ee 32 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_24; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_24; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x98a44921bf627020ca9b5cf2175c5565f0b3ef5631372f11f8806ab6fc1153e5953038673aa317e202a76865ad9655e4695e9b7255cacf73d1f2d7d53135eda1974750163f6140250dd420b6f77c12b7f4bb78f348ecd0c72c553bd69bf2efb09e4ed1b0e1c7bfa6599418d6844885578d4a6e222c162d734de22e177267f43 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x197f350a34073c5a3ff57d5312d229c8349508042937eff96003cd775b02490907a28b97727b65b01d6b4fce52f13ada2f80aab971a2ed054e4033f400a42aec395c0c7c296ab99f11ec79e1352c3cfe33d85e86251935702c10db37688d9ad712090b3b74708ddc4c53c0492fa483d133685d512871e015345a21d565f3db01 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x4664c4972d4e74756af206a2581cc91036e9407e64b435f45119cea458248425067967205e93fb07636bb6180d7b1fca1a26344913553c1543f451d94b42fc4f5cf4da455239d5fe5ed59cb5634ffc8c194987496d640fb86b17b8746943e9397e67438804384b8f19facf26701f0e1a38d092e9245cc78d3500915926d41957 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x527cf36e097f00ca084e89e9662dc69324410b0d60ef7804327940e930febaaf4135aba8325ebb3739cddff67f0e68987ba338af55c82d300e1cb1ff7a48691b2b30503d6578c7ba154c372f5fd9c84075b9daad5778415b4234dd717c93a18e5c3036fb79f9702138534fc65f6bbbb2169376f270187b134dd5d1f50c4341d5 (by decide)) (wordsOK_packed 7 0x1af1c6a61c41ce4f6d92f0573247389f1e05482d064fe2f7364990d2 (by decide))))))
theorem wFrame_len_24 : (wFrame_24).length = 547 := by
  unfold wFrame_24 wBody_24
  simp [le32, Blob.Sized_size]
theorem wFrame_sig_24 :
    (wFrame_24)[0]?.getD 0 = 0 ∧ (wFrame_24)[1]?.getD 0 = 184 ∧
    (wFrame_24)[2]?.getD 0 = 2 ∧ (wFrame_24)[3]?.getD 0 = 28 ∧
    (wFrame_24)[56]?.getD 0 = 193 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_24 wBody_24
  have hpre : ([0, 184] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x98a44921bf627020ca9b5cf2175c5565f0b3ef5631372f11f8806ab6fc1153e5953038673aa317e202a76865ad9655e4695e9b7255cacf73d1f2d7d53135eda1974750163f6140250dd420b6f77c12b7f4bb78f348ecd0c72c553bd69bf2efb09e4ed1b0e1c7bfa6599418d6844885578d4a6e222c162d734de22e177267f43 49]; decide

def wBody_25 : Bytes := ((Blob.packed 128 0x67a733ed5638debe4c2eea3801bfd4055678d8af05651326654ac00f7ae9a6767f5e6a3827323efe1be86d5b5bb9f9711bd460f9371395e2448cfb5273a124b8320b120668ca5a603aa24031488548e856e627887d768f9c3c7799225b891ac84214690e67474cab3ff8b2ba04ed2f042e58ff991fef4512614afb802d345d2c).data ++ ((Blob.packed 128 0x4a83d8013b60b1da3ebf0552526e69fe7fe2cf647b5f6cc35572e64e19899d8046b0ec7439c8c92e4c7f54e2788459f54617661f69cb194443455e4b57951fac18a0cd33781641df29506906719bde9405aa85115c812cde1d748f885af2c7cb5d5d54746eb438ac734e41186f41e78c23087b6d37cc1ad37def7dfa1137f3f1).data ++ ((Blob.packed 128 0x49a436342f2b3ae034d0361e36ccabf3282c417161ee58a30eb616a26e5119305f33cf6115cc7d261cad167f44c3cd3f026f6fa61865ef6e0c21eb5c78238304733fa0a84c30c9494d8dd9531aded4393f1fe93e1e6486971295a8f67319fc8b5e8f99887c1074d258521a41162a2dcd153986ed6bbd520c1764e2562d47daa4).data ++ ((Blob.packed 128 0x57b0ec8b509de1d9490909ce22326f1b05f017447abfe6fc4f2bcb7a13b058b520041dfd7ecdc8344bdf11180bccf841399f9e9801fb08bc3360699313848e5f44be44b00db28b4f20082cf71f3077d5788eac557698cce41e14ee0573a46a59514880c40ccd7ef73225e8af722ee0f01690928d03e6a60274311aec5c8583fe).data ++ (Blob.packed 28 0x7ca314ee2a9eb23e0056250465b15c2b240c81e12a4582ed004e50ed).data))))
def wFrame_25 : Bytes := [0, 185] ++ ([2] ++ le32 540) ++ wBody_25
theorem wPieces_25 : Sequential.pieces wProof withdrawalClaims 25 540 = wBody_25 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 25 540 = slice x 4550 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_25
  refine (((slice_cat_left _ _ 4550 540 (by decide)).trans ((slice_cat_left _ _ 4550 540 (by decide)).trans ((slice_cat_left _ _ 4550 540 (by decide)).trans ((slice_cat_right_eq _ _ 4550 540 582 (by decide) (by decide)).trans ((slice_cat_left _ _ 582 540 (by decide)).trans ((slice_cat_split_eq _ _ 582 540 442 98 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 582 442 70 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 70 442 186 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 70 186 58 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x5a603aa24031488548e856e627887d768f9c3c7799225b891ac84214690e67474cab3ff8b2ba04ed2f042e58ff991fef4512614afb802d345d2c0000021c021af1c6a61c41ce4f6d92f0573247389f1e05482d064fe2f7364990d2527cf36e097f00ca084e89e9662dc69324410b0d60ef7804327940e930febaaf4135aba832 70 58 0x5a603aa24031488548e856e627887d768f9c3c7799225b891ac84214690e67474cab3ff8b2ba04ed2f042e58ff991fef4512614afb802d345d2c (by decide) rfl) (slice_packed 128 0x41df29506906719bde9405aa85115c812cde1d748f885af2c7cb5d5d54746eb438ac734e41186f41e78c23087b6d37cc1ad37def7dfa1137f3f167a733ed5638debe4c2eea3801bfd4055678d8af05651326654ac00f7ae9a6767f5e6a3827323efe1be86d5b5bb9f9711bd460f9371395e2448cfb5273a124b8320b120668ca 0 128 0x41df29506906719bde9405aa85115c812cde1d748f885af2c7cb5d5d54746eb438ac734e41186f41e78c23087b6d37cc1ad37def7dfa1137f3f167a733ed5638debe4c2eea3801bfd4055678d8af05651326654ac00f7ae9a6767f5e6a3827323efe1be86d5b5bb9f9711bd460f9371395e2448cfb5273a124b8320b120668ca (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xc9494d8dd9531aded4393f1fe93e1e6486971295a8f67319fc8b5e8f99887c1074d258521a41162a2dcd153986ed6bbd520c1764e2562d47daa44a83d8013b60b1da3ebf0552526e69fe7fe2cf647b5f6cc35572e64e19899d8046b0ec7439c8c92e4c7f54e2788459f54617661f69cb194443455e4b57951fac18a0cd337816 0 128 0xc9494d8dd9531aded4393f1fe93e1e6486971295a8f67319fc8b5e8f99887c1074d258521a41162a2dcd153986ed6bbd520c1764e2562d47daa44a83d8013b60b1da3ebf0552526e69fe7fe2cf647b5f6cc35572e64e19899d8046b0ec7439c8c92e4c7f54e2788459f54617661f69cb194443455e4b57951fac18a0cd337816 (by decide) rfl) (slice_packed 128 0x8b4f20082cf71f3077d5788eac557698cce41e14ee0573a46a59514880c40ccd7ef73225e8af722ee0f01690928d03e6a60274311aec5c8583fe49a436342f2b3ae034d0361e36ccabf3282c417161ee58a30eb616a26e5119305f33cf6115cc7d261cad167f44c3cd3f026f6fa61865ef6e0c21eb5c78238304733fa0a84c30 0 128 0x8b4f20082cf71f3077d5788eac557698cce41e14ee0573a46a59514880c40ccd7ef73225e8af722ee0f01690928d03e6a60274311aec5c8583fe49a436342f2b3ae034d0361e36ccabf3282c417161ee58a30eb616a26e5119305f33cf6115cc7d261cad167f44c3cd3f026f6fa61865ef6e0c21eb5c78238304733fa0a84c30 (by decide) rfl)))))) ((slice_cat_left _ _ 0 98 (by decide)).trans ((slice_cat_left _ _ 0 98 (by decide)).trans ((slice_cat_left _ _ 0 98 (by decide)).trans (slice_packed 128 0x7d38c1dce5629e646a06d358090f3128d1326bdda52a02c40f0000021c027ca314ee2a9eb23e0056250465b15c2b240c81e12a4582ed004e50ed57b0ec8b509de1d9490909ce22326f1b05f017447abfe6fc4f2bcb7a13b058b520041dfd7ecdc8344bdf11180bccf841399f9e9801fb08bc3360699313848e5f44be44b00db2 0 98 0x7ca314ee2a9eb23e0056250465b15c2b240c81e12a4582ed004e50ed57b0ec8b509de1d9490909ce22326f1b05f017447abfe6fc4f2bcb7a13b058b520041dfd7ecdc8344bdf11180bccf841399f9e9801fb08bc3360699313848e5f44be44b00db2 (by decide) rfl)))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 70) (n := 58) (k := 128) (x := 0x41df29506906719bde9405aa85115c812cde1d748f885af2c7cb5d5d54746eb438ac734e41186f41e78c23087b6d37cc1ad37def7dfa1137f3f167a733ed5638debe4c2eea3801bfd4055678d8af05651326654ac00f7ae9a6767f5e6a3827323efe1be86d5b5bb9f9711bd460f9371395e2448cfb5273a124b8320b120668ca) (lo := 0x67a733ed5638debe4c2eea3801bfd4055678d8af05651326654ac00f7ae9a6767f5e6a3827323efe1be86d5b5bb9f9711bd460f9371395e2448cfb5273a124b8320b120668ca) (hi := 0x41df29506906719bde9405aa85115c812cde1d748f885af2c7cb5d5d54746eb438ac734e41186f41e78c23087b6d37cc1ad37def7dfa1137f3f1) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0x5a603aa24031488548e856e627887d768f9c3c7799225b891ac84214690e67474cab3ff8b2ba04ed2f042e58ff991fef4512614afb802d345d2c) (y := 0x67a733ed5638debe4c2eea3801bfd4055678d8af05651326654ac00f7ae9a6767f5e6a3827323efe1be86d5b5bb9f9711bd460f9371395e2448cfb5273a124b8320b120668ca) (z := 0x67a733ed5638debe4c2eea3801bfd4055678d8af05651326654ac00f7ae9a6767f5e6a3827323efe1be86d5b5bb9f9711bd460f9371395e2448cfb5273a124b8320b120668ca5a603aa24031488548e856e627887d768f9c3c7799225b891ac84214690e67474cab3ff8b2ba04ed2f042e58ff991fef4512614afb802d345d2c) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 70) (n := 58) (k := 128) (x := 0xc9494d8dd9531aded4393f1fe93e1e6486971295a8f67319fc8b5e8f99887c1074d258521a41162a2dcd153986ed6bbd520c1764e2562d47daa44a83d8013b60b1da3ebf0552526e69fe7fe2cf647b5f6cc35572e64e19899d8046b0ec7439c8c92e4c7f54e2788459f54617661f69cb194443455e4b57951fac18a0cd337816) (lo := 0x4a83d8013b60b1da3ebf0552526e69fe7fe2cf647b5f6cc35572e64e19899d8046b0ec7439c8c92e4c7f54e2788459f54617661f69cb194443455e4b57951fac18a0cd337816) (hi := 0xc9494d8dd9531aded4393f1fe93e1e6486971295a8f67319fc8b5e8f99887c1074d258521a41162a2dcd153986ed6bbd520c1764e2562d47daa4) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0x41df29506906719bde9405aa85115c812cde1d748f885af2c7cb5d5d54746eb438ac734e41186f41e78c23087b6d37cc1ad37def7dfa1137f3f1) (y := 0x4a83d8013b60b1da3ebf0552526e69fe7fe2cf647b5f6cc35572e64e19899d8046b0ec7439c8c92e4c7f54e2788459f54617661f69cb194443455e4b57951fac18a0cd337816) (z := 0x4a83d8013b60b1da3ebf0552526e69fe7fe2cf647b5f6cc35572e64e19899d8046b0ec7439c8c92e4c7f54e2788459f54617661f69cb194443455e4b57951fac18a0cd33781641df29506906719bde9405aa85115c812cde1d748f885af2c7cb5d5d54746eb438ac734e41186f41e78c23087b6d37cc1ad37def7dfa1137f3f1) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 70) (n := 58) (k := 128) (x := 0x8b4f20082cf71f3077d5788eac557698cce41e14ee0573a46a59514880c40ccd7ef73225e8af722ee0f01690928d03e6a60274311aec5c8583fe49a436342f2b3ae034d0361e36ccabf3282c417161ee58a30eb616a26e5119305f33cf6115cc7d261cad167f44c3cd3f026f6fa61865ef6e0c21eb5c78238304733fa0a84c30) (lo := 0x49a436342f2b3ae034d0361e36ccabf3282c417161ee58a30eb616a26e5119305f33cf6115cc7d261cad167f44c3cd3f026f6fa61865ef6e0c21eb5c78238304733fa0a84c30) (hi := 0x8b4f20082cf71f3077d5788eac557698cce41e14ee0573a46a59514880c40ccd7ef73225e8af722ee0f01690928d03e6a60274311aec5c8583fe) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0xc9494d8dd9531aded4393f1fe93e1e6486971295a8f67319fc8b5e8f99887c1074d258521a41162a2dcd153986ed6bbd520c1764e2562d47daa4) (y := 0x49a436342f2b3ae034d0361e36ccabf3282c417161ee58a30eb616a26e5119305f33cf6115cc7d261cad167f44c3cd3f026f6fa61865ef6e0c21eb5c78238304733fa0a84c30) (z := 0x49a436342f2b3ae034d0361e36ccabf3282c417161ee58a30eb616a26e5119305f33cf6115cc7d261cad167f44c3cd3f026f6fa61865ef6e0c21eb5c78238304733fa0a84c30c9494d8dd9531aded4393f1fe93e1e6486971295a8f67319fc8b5e8f99887c1074d258521a41162a2dcd153986ed6bbd520c1764e2562d47daa4) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 70) (n := 28) (k := 98) (x := 0x7ca314ee2a9eb23e0056250465b15c2b240c81e12a4582ed004e50ed57b0ec8b509de1d9490909ce22326f1b05f017447abfe6fc4f2bcb7a13b058b520041dfd7ecdc8344bdf11180bccf841399f9e9801fb08bc3360699313848e5f44be44b00db2) (lo := 0x57b0ec8b509de1d9490909ce22326f1b05f017447abfe6fc4f2bcb7a13b058b520041dfd7ecdc8344bdf11180bccf841399f9e9801fb08bc3360699313848e5f44be44b00db2) (hi := 0x7ca314ee2a9eb23e0056250465b15c2b240c81e12a4582ed004e50ed) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0x8b4f20082cf71f3077d5788eac557698cce41e14ee0573a46a59514880c40ccd7ef73225e8af722ee0f01690928d03e6a60274311aec5c8583fe) (y := 0x57b0ec8b509de1d9490909ce22326f1b05f017447abfe6fc4f2bcb7a13b058b520041dfd7ecdc8344bdf11180bccf841399f9e9801fb08bc3360699313848e5f44be44b00db2) (z := 0x57b0ec8b509de1d9490909ce22326f1b05f017447abfe6fc4f2bcb7a13b058b520041dfd7ecdc8344bdf11180bccf841399f9e9801fb08bc3360699313848e5f44be44b00db28b4f20082cf71f3077d5788eac557698cce41e14ee0573a46a59514880c40ccd7ef73225e8af722ee0f01690928d03e6a60274311aec5c8583fe) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_25 : frameBytes wProof withdrawalClaims 25 = some wFrame_25 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_25 25 540 [2] (by decide) wPieces_25 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 25 = 4545 by decide]
    have h1 : slice wProof 4545 5 = (Blob.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 4545 5 (by decide)).trans ((slice_cat_left _ _ 4545 5 (by decide)).trans ((slice_cat_left _ _ 4545 5 (by decide)).trans ((slice_cat_right_eq _ _ 4545 5 577 (by decide) (by decide)).trans ((slice_cat_left _ _ 577 5 (by decide)).trans ((slice_cat_left _ _ 577 5 (by decide)).trans ((slice_cat_right_eq _ _ 577 5 65 (by decide) (by decide)).trans ((slice_cat_left _ _ 65 5 (by decide)).trans ((slice_cat_left _ _ 65 5 (by decide)).trans (slice_packed 128 0x5a603aa24031488548e856e627887d768f9c3c7799225b891ac84214690e67474cab3ff8b2ba04ed2f042e58ff991fef4512614afb802d345d2c0000021c021af1c6a61c41ce4f6d92f0573247389f1e05482d064fe2f7364990d2527cf36e097f00ca084e89e9662dc69324410b0d60ef7804327940e930febaaf4135aba832 65 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_25; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_25; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x67a733ed5638debe4c2eea3801bfd4055678d8af05651326654ac00f7ae9a6767f5e6a3827323efe1be86d5b5bb9f9711bd460f9371395e2448cfb5273a124b8320b120668ca5a603aa24031488548e856e627887d768f9c3c7799225b891ac84214690e67474cab3ff8b2ba04ed2f042e58ff991fef4512614afb802d345d2c (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x4a83d8013b60b1da3ebf0552526e69fe7fe2cf647b5f6cc35572e64e19899d8046b0ec7439c8c92e4c7f54e2788459f54617661f69cb194443455e4b57951fac18a0cd33781641df29506906719bde9405aa85115c812cde1d748f885af2c7cb5d5d54746eb438ac734e41186f41e78c23087b6d37cc1ad37def7dfa1137f3f1 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x49a436342f2b3ae034d0361e36ccabf3282c417161ee58a30eb616a26e5119305f33cf6115cc7d261cad167f44c3cd3f026f6fa61865ef6e0c21eb5c78238304733fa0a84c30c9494d8dd9531aded4393f1fe93e1e6486971295a8f67319fc8b5e8f99887c1074d258521a41162a2dcd153986ed6bbd520c1764e2562d47daa4 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x57b0ec8b509de1d9490909ce22326f1b05f017447abfe6fc4f2bcb7a13b058b520041dfd7ecdc8344bdf11180bccf841399f9e9801fb08bc3360699313848e5f44be44b00db28b4f20082cf71f3077d5788eac557698cce41e14ee0573a46a59514880c40ccd7ef73225e8af722ee0f01690928d03e6a60274311aec5c8583fe (by decide)) (wordsOK_packed 7 0x7ca314ee2a9eb23e0056250465b15c2b240c81e12a4582ed004e50ed (by decide))))))
theorem wFrame_len_25 : (wFrame_25).length = 547 := by
  unfold wFrame_25 wBody_25
  simp [le32, Blob.Sized_size]
theorem wFrame_sig_25 :
    (wFrame_25)[0]?.getD 0 = 0 ∧ (wFrame_25)[1]?.getD 0 = 185 ∧
    (wFrame_25)[2]?.getD 0 = 2 ∧ (wFrame_25)[3]?.getD 0 = 28 ∧
    (wFrame_25)[56]?.getD 0 = 72 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_25 wBody_25
  have hpre : ([0, 185] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x67a733ed5638debe4c2eea3801bfd4055678d8af05651326654ac00f7ae9a6767f5e6a3827323efe1be86d5b5bb9f9711bd460f9371395e2448cfb5273a124b8320b120668ca5a603aa24031488548e856e627887d768f9c3c7799225b891ac84214690e67474cab3ff8b2ba04ed2f042e58ff991fef4512614afb802d345d2c 49]; decide

def wBody_26 : Bytes := ((Blob.packed 128 0x1fddaccb757269611b35895567a32839008b571757eb67f939816d1b5f0d8c1b6b06e3d0772cda903947003b567cae471d9b9b084777fbfc5715a8cd24e9f92904064923041cac13386ba9666701b32851b91ee87eb62b3663935e39397db08e43d066541623557d38c1dce5629e646a06d358090f3128d1326bdda52a02c40f).data ++ ((Blob.packed 128 0x1c0da97d58a6530c4e60233e6199dae8230250ab57a6e3070a6aa1be11501906061017602876147727452bed2497816b45a58a7168145c1a1b44dd317605be1979e1d68c56f8a0be4aa7ff4e1a1a8bdc4e4827dd1dd7b9ca0796e0af4477c0ff1c4c6a71612ca9a64cb4516b417620a847c380321ed0b3273e36ba8336296e6e).data ++ ((Blob.packed 128 0x36be04303104d4645c997bb66a74c12b032f5fb613f7f68772d98cd60bbf52b711c06a27353124c97f7d06147dd310ea4e2a9be85f81c6714c844ea967e69f412f3f187d3acf1f072600d6777ebea0be5acbc14f297fd12c133943212a3b83da202dea4d45cd4bce037296a46f34223526b386e338e0a1b86ac74db0319b7ed8).data ++ ((Blob.packed 128 0x6ebbd1f9564a5c070db843ca29255e016a0a91f801f322f1700629f16e691ee5639f614863f3125b2d99860e5d1d0822772c13735c5b09eb44dd356429381cab32c24d824619e8f6334726fb1076a0902a22b1783dd1d1e41ae5844f3351fd4d54a00f8d662342ee24f3210967df2e0f1284b993329d37983a0886ab452232ae).data ++ (Blob.packed 28 0x2e9da3ba02900076498da07d2bc7dd88289835d105acd1240b071452).data))))
def wFrame_26 : Bytes := [0, 186] ++ ([2] ++ le32 540) ++ wBody_26
theorem wPieces_26 : Sequential.pieces wProof withdrawalClaims 26 540 = wBody_26 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 26 540 = slice x 5095 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_26
  refine (((slice_cat_left _ _ 5095 540 (by decide)).trans ((slice_cat_left _ _ 5095 540 (by decide)).trans ((slice_cat_left _ _ 5095 540 (by decide)).trans ((slice_cat_right_eq _ _ 5095 540 1127 (by decide) (by decide)).trans ((slice_cat_left _ _ 1127 540 (by decide)).trans ((slice_cat_right_eq _ _ 1127 540 103 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 103 540 409 131 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 103 409 153 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 103 153 25 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x7d38c1dce5629e646a06d358090f3128d1326bdda52a02c40f0000021c027ca314ee2a9eb23e0056250465b15c2b240c81e12a4582ed004e50ed57b0ec8b509de1d9490909ce22326f1b05f017447abfe6fc4f2bcb7a13b058b520041dfd7ecdc8344bdf11180bccf841399f9e9801fb08bc3360699313848e5f44be44b00db2 103 25 0x7d38c1dce5629e646a06d358090f3128d1326bdda52a02c40f (by decide) rfl) (slice_packed 128 0xa64cb4516b417620a847c380321ed0b3273e36ba8336296e6e1fddaccb757269611b35895567a32839008b571757eb67f939816d1b5f0d8c1b6b06e3d0772cda903947003b567cae471d9b9b084777fbfc5715a8cd24e9f92904064923041cac13386ba9666701b32851b91ee87eb62b3663935e39397db08e43d06654162355 0 128 0xa64cb4516b417620a847c380321ed0b3273e36ba8336296e6e1fddaccb757269611b35895567a32839008b571757eb67f939816d1b5f0d8c1b6b06e3d0772cda903947003b567cae471d9b9b084777fbfc5715a8cd24e9f92904064923041cac13386ba9666701b32851b91ee87eb62b3663935e39397db08e43d06654162355 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xce037296a46f34223526b386e338e0a1b86ac74db0319b7ed81c0da97d58a6530c4e60233e6199dae8230250ab57a6e3070a6aa1be11501906061017602876147727452bed2497816b45a58a7168145c1a1b44dd317605be1979e1d68c56f8a0be4aa7ff4e1a1a8bdc4e4827dd1dd7b9ca0796e0af4477c0ff1c4c6a71612ca9 0 128 0xce037296a46f34223526b386e338e0a1b86ac74db0319b7ed81c0da97d58a6530c4e60233e6199dae8230250ab57a6e3070a6aa1be11501906061017602876147727452bed2497816b45a58a7168145c1a1b44dd317605be1979e1d68c56f8a0be4aa7ff4e1a1a8bdc4e4827dd1dd7b9ca0796e0af4477c0ff1c4c6a71612ca9 (by decide) rfl) (slice_packed 128 0xee24f3210967df2e0f1284b993329d37983a0886ab452232ae36be04303104d4645c997bb66a74c12b032f5fb613f7f68772d98cd60bbf52b711c06a27353124c97f7d06147dd310ea4e2a9be85f81c6714c844ea967e69f412f3f187d3acf1f072600d6777ebea0be5acbc14f297fd12c133943212a3b83da202dea4d45cd4b 0 128 0xee24f3210967df2e0f1284b993329d37983a0886ab452232ae36be04303104d4645c997bb66a74c12b032f5fb613f7f68772d98cd60bbf52b711c06a27353124c97f7d06147dd310ea4e2a9be85f81c6714c844ea967e69f412f3f187d3acf1f072600d6777ebea0be5acbc14f297fd12c133943212a3b83da202dea4d45cd4b (by decide) rfl))))) ((slice_cat_left _ _ 0 131 (by decide)).trans ((slice_cat_split_eq _ _ 0 131 128 3 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xba02900076498da07d2bc7dd88289835d105acd1240b0714526ebbd1f9564a5c070db843ca29255e016a0a91f801f322f1700629f16e691ee5639f614863f3125b2d99860e5d1d0822772c13735c5b09eb44dd356429381cab32c24d824619e8f6334726fb1076a0902a22b1783dd1d1e41ae5844f3351fd4d54a00f8d662342 0 128 0xba02900076498da07d2bc7dd88289835d105acd1240b0714526ebbd1f9564a5c070db843ca29255e016a0a91f801f322f1700629f16e691ee5639f614863f3125b2d99860e5d1d0822772c13735c5b09eb44dd356429381cab32c24d824619e8f6334726fb1076a0902a22b1783dd1d1e41ae5844f3351fd4d54a00f8d662342 (by decide) rfl) (slice_packed 128 0x2b329f5e69a7536f392bddcc1e2ce2e47017051122351386389fffde5c5767ce055a079f00f8c0315c84384a79ca1ec10fddfbdf77ce5d2d66b6ec143a62de92434c5d0d4850ec97285e1316639bab501fde27ff186e054c65c540ee4f1cabcf5937543007da23aa7a1f583e3d838b2e40729bc6262524e400000960032e9da3 0 3 0x2e9da3 (by decide) rfl))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0xa64cb4516b417620a847c380321ed0b3273e36ba8336296e6e1fddaccb757269611b35895567a32839008b571757eb67f939816d1b5f0d8c1b6b06e3d0772cda903947003b567cae471d9b9b084777fbfc5715a8cd24e9f92904064923041cac13386ba9666701b32851b91ee87eb62b3663935e39397db08e43d06654162355) (lo := 0x1fddaccb757269611b35895567a32839008b571757eb67f939816d1b5f0d8c1b6b06e3d0772cda903947003b567cae471d9b9b084777fbfc5715a8cd24e9f92904064923041cac13386ba9666701b32851b91ee87eb62b3663935e39397db08e43d06654162355) (hi := 0xa64cb4516b417620a847c380321ed0b3273e36ba8336296e6e) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0x7d38c1dce5629e646a06d358090f3128d1326bdda52a02c40f) (y := 0x1fddaccb757269611b35895567a32839008b571757eb67f939816d1b5f0d8c1b6b06e3d0772cda903947003b567cae471d9b9b084777fbfc5715a8cd24e9f92904064923041cac13386ba9666701b32851b91ee87eb62b3663935e39397db08e43d06654162355) (z := 0x1fddaccb757269611b35895567a32839008b571757eb67f939816d1b5f0d8c1b6b06e3d0772cda903947003b567cae471d9b9b084777fbfc5715a8cd24e9f92904064923041cac13386ba9666701b32851b91ee87eb62b3663935e39397db08e43d066541623557d38c1dce5629e646a06d358090f3128d1326bdda52a02c40f) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0xce037296a46f34223526b386e338e0a1b86ac74db0319b7ed81c0da97d58a6530c4e60233e6199dae8230250ab57a6e3070a6aa1be11501906061017602876147727452bed2497816b45a58a7168145c1a1b44dd317605be1979e1d68c56f8a0be4aa7ff4e1a1a8bdc4e4827dd1dd7b9ca0796e0af4477c0ff1c4c6a71612ca9) (lo := 0x1c0da97d58a6530c4e60233e6199dae8230250ab57a6e3070a6aa1be11501906061017602876147727452bed2497816b45a58a7168145c1a1b44dd317605be1979e1d68c56f8a0be4aa7ff4e1a1a8bdc4e4827dd1dd7b9ca0796e0af4477c0ff1c4c6a71612ca9) (hi := 0xce037296a46f34223526b386e338e0a1b86ac74db0319b7ed8) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0xa64cb4516b417620a847c380321ed0b3273e36ba8336296e6e) (y := 0x1c0da97d58a6530c4e60233e6199dae8230250ab57a6e3070a6aa1be11501906061017602876147727452bed2497816b45a58a7168145c1a1b44dd317605be1979e1d68c56f8a0be4aa7ff4e1a1a8bdc4e4827dd1dd7b9ca0796e0af4477c0ff1c4c6a71612ca9) (z := 0x1c0da97d58a6530c4e60233e6199dae8230250ab57a6e3070a6aa1be11501906061017602876147727452bed2497816b45a58a7168145c1a1b44dd317605be1979e1d68c56f8a0be4aa7ff4e1a1a8bdc4e4827dd1dd7b9ca0796e0af4477c0ff1c4c6a71612ca9a64cb4516b417620a847c380321ed0b3273e36ba8336296e6e) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0xee24f3210967df2e0f1284b993329d37983a0886ab452232ae36be04303104d4645c997bb66a74c12b032f5fb613f7f68772d98cd60bbf52b711c06a27353124c97f7d06147dd310ea4e2a9be85f81c6714c844ea967e69f412f3f187d3acf1f072600d6777ebea0be5acbc14f297fd12c133943212a3b83da202dea4d45cd4b) (lo := 0x36be04303104d4645c997bb66a74c12b032f5fb613f7f68772d98cd60bbf52b711c06a27353124c97f7d06147dd310ea4e2a9be85f81c6714c844ea967e69f412f3f187d3acf1f072600d6777ebea0be5acbc14f297fd12c133943212a3b83da202dea4d45cd4b) (hi := 0xee24f3210967df2e0f1284b993329d37983a0886ab452232ae) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0xce037296a46f34223526b386e338e0a1b86ac74db0319b7ed8) (y := 0x36be04303104d4645c997bb66a74c12b032f5fb613f7f68772d98cd60bbf52b711c06a27353124c97f7d06147dd310ea4e2a9be85f81c6714c844ea967e69f412f3f187d3acf1f072600d6777ebea0be5acbc14f297fd12c133943212a3b83da202dea4d45cd4b) (z := 0x36be04303104d4645c997bb66a74c12b032f5fb613f7f68772d98cd60bbf52b711c06a27353124c97f7d06147dd310ea4e2a9be85f81c6714c844ea967e69f412f3f187d3acf1f072600d6777ebea0be5acbc14f297fd12c133943212a3b83da202dea4d45cd4bce037296a46f34223526b386e338e0a1b86ac74db0319b7ed8) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0xba02900076498da07d2bc7dd88289835d105acd1240b0714526ebbd1f9564a5c070db843ca29255e016a0a91f801f322f1700629f16e691ee5639f614863f3125b2d99860e5d1d0822772c13735c5b09eb44dd356429381cab32c24d824619e8f6334726fb1076a0902a22b1783dd1d1e41ae5844f3351fd4d54a00f8d662342) (lo := 0x6ebbd1f9564a5c070db843ca29255e016a0a91f801f322f1700629f16e691ee5639f614863f3125b2d99860e5d1d0822772c13735c5b09eb44dd356429381cab32c24d824619e8f6334726fb1076a0902a22b1783dd1d1e41ae5844f3351fd4d54a00f8d662342) (hi := 0xba02900076498da07d2bc7dd88289835d105acd1240b071452) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0xee24f3210967df2e0f1284b993329d37983a0886ab452232ae) (y := 0x6ebbd1f9564a5c070db843ca29255e016a0a91f801f322f1700629f16e691ee5639f614863f3125b2d99860e5d1d0822772c13735c5b09eb44dd356429381cab32c24d824619e8f6334726fb1076a0902a22b1783dd1d1e41ae5844f3351fd4d54a00f8d662342) (z := 0x6ebbd1f9564a5c070db843ca29255e016a0a91f801f322f1700629f16e691ee5639f614863f3125b2d99860e5d1d0822772c13735c5b09eb44dd356429381cab32c24d824619e8f6334726fb1076a0902a22b1783dd1d1e41ae5844f3351fd4d54a00f8d662342ee24f3210967df2e0f1284b993329d37983a0886ab452232ae) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_k (m := 25) (n := 3) (k := 28) (x := 0xba02900076498da07d2bc7dd88289835d105acd1240b071452) (y := 0x2e9da3) (z := 0x2e9da3ba02900076498da07d2bc7dd88289835d105acd1240b071452) rfl rfl).trans ?_
  rfl
theorem wFrameBytes_26 : frameBytes wProof withdrawalClaims 26 = some wFrame_26 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_26 26 540 [2] (by decide) wPieces_26 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 26 = 5090 by decide]
    have h1 : slice wProof 5090 5 = (Blob.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 5090 5 (by decide)).trans ((slice_cat_left _ _ 5090 5 (by decide)).trans ((slice_cat_left _ _ 5090 5 (by decide)).trans ((slice_cat_right_eq _ _ 5090 5 1122 (by decide) (by decide)).trans ((slice_cat_left _ _ 1122 5 (by decide)).trans ((slice_cat_right_eq _ _ 1122 5 98 (by decide) (by decide)).trans ((slice_cat_left _ _ 98 5 (by decide)).trans ((slice_cat_left _ _ 98 5 (by decide)).trans ((slice_cat_left _ _ 98 5 (by decide)).trans (slice_packed 128 0x7d38c1dce5629e646a06d358090f3128d1326bdda52a02c40f0000021c027ca314ee2a9eb23e0056250465b15c2b240c81e12a4582ed004e50ed57b0ec8b509de1d9490909ce22326f1b05f017447abfe6fc4f2bcb7a13b058b520041dfd7ecdc8344bdf11180bccf841399f9e9801fb08bc3360699313848e5f44be44b00db2 98 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_26; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_26; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x1fddaccb757269611b35895567a32839008b571757eb67f939816d1b5f0d8c1b6b06e3d0772cda903947003b567cae471d9b9b084777fbfc5715a8cd24e9f92904064923041cac13386ba9666701b32851b91ee87eb62b3663935e39397db08e43d066541623557d38c1dce5629e646a06d358090f3128d1326bdda52a02c40f (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x1c0da97d58a6530c4e60233e6199dae8230250ab57a6e3070a6aa1be11501906061017602876147727452bed2497816b45a58a7168145c1a1b44dd317605be1979e1d68c56f8a0be4aa7ff4e1a1a8bdc4e4827dd1dd7b9ca0796e0af4477c0ff1c4c6a71612ca9a64cb4516b417620a847c380321ed0b3273e36ba8336296e6e (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x36be04303104d4645c997bb66a74c12b032f5fb613f7f68772d98cd60bbf52b711c06a27353124c97f7d06147dd310ea4e2a9be85f81c6714c844ea967e69f412f3f187d3acf1f072600d6777ebea0be5acbc14f297fd12c133943212a3b83da202dea4d45cd4bce037296a46f34223526b386e338e0a1b86ac74db0319b7ed8 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x6ebbd1f9564a5c070db843ca29255e016a0a91f801f322f1700629f16e691ee5639f614863f3125b2d99860e5d1d0822772c13735c5b09eb44dd356429381cab32c24d824619e8f6334726fb1076a0902a22b1783dd1d1e41ae5844f3351fd4d54a00f8d662342ee24f3210967df2e0f1284b993329d37983a0886ab452232ae (by decide)) (wordsOK_packed 7 0x2e9da3ba02900076498da07d2bc7dd88289835d105acd1240b071452 (by decide))))))
theorem wFrame_len_26 : (wFrame_26).length = 547 := by
  unfold wFrame_26 wBody_26
  simp [le32, Blob.Sized_size]
theorem wFrame_sig_26 :
    (wFrame_26)[0]?.getD 0 = 0 ∧ (wFrame_26)[1]?.getD 0 = 186 ∧
    (wFrame_26)[2]?.getD 0 = 2 ∧ (wFrame_26)[3]?.getD 0 = 28 ∧
    (wFrame_26)[56]?.getD 0 = 179 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_26 wBody_26
  have hpre : ([0, 186] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x1fddaccb757269611b35895567a32839008b571757eb67f939816d1b5f0d8c1b6b06e3d0772cda903947003b567cae471d9b9b084777fbfc5715a8cd24e9f92904064923041cac13386ba9666701b32851b91ee87eb62b3663935e39397db08e43d066541623557d38c1dce5629e646a06d358090f3128d1326bdda52a02c40f 49]; decide

#print axioms wFrameBytes_26
end V2Model.B3Replay
