import d1replay.WProof

/-!
# W frame bodies, `frameBytes`, lengths, and `keySig` accessors (rows 0..26)
-/

namespace V2Model.D1Replay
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
    have h1 : slice wProof 48 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans (slice_packed 128 0x82915df991acb96e8a2a482236ae4d7ec985441b392a63b33f17387daf4dee2100000020010000000000000000000000000000000000000000fe768d7b1e13130bd4b6a2e96469f501ea96e9f8cd5f5220fdf61b2c0a8acb5600000000000000023446355349505341 48 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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
    have h1 : slice wProof 53 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans (slice_packed 128 0x82915df991acb96e8a2a482236ae4d7ec985441b392a63b33f17387daf4dee2100000020010000000000000000000000000000000000000000fe768d7b1e13130bd4b6a2e96469f501ea96e9f8cd5f5220fdf61b2c0a8acb5600000000000000023446355349505341 53 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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
    have h1 : slice wProof 58 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans (slice_packed 128 0x82915df991acb96e8a2a482236ae4d7ec985441b392a63b33f17387daf4dee2100000020010000000000000000000000000000000000000000fe768d7b1e13130bd4b6a2e96469f501ea96e9f8cd5f5220fdf61b2c0a8acb5600000000000000023446355349505341 58 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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
    have h1 : slice wProof 63 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans (slice_packed 128 0x82915df991acb96e8a2a482236ae4d7ec985441b392a63b33f17387daf4dee2100000020010000000000000000000000000000000000000000fe768d7b1e13130bd4b6a2e96469f501ea96e9f8cd5f5220fdf61b2c0a8acb5600000000000000023446355349505341 63 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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

def wBody_4 : Bytes := (D1Inst.T.packed 32 0x82915df991acb96e8a2a482236ae4d7ec985441b392a63b33f17387daf4dee21).data
def wFrame_4 : Bytes := [0, 164] ++ ([1] ++ le32 32) ++ wBody_4
theorem wPieces_4 : Sequential.pieces wProof withdrawalClaims 4 32 = wBody_4 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 4 32 = slice x 73 32 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_4
  refine (((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans (slice_packed 128 0x82915df991acb96e8a2a482236ae4d7ec985441b392a63b33f17387daf4dee2100000020010000000000000000000000000000000000000000fe768d7b1e13130bd4b6a2e96469f501ea96e9f8cd5f5220fdf61b2c0a8acb5600000000000000023446355349505341 73 32 0x82915df991acb96e8a2a482236ae4d7ec985441b392a63b33f17387daf4dee21 (by decide) rfl)))))))))).trans ?_
  rfl
theorem wFrameBytes_4 : frameBytes wProof withdrawalClaims 4 = some wFrame_4 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_4 4 32 [1] (by decide) wPieces_4 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 4 = 68 by decide]
    have h1 : slice wProof 68 5 = (D1Inst.T.packed 5 0x2001).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans (slice_packed 128 0x82915df991acb96e8a2a482236ae4d7ec985441b392a63b33f17387daf4dee2100000020010000000000000000000000000000000000000000fe768d7b1e13130bd4b6a2e96469f501ea96e9f8cd5f5220fdf61b2c0a8acb5600000000000000023446355349505341 68 5 0x2001 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([1] ++ le32 32) = (D1Inst.T.packed 5 0x2001).data :=
      eq_packed_of_check _ 5 0x2001 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_4; exact D1Inst.T.Sized.size _
  · intro h; exact absurd rfl h
theorem wFrame_len_4 : (wFrame_4).length = 39 := by
  unfold wFrame_4 wBody_4
  simp [le32, D1Inst.T.Sized.size]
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
    have h1 : slice wProof 105 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans (slice_packed 128 0x82915df991acb96e8a2a482236ae4d7ec985441b392a63b33f17387daf4dee2100000020010000000000000000000000000000000000000000fe768d7b1e13130bd4b6a2e96469f501ea96e9f8cd5f5220fdf61b2c0a8acb5600000000000000023446355349505341 105 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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
    have h1 : slice wProof 110 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans (slice_packed 128 0x82915df991acb96e8a2a482236ae4d7ec985441b392a63b33f17387daf4dee2100000020010000000000000000000000000000000000000000fe768d7b1e13130bd4b6a2e96469f501ea96e9f8cd5f5220fdf61b2c0a8acb5600000000000000023446355349505341 110 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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
    have h1 : slice wProof 115 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans (slice_packed 128 0x82915df991acb96e8a2a482236ae4d7ec985441b392a63b33f17387daf4dee2100000020010000000000000000000000000000000000000000fe768d7b1e13130bd4b6a2e96469f501ea96e9f8cd5f5220fdf61b2c0a8acb5600000000000000023446355349505341 115 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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
    have h1 : slice wProof 120 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans (slice_packed 128 0x82915df991acb96e8a2a482236ae4d7ec985441b392a63b33f17387daf4dee2100000020010000000000000000000000000000000000000000fe768d7b1e13130bd4b6a2e96469f501ea96e9f8cd5f5220fdf61b2c0a8acb5600000000000000023446355349505341 120 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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
    have h1 : slice wProof 125 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_split_eq _ _ 125 5 3 2 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x82915df991acb96e8a2a482236ae4d7ec985441b392a63b33f17387daf4dee2100000020010000000000000000000000000000000000000000fe768d7b1e13130bd4b6a2e96469f501ea96e9f8cd5f5220fdf61b2c0a8acb5600000000000000023446355349505341 125 3 0x0 (by decide) rfl) ((slice_cat_left _ _ 0 2 (by decide)).trans (slice_packed 128 0x959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b0000021c025e4425c63e04d0825778fbf500406dc140c0649500000014020000000000000000000000000000000000000000000000000000000000000000 0 2 0x0 (by decide) rfl)))))))))))).trans ?_
      refine (packed_append_k (m := 3) (n := 2) (k := 5) (x := 0x0) (y := 0x0) (z := 0x0) rfl rfl).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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
    have h1 : slice wProof 130 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_right_eq _ _ 130 5 2 (by decide) (by decide)).trans ((slice_cat_left _ _ 2 5 (by decide)).trans (slice_packed 128 0x959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b0000021c025e4425c63e04d0825778fbf500406dc140c0649500000014020000000000000000000000000000000000000000000000000000000000000000 2 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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
    have h1 : slice wProof 135 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_right_eq _ _ 135 5 7 (by decide) (by decide)).trans ((slice_cat_left _ _ 7 5 (by decide)).trans (slice_packed 128 0x959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b0000021c025e4425c63e04d0825778fbf500406dc140c0649500000014020000000000000000000000000000000000000000000000000000000000000000 7 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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
    have h1 : slice wProof 140 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_right_eq _ _ 140 5 12 (by decide) (by decide)).trans ((slice_cat_left _ _ 12 5 (by decide)).trans (slice_packed 128 0x959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b0000021c025e4425c63e04d0825778fbf500406dc140c0649500000014020000000000000000000000000000000000000000000000000000000000000000 12 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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
    have h1 : slice wProof 145 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_right_eq _ _ 145 5 17 (by decide) (by decide)).trans ((slice_cat_left _ _ 17 5 (by decide)).trans (slice_packed 128 0x959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b0000021c025e4425c63e04d0825778fbf500406dc140c0649500000014020000000000000000000000000000000000000000000000000000000000000000 17 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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
    have h1 : slice wProof 150 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_right_eq _ _ 150 5 22 (by decide) (by decide)).trans ((slice_cat_left _ _ 22 5 (by decide)).trans (slice_packed 128 0x959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b0000021c025e4425c63e04d0825778fbf500406dc140c0649500000014020000000000000000000000000000000000000000000000000000000000000000 22 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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
    have h1 : slice wProof 155 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_right_eq _ _ 155 5 27 (by decide) (by decide)).trans ((slice_cat_left _ _ 27 5 (by decide)).trans (slice_packed 128 0x959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b0000021c025e4425c63e04d0825778fbf500406dc140c0649500000014020000000000000000000000000000000000000000000000000000000000000000 27 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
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

def wBody_16 : Bytes := (D1Inst.T.packed 20 0x5e4425c63e04d0825778fbf500406dc140c06495).data
def wFrame_16 : Bytes := [0, 176] ++ ([2] ++ le32 20) ++ wBody_16
theorem wPieces_16 : Sequential.pieces wProof withdrawalClaims 16 20 = wBody_16 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 16 20 = slice x 165 20 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_16
  refine (((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_right_eq _ _ 165 20 37 (by decide) (by decide)).trans ((slice_cat_left _ _ 37 20 (by decide)).trans (slice_packed 128 0x959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b0000021c025e4425c63e04d0825778fbf500406dc140c0649500000014020000000000000000000000000000000000000000000000000000000000000000 37 20 0x5e4425c63e04d0825778fbf500406dc140c06495 (by decide) rfl))))))))))).trans ?_
  rfl
theorem wFrameBytes_16 : frameBytes wProof withdrawalClaims 16 = some wFrame_16 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_16 16 20 [2] (by decide) wPieces_16 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 16 = 160 by decide]
    have h1 : slice wProof 160 5 = (D1Inst.T.packed 5 0x1402).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_right_eq _ _ 160 5 32 (by decide) (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans (slice_packed 128 0x959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b0000021c025e4425c63e04d0825778fbf500406dc140c0649500000014020000000000000000000000000000000000000000000000000000000000000000 32 5 0x1402 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 20) = (D1Inst.T.packed 5 0x1402).data :=
      eq_packed_of_check _ 5 0x1402 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_16; exact D1Inst.T.Sized.size _
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_16; exact (wordsOK_packed 5 0x5e4425c63e04d0825778fbf500406dc140c06495 (by decide))
theorem wFrame_len_16 : (wFrame_16).length = 27 := by
  unfold wFrame_16 wBody_16
  simp [le32, D1Inst.T.Sized.size]
theorem wFrame_sig_16 :
    (wFrame_16)[0]?.getD 0 = 0 ∧ (wFrame_16)[1]?.getD 0 = 176 ∧
    (wFrame_16)[2]?.getD 0 = 2 ∧ (wFrame_16)[3]?.getD 0 = 20 ∧
    (wFrame_16)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [wFrame_len_16]; decide)]; rfl

def wBody_17 : Bytes := ((D1Inst.T.packed 128 0x401dd8c30fbb97935a3bbd736865f0f72dcccb563229f90117b3fbed6f184368513d05e2198bf8163d69530a7803c1920334bd352e8fb4365f56b2db192e959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b).data ++ ((D1Inst.T.packed 128 0x483f07522ecbd1c87c9ed4ec5ea46fb76733650a66f25e94414fbbc500ca6fdd087836992f4f487738036f0d1701f398102aebfa448b92fd65aa70f611f8cefb48102e5829abd4de0c8067254e3e495c74eef57451712c61107e9016174376273aa30a5a10fd7a2c504c6db86129ae6e4179a68e53e92801756ff70a318df7a6).data ++ ((D1Inst.T.packed 128 0x38ddb99e179c569525d3ad2c7feb0fb351ddf16d7d54748e74235c635e51492a58dfd0e822f4338c7c9caddf0fef37501883a9ff6e9e9cef6b42205c3d10837632151c3a1404c76f2a1d6d523bdcd1102d776c9638b93fd8704a6924722ace5b21b65bce07010993657e49ca1ca4e3d66d389b3f146bea8005eeb9733dd3bdaa).data ++ ((D1Inst.T.packed 128 0x455f2d727fd4c4d3420d234879da277f0651af542f53840a4cee22e54d1f836a3a3779a907ca8b6a01b9085b2f1e9c7a02b25f501154d82463d1f77c5d83560d5f806f1a3314d77a3cdf255568be61ee68dab68f2671624a55f1f6160d764fb008d2b324795a80221d5804d810d639534ce0809f69d4a23a34d6348e656868e5).data ++ (D1Inst.T.packed 28 0x59c399614d974820426909c87a2d20e17d288e00568e054b3ed13a22).data))))
def wFrame_17 : Bytes := [0, 177] ++ ([2] ++ le32 540) ++ wBody_17
theorem wPieces_17 : Sequential.pieces wProof withdrawalClaims 17 540 = wBody_17 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 17 540 = slice x 190 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_17
  refine (((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_split_eq _ _ 190 540 194 346 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 190 194 62 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 62 194 66 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b0000021c025e4425c63e04d0825778fbf500406dc140c0649500000014020000000000000000000000000000000000000000000000000000000000000000 62 66 0x959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b (by decide) rfl) (slice_packed 128 0xcefb48102e5829abd4de0c8067254e3e495c74eef57451712c61107e9016174376273aa30a5a10fd7a2c504c6db86129ae6e4179a68e53e92801756ff70a318df7a6401dd8c30fbb97935a3bbd736865f0f72dcccb563229f90117b3fbed6f184368513d05e2198bf8163d69530a7803c1920334bd352e8fb4365f56b2db192e 0 128 0xcefb48102e5829abd4de0c8067254e3e495c74eef57451712c61107e9016174376273aa30a5a10fd7a2c504c6db86129ae6e4179a68e53e92801756ff70a318df7a6401dd8c30fbb97935a3bbd736865f0f72dcccb563229f90117b3fbed6f184368513d05e2198bf8163d69530a7803c1920334bd352e8fb4365f56b2db192e (by decide) rfl)))) ((slice_cat_split_eq _ _ 0 346 256 90 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x837632151c3a1404c76f2a1d6d523bdcd1102d776c9638b93fd8704a6924722ace5b21b65bce07010993657e49ca1ca4e3d66d389b3f146bea8005eeb9733dd3bdaa483f07522ecbd1c87c9ed4ec5ea46fb76733650a66f25e94414fbbc500ca6fdd087836992f4f487738036f0d1701f398102aebfa448b92fd65aa70f611f8 0 128 0x837632151c3a1404c76f2a1d6d523bdcd1102d776c9638b93fd8704a6924722ace5b21b65bce07010993657e49ca1ca4e3d66d389b3f146bea8005eeb9733dd3bdaa483f07522ecbd1c87c9ed4ec5ea46fb76733650a66f25e94414fbbc500ca6fdd087836992f4f487738036f0d1701f398102aebfa448b92fd65aa70f611f8 (by decide) rfl) (slice_packed 128 0x560d5f806f1a3314d77a3cdf255568be61ee68dab68f2671624a55f1f6160d764fb008d2b324795a80221d5804d810d639534ce0809f69d4a23a34d6348e656868e538ddb99e179c569525d3ad2c7feb0fb351ddf16d7d54748e74235c635e51492a58dfd0e822f4338c7c9caddf0fef37501883a9ff6e9e9cef6b42205c3d10 0 128 0x560d5f806f1a3314d77a3cdf255568be61ee68dab68f2671624a55f1f6160d764fb008d2b324795a80221d5804d810d639534ce0809f69d4a23a34d6348e656868e538ddb99e179c569525d3ad2c7feb0fb351ddf16d7d54748e74235c635e51492a58dfd0e822f4338c7c9caddf0fef37501883a9ff6e9e9cef6b42205c3d10 (by decide) rfl))) ((slice_cat_left _ _ 0 90 (by decide)).trans (slice_packed 128 0xbd1c9606543c06b6e921c8f8247c8d958c3db6db7f7b1fccfd0f9a45da3d4f63ec0000021c0259c399614d974820426909c87a2d20e17d288e00568e054b3ed13a22455f2d727fd4c4d3420d234879da277f0651af542f53840a4cee22e54d1f836a3a3779a907ca8b6a01b9085b2f1e9c7a02b25f501154d82463d1f77c5d83 0 90 0x59c399614d974820426909c87a2d20e17d288e00568e054b3ed13a22455f2d727fd4c4d3420d234879da277f0651af542f53840a4cee22e54d1f836a3a3779a907ca8b6a01b9085b2f1e9c7a02b25f501154d82463d1f77c5d83 (by decide) rfl))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 62) (n := 66) (k := 128) (x := 0xcefb48102e5829abd4de0c8067254e3e495c74eef57451712c61107e9016174376273aa30a5a10fd7a2c504c6db86129ae6e4179a68e53e92801756ff70a318df7a6401dd8c30fbb97935a3bbd736865f0f72dcccb563229f90117b3fbed6f184368513d05e2198bf8163d69530a7803c1920334bd352e8fb4365f56b2db192e) (lo := 0x401dd8c30fbb97935a3bbd736865f0f72dcccb563229f90117b3fbed6f184368513d05e2198bf8163d69530a7803c1920334bd352e8fb4365f56b2db192e) (hi := 0xcefb48102e5829abd4de0c8067254e3e495c74eef57451712c61107e9016174376273aa30a5a10fd7a2c504c6db86129ae6e4179a68e53e92801756ff70a318df7a6) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0x959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b) (y := 0x401dd8c30fbb97935a3bbd736865f0f72dcccb563229f90117b3fbed6f184368513d05e2198bf8163d69530a7803c1920334bd352e8fb4365f56b2db192e) (z := 0x401dd8c30fbb97935a3bbd736865f0f72dcccb563229f90117b3fbed6f184368513d05e2198bf8163d69530a7803c1920334bd352e8fb4365f56b2db192e959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 62) (n := 66) (k := 128) (x := 0x837632151c3a1404c76f2a1d6d523bdcd1102d776c9638b93fd8704a6924722ace5b21b65bce07010993657e49ca1ca4e3d66d389b3f146bea8005eeb9733dd3bdaa483f07522ecbd1c87c9ed4ec5ea46fb76733650a66f25e94414fbbc500ca6fdd087836992f4f487738036f0d1701f398102aebfa448b92fd65aa70f611f8) (lo := 0x483f07522ecbd1c87c9ed4ec5ea46fb76733650a66f25e94414fbbc500ca6fdd087836992f4f487738036f0d1701f398102aebfa448b92fd65aa70f611f8) (hi := 0x837632151c3a1404c76f2a1d6d523bdcd1102d776c9638b93fd8704a6924722ace5b21b65bce07010993657e49ca1ca4e3d66d389b3f146bea8005eeb9733dd3bdaa) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0xcefb48102e5829abd4de0c8067254e3e495c74eef57451712c61107e9016174376273aa30a5a10fd7a2c504c6db86129ae6e4179a68e53e92801756ff70a318df7a6) (y := 0x483f07522ecbd1c87c9ed4ec5ea46fb76733650a66f25e94414fbbc500ca6fdd087836992f4f487738036f0d1701f398102aebfa448b92fd65aa70f611f8) (z := 0x483f07522ecbd1c87c9ed4ec5ea46fb76733650a66f25e94414fbbc500ca6fdd087836992f4f487738036f0d1701f398102aebfa448b92fd65aa70f611f8cefb48102e5829abd4de0c8067254e3e495c74eef57451712c61107e9016174376273aa30a5a10fd7a2c504c6db86129ae6e4179a68e53e92801756ff70a318df7a6) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 62) (n := 66) (k := 128) (x := 0x560d5f806f1a3314d77a3cdf255568be61ee68dab68f2671624a55f1f6160d764fb008d2b324795a80221d5804d810d639534ce0809f69d4a23a34d6348e656868e538ddb99e179c569525d3ad2c7feb0fb351ddf16d7d54748e74235c635e51492a58dfd0e822f4338c7c9caddf0fef37501883a9ff6e9e9cef6b42205c3d10) (lo := 0x38ddb99e179c569525d3ad2c7feb0fb351ddf16d7d54748e74235c635e51492a58dfd0e822f4338c7c9caddf0fef37501883a9ff6e9e9cef6b42205c3d10) (hi := 0x560d5f806f1a3314d77a3cdf255568be61ee68dab68f2671624a55f1f6160d764fb008d2b324795a80221d5804d810d639534ce0809f69d4a23a34d6348e656868e5) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0x837632151c3a1404c76f2a1d6d523bdcd1102d776c9638b93fd8704a6924722ace5b21b65bce07010993657e49ca1ca4e3d66d389b3f146bea8005eeb9733dd3bdaa) (y := 0x38ddb99e179c569525d3ad2c7feb0fb351ddf16d7d54748e74235c635e51492a58dfd0e822f4338c7c9caddf0fef37501883a9ff6e9e9cef6b42205c3d10) (z := 0x38ddb99e179c569525d3ad2c7feb0fb351ddf16d7d54748e74235c635e51492a58dfd0e822f4338c7c9caddf0fef37501883a9ff6e9e9cef6b42205c3d10837632151c3a1404c76f2a1d6d523bdcd1102d776c9638b93fd8704a6924722ace5b21b65bce07010993657e49ca1ca4e3d66d389b3f146bea8005eeb9733dd3bdaa) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 62) (n := 28) (k := 90) (x := 0x59c399614d974820426909c87a2d20e17d288e00568e054b3ed13a22455f2d727fd4c4d3420d234879da277f0651af542f53840a4cee22e54d1f836a3a3779a907ca8b6a01b9085b2f1e9c7a02b25f501154d82463d1f77c5d83) (lo := 0x455f2d727fd4c4d3420d234879da277f0651af542f53840a4cee22e54d1f836a3a3779a907ca8b6a01b9085b2f1e9c7a02b25f501154d82463d1f77c5d83) (hi := 0x59c399614d974820426909c87a2d20e17d288e00568e054b3ed13a22) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0x560d5f806f1a3314d77a3cdf255568be61ee68dab68f2671624a55f1f6160d764fb008d2b324795a80221d5804d810d639534ce0809f69d4a23a34d6348e656868e5) (y := 0x455f2d727fd4c4d3420d234879da277f0651af542f53840a4cee22e54d1f836a3a3779a907ca8b6a01b9085b2f1e9c7a02b25f501154d82463d1f77c5d83) (z := 0x455f2d727fd4c4d3420d234879da277f0651af542f53840a4cee22e54d1f836a3a3779a907ca8b6a01b9085b2f1e9c7a02b25f501154d82463d1f77c5d83560d5f806f1a3314d77a3cdf255568be61ee68dab68f2671624a55f1f6160d764fb008d2b324795a80221d5804d810d639534ce0809f69d4a23a34d6348e656868e5) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_17 : frameBytes wProof withdrawalClaims 17 = some wFrame_17 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_17 17 540 [2] (by decide) wPieces_17 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 17 = 185 by decide]
    have h1 : slice wProof 185 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_right_eq _ _ 185 5 57 (by decide) (by decide)).trans ((slice_cat_left _ _ 57 5 (by decide)).trans (slice_packed 128 0x959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b0000021c025e4425c63e04d0825778fbf500406dc140c0649500000014020000000000000000000000000000000000000000000000000000000000000000 57 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_17; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_17; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x401dd8c30fbb97935a3bbd736865f0f72dcccb563229f90117b3fbed6f184368513d05e2198bf8163d69530a7803c1920334bd352e8fb4365f56b2db192e959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x483f07522ecbd1c87c9ed4ec5ea46fb76733650a66f25e94414fbbc500ca6fdd087836992f4f487738036f0d1701f398102aebfa448b92fd65aa70f611f8cefb48102e5829abd4de0c8067254e3e495c74eef57451712c61107e9016174376273aa30a5a10fd7a2c504c6db86129ae6e4179a68e53e92801756ff70a318df7a6 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x38ddb99e179c569525d3ad2c7feb0fb351ddf16d7d54748e74235c635e51492a58dfd0e822f4338c7c9caddf0fef37501883a9ff6e9e9cef6b42205c3d10837632151c3a1404c76f2a1d6d523bdcd1102d776c9638b93fd8704a6924722ace5b21b65bce07010993657e49ca1ca4e3d66d389b3f146bea8005eeb9733dd3bdaa (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x455f2d727fd4c4d3420d234879da277f0651af542f53840a4cee22e54d1f836a3a3779a907ca8b6a01b9085b2f1e9c7a02b25f501154d82463d1f77c5d83560d5f806f1a3314d77a3cdf255568be61ee68dab68f2671624a55f1f6160d764fb008d2b324795a80221d5804d810d639534ce0809f69d4a23a34d6348e656868e5 (by decide)) (wordsOK_packed 7 0x59c399614d974820426909c87a2d20e17d288e00568e054b3ed13a22 (by decide))))))
theorem wFrame_len_17 : (wFrame_17).length = 547 := by
  unfold wFrame_17 wBody_17
  simp [le32, D1Inst.T.Sized.size]
theorem wFrame_sig_17 :
    (wFrame_17)[0]?.getD 0 = 0 ∧ (wFrame_17)[1]?.getD 0 = 177 ∧
    (wFrame_17)[2]?.getD 0 = 2 ∧ (wFrame_17)[3]?.getD 0 = 28 ∧
    (wFrame_17)[56]?.getD 0 = 166 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_17 wBody_17
  have hpre : ([0, 177] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x401dd8c30fbb97935a3bbd736865f0f72dcccb563229f90117b3fbed6f184368513d05e2198bf8163d69530a7803c1920334bd352e8fb4365f56b2db192e959333238fda5c1125fe08393c84591ca6ed13dab3a4716f7f2a53d9981e1d2f13812897e0b865e40ac135413f591624f3ab63896e3115f2e0f24e1890372a991d4b 49]; decide

def wBody_18 : Bytes := ((D1Inst.T.packed 128 0xe63f7d6628ca96165a86fed37c92af5756fde6a28c3bf6658b55f2d4f45f5654fcef1994519b5dc320ea3d47dcefafb7401b5882fc315e05a5ae6ea4b19a4f50c0a679d3011d21b0c4b07e12dee2be733c3069740ea79d252265e7e039e05bd1c9606543c06b6e921c8f8247c8d958c3db6db7f7b1fccfd0f9a45da3d4f63ec).data ++ ((D1Inst.T.packed 128 0x351c464c173023661f6b2dbb02bbb6f8058ff1a6278c98c371718daa471334982603127d55bf227c32f3ad816bd053865adb10350931f4d112dc2d872f88a66d38bc613323c7dfc23b925cdd0fe256fb47ae5232714e7dd611ce6f3a723129f81a5708a926b178972ec59cad5767639c5cb4fc557ed921784c1f44421a2b0bb8).data ++ ((D1Inst.T.packed 128 0x4db8be7a4e880f684ef88ba060d74d2d0746ac314b6ac1b419740df8533c6df93918c8b871df9066580c977e62d0c63e18897daf7996bcda7d7eb15831e298e42ad0c047710f9fdd19f277584a85d2a20edac9c439899d7a476f297903e29a334febdead76feec637e59cecb75513c3d35081c6506f5c1b1689d2bbd1784cb2b).data ++ ((D1Inst.T.packed 128 0x1bafedd1c92a664420c538f7f486d097b283cc25b5ce84c60169eb63fe6afd6396c9f112a4a96c67382acc80bb76a854028c9257472f74f65c5aed2000dd5621e678e6206c186980f7bdfe136bbfce17f2d030879a5da267d1aeccf2da9482041032fee762daf2d3002405e3283af4104ec4ae046a5fc221bfb88e3690b81fe).data ++ (D1Inst.T.packed 28 0x794337e956a80b883860ac4164c66b90218bdc7a6ab17c2f50407da9).data))))
def wFrame_18 : Bytes := [0, 178] ++ ([2] ++ le32 540) ++ wBody_18
theorem wPieces_18 : Sequential.pieces wProof withdrawalClaims 18 540 = wBody_18 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 18 540 = slice x 735 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_18
  refine (((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_split_eq _ _ 735 540 161 379 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 735 161 351 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 351 161 95 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 95 161 33 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xbd1c9606543c06b6e921c8f8247c8d958c3db6db7f7b1fccfd0f9a45da3d4f63ec0000021c0259c399614d974820426909c87a2d20e17d288e00568e054b3ed13a22455f2d727fd4c4d3420d234879da277f0651af542f53840a4cee22e54d1f836a3a3779a907ca8b6a01b9085b2f1e9c7a02b25f501154d82463d1f77c5d83 95 33 0xbd1c9606543c06b6e921c8f8247c8d958c3db6db7f7b1fccfd0f9a45da3d4f63ec (by decide) rfl) (slice_packed 128 0xf81a5708a926b178972ec59cad5767639c5cb4fc557ed921784c1f44421a2b0bb80e63f7d6628ca96165a86fed37c92af5756fde6a28c3bf6658b55f2d4f45f5654fcef1994519b5dc320ea3d47dcefafb7401b5882fc315e05a5ae6ea4b19a4f50c0a679d3011d21b0c4b07e12dee2be733c3069740ea79d252265e7e039e05 0 128 0xf81a5708a926b178972ec59cad5767639c5cb4fc557ed921784c1f44421a2b0bb80e63f7d6628ca96165a86fed37c92af5756fde6a28c3bf6658b55f2d4f45f5654fcef1994519b5dc320ea3d47dcefafb7401b5882fc315e05a5ae6ea4b19a4f50c0a679d3011d21b0c4b07e12dee2be733c3069740ea79d252265e7e039e05 (by decide) rfl))))) ((slice_cat_left _ _ 0 379 (by decide)).trans ((slice_cat_split_eq _ _ 0 379 256 123 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x334febdead76feec637e59cecb75513c3d35081c6506f5c1b1689d2bbd1784cb2b351c464c173023661f6b2dbb02bbb6f8058ff1a6278c98c371718daa471334982603127d55bf227c32f3ad816bd053865adb10350931f4d112dc2d872f88a66d38bc613323c7dfc23b925cdd0fe256fb47ae5232714e7dd611ce6f3a723129 0 128 0x334febdead76feec637e59cecb75513c3d35081c6506f5c1b1689d2bbd1784cb2b351c464c173023661f6b2dbb02bbb6f8058ff1a6278c98c371718daa471334982603127d55bf227c32f3ad816bd053865adb10350931f4d112dc2d872f88a66d38bc613323c7dfc23b925cdd0fe256fb47ae5232714e7dd611ce6f3a723129 (by decide) rfl) (slice_packed 128 0x2041032fee762daf2d3002405e3283af4104ec4ae046a5fc221bfb88e3690b81fe4db8be7a4e880f684ef88ba060d74d2d0746ac314b6ac1b419740df8533c6df93918c8b871df9066580c977e62d0c63e18897daf7996bcda7d7eb15831e298e42ad0c047710f9fdd19f277584a85d2a20edac9c439899d7a476f297903e29a 0 128 0x2041032fee762daf2d3002405e3283af4104ec4ae046a5fc221bfb88e3690b81fe4db8be7a4e880f684ef88ba060d74d2d0746ac314b6ac1b419740df8533c6df93918c8b871df9066580c977e62d0c63e18897daf7996bcda7d7eb15831e298e42ad0c047710f9fdd19f277584a85d2a20edac9c439899d7a476f297903e29a (by decide) rfl))) ((slice_cat_left _ _ 0 123 (by decide)).trans (slice_packed 128 0x21c02794337e956a80b883860ac4164c66b90218bdc7a6ab17c2f50407da901bafedd1c92a664420c538f7f486d097b283cc25b5ce84c60169eb63fe6afd6396c9f112a4a96c67382acc80bb76a854028c9257472f74f65c5aed2000dd5621e678e6206c186980f7bdfe136bbfce17f2d030879a5da267d1aeccf2da948 0 123 0x794337e956a80b883860ac4164c66b90218bdc7a6ab17c2f50407da901bafedd1c92a664420c538f7f486d097b283cc25b5ce84c60169eb63fe6afd6396c9f112a4a96c67382acc80bb76a854028c9257472f74f65c5aed2000dd5621e678e6206c186980f7bdfe136bbfce17f2d030879a5da267d1aeccf2da948 (by decide) rfl))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 95) (n := 33) (k := 128) (x := 0xf81a5708a926b178972ec59cad5767639c5cb4fc557ed921784c1f44421a2b0bb80e63f7d6628ca96165a86fed37c92af5756fde6a28c3bf6658b55f2d4f45f5654fcef1994519b5dc320ea3d47dcefafb7401b5882fc315e05a5ae6ea4b19a4f50c0a679d3011d21b0c4b07e12dee2be733c3069740ea79d252265e7e039e05) (lo := 0xe63f7d6628ca96165a86fed37c92af5756fde6a28c3bf6658b55f2d4f45f5654fcef1994519b5dc320ea3d47dcefafb7401b5882fc315e05a5ae6ea4b19a4f50c0a679d3011d21b0c4b07e12dee2be733c3069740ea79d252265e7e039e05) (hi := 0xf81a5708a926b178972ec59cad5767639c5cb4fc557ed921784c1f44421a2b0bb8) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0xbd1c9606543c06b6e921c8f8247c8d958c3db6db7f7b1fccfd0f9a45da3d4f63ec) (y := 0xe63f7d6628ca96165a86fed37c92af5756fde6a28c3bf6658b55f2d4f45f5654fcef1994519b5dc320ea3d47dcefafb7401b5882fc315e05a5ae6ea4b19a4f50c0a679d3011d21b0c4b07e12dee2be733c3069740ea79d252265e7e039e05) (z := 0xe63f7d6628ca96165a86fed37c92af5756fde6a28c3bf6658b55f2d4f45f5654fcef1994519b5dc320ea3d47dcefafb7401b5882fc315e05a5ae6ea4b19a4f50c0a679d3011d21b0c4b07e12dee2be733c3069740ea79d252265e7e039e05bd1c9606543c06b6e921c8f8247c8d958c3db6db7f7b1fccfd0f9a45da3d4f63ec) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 95) (n := 33) (k := 128) (x := 0x334febdead76feec637e59cecb75513c3d35081c6506f5c1b1689d2bbd1784cb2b351c464c173023661f6b2dbb02bbb6f8058ff1a6278c98c371718daa471334982603127d55bf227c32f3ad816bd053865adb10350931f4d112dc2d872f88a66d38bc613323c7dfc23b925cdd0fe256fb47ae5232714e7dd611ce6f3a723129) (lo := 0x351c464c173023661f6b2dbb02bbb6f8058ff1a6278c98c371718daa471334982603127d55bf227c32f3ad816bd053865adb10350931f4d112dc2d872f88a66d38bc613323c7dfc23b925cdd0fe256fb47ae5232714e7dd611ce6f3a723129) (hi := 0x334febdead76feec637e59cecb75513c3d35081c6506f5c1b1689d2bbd1784cb2b) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0xf81a5708a926b178972ec59cad5767639c5cb4fc557ed921784c1f44421a2b0bb8) (y := 0x351c464c173023661f6b2dbb02bbb6f8058ff1a6278c98c371718daa471334982603127d55bf227c32f3ad816bd053865adb10350931f4d112dc2d872f88a66d38bc613323c7dfc23b925cdd0fe256fb47ae5232714e7dd611ce6f3a723129) (z := 0x351c464c173023661f6b2dbb02bbb6f8058ff1a6278c98c371718daa471334982603127d55bf227c32f3ad816bd053865adb10350931f4d112dc2d872f88a66d38bc613323c7dfc23b925cdd0fe256fb47ae5232714e7dd611ce6f3a723129f81a5708a926b178972ec59cad5767639c5cb4fc557ed921784c1f44421a2b0bb8) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 95) (n := 33) (k := 128) (x := 0x2041032fee762daf2d3002405e3283af4104ec4ae046a5fc221bfb88e3690b81fe4db8be7a4e880f684ef88ba060d74d2d0746ac314b6ac1b419740df8533c6df93918c8b871df9066580c977e62d0c63e18897daf7996bcda7d7eb15831e298e42ad0c047710f9fdd19f277584a85d2a20edac9c439899d7a476f297903e29a) (lo := 0x4db8be7a4e880f684ef88ba060d74d2d0746ac314b6ac1b419740df8533c6df93918c8b871df9066580c977e62d0c63e18897daf7996bcda7d7eb15831e298e42ad0c047710f9fdd19f277584a85d2a20edac9c439899d7a476f297903e29a) (hi := 0x2041032fee762daf2d3002405e3283af4104ec4ae046a5fc221bfb88e3690b81fe) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0x334febdead76feec637e59cecb75513c3d35081c6506f5c1b1689d2bbd1784cb2b) (y := 0x4db8be7a4e880f684ef88ba060d74d2d0746ac314b6ac1b419740df8533c6df93918c8b871df9066580c977e62d0c63e18897daf7996bcda7d7eb15831e298e42ad0c047710f9fdd19f277584a85d2a20edac9c439899d7a476f297903e29a) (z := 0x4db8be7a4e880f684ef88ba060d74d2d0746ac314b6ac1b419740df8533c6df93918c8b871df9066580c977e62d0c63e18897daf7996bcda7d7eb15831e298e42ad0c047710f9fdd19f277584a85d2a20edac9c439899d7a476f297903e29a334febdead76feec637e59cecb75513c3d35081c6506f5c1b1689d2bbd1784cb2b) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 95) (n := 28) (k := 123) (x := 0x794337e956a80b883860ac4164c66b90218bdc7a6ab17c2f50407da901bafedd1c92a664420c538f7f486d097b283cc25b5ce84c60169eb63fe6afd6396c9f112a4a96c67382acc80bb76a854028c9257472f74f65c5aed2000dd5621e678e6206c186980f7bdfe136bbfce17f2d030879a5da267d1aeccf2da948) (lo := 0x1bafedd1c92a664420c538f7f486d097b283cc25b5ce84c60169eb63fe6afd6396c9f112a4a96c67382acc80bb76a854028c9257472f74f65c5aed2000dd5621e678e6206c186980f7bdfe136bbfce17f2d030879a5da267d1aeccf2da948) (hi := 0x794337e956a80b883860ac4164c66b90218bdc7a6ab17c2f50407da9) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0x2041032fee762daf2d3002405e3283af4104ec4ae046a5fc221bfb88e3690b81fe) (y := 0x1bafedd1c92a664420c538f7f486d097b283cc25b5ce84c60169eb63fe6afd6396c9f112a4a96c67382acc80bb76a854028c9257472f74f65c5aed2000dd5621e678e6206c186980f7bdfe136bbfce17f2d030879a5da267d1aeccf2da948) (z := 0x1bafedd1c92a664420c538f7f486d097b283cc25b5ce84c60169eb63fe6afd6396c9f112a4a96c67382acc80bb76a854028c9257472f74f65c5aed2000dd5621e678e6206c186980f7bdfe136bbfce17f2d030879a5da267d1aeccf2da9482041032fee762daf2d3002405e3283af4104ec4ae046a5fc221bfb88e3690b81fe) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_18 : frameBytes wProof withdrawalClaims 18 = some wFrame_18 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_18 18 540 [2] (by decide) wPieces_18 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 18 = 730 by decide]
    have h1 : slice wProof 730 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_right_eq _ _ 730 5 346 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 346 5 90 (by decide) (by decide)).trans ((slice_cat_left _ _ 90 5 (by decide)).trans (slice_packed 128 0xbd1c9606543c06b6e921c8f8247c8d958c3db6db7f7b1fccfd0f9a45da3d4f63ec0000021c0259c399614d974820426909c87a2d20e17d288e00568e054b3ed13a22455f2d727fd4c4d3420d234879da277f0651af542f53840a4cee22e54d1f836a3a3779a907ca8b6a01b9085b2f1e9c7a02b25f501154d82463d1f77c5d83 90 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_18; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_18; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0xe63f7d6628ca96165a86fed37c92af5756fde6a28c3bf6658b55f2d4f45f5654fcef1994519b5dc320ea3d47dcefafb7401b5882fc315e05a5ae6ea4b19a4f50c0a679d3011d21b0c4b07e12dee2be733c3069740ea79d252265e7e039e05bd1c9606543c06b6e921c8f8247c8d958c3db6db7f7b1fccfd0f9a45da3d4f63ec (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x351c464c173023661f6b2dbb02bbb6f8058ff1a6278c98c371718daa471334982603127d55bf227c32f3ad816bd053865adb10350931f4d112dc2d872f88a66d38bc613323c7dfc23b925cdd0fe256fb47ae5232714e7dd611ce6f3a723129f81a5708a926b178972ec59cad5767639c5cb4fc557ed921784c1f44421a2b0bb8 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x4db8be7a4e880f684ef88ba060d74d2d0746ac314b6ac1b419740df8533c6df93918c8b871df9066580c977e62d0c63e18897daf7996bcda7d7eb15831e298e42ad0c047710f9fdd19f277584a85d2a20edac9c439899d7a476f297903e29a334febdead76feec637e59cecb75513c3d35081c6506f5c1b1689d2bbd1784cb2b (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x1bafedd1c92a664420c538f7f486d097b283cc25b5ce84c60169eb63fe6afd6396c9f112a4a96c67382acc80bb76a854028c9257472f74f65c5aed2000dd5621e678e6206c186980f7bdfe136bbfce17f2d030879a5da267d1aeccf2da9482041032fee762daf2d3002405e3283af4104ec4ae046a5fc221bfb88e3690b81fe (by decide)) (wordsOK_packed 7 0x794337e956a80b883860ac4164c66b90218bdc7a6ab17c2f50407da9 (by decide))))))
theorem wFrame_len_18 : (wFrame_18).length = 547 := by
  unfold wFrame_18 wBody_18
  simp [le32, D1Inst.T.Sized.size]
theorem wFrame_sig_18 :
    (wFrame_18)[0]?.getD 0 = 0 ∧ (wFrame_18)[1]?.getD 0 = 178 ∧
    (wFrame_18)[2]?.getD 0 = 2 ∧ (wFrame_18)[3]?.getD 0 = 28 ∧
    (wFrame_18)[56]?.getD 0 = 43 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_18 wBody_18
  have hpre : ([0, 178] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0xe63f7d6628ca96165a86fed37c92af5756fde6a28c3bf6658b55f2d4f45f5654fcef1994519b5dc320ea3d47dcefafb7401b5882fc315e05a5ae6ea4b19a4f50c0a679d3011d21b0c4b07e12dee2be733c3069740ea79d252265e7e039e05bd1c9606543c06b6e921c8f8247c8d958c3db6db7f7b1fccfd0f9a45da3d4f63ec 49]; decide

def wBody_19 : Bytes := ((D1Inst.T.packed 128 0x1f3a00f3192b66bf071771194c97acb52b7bf3e745d850985b8d1c6a401a69d85991063016c8d8e81ee348446215b1b77a3b087140a68bc41d23eca20721fda07cb40c9244aa8c3a15cb28ff3f7eccec6fb70d567ad80ce501a9771f6729cdb32573ac6d104617833fcd745d6fb1173b601c4a0f2f893cbe6d38930648c7def9).data ++ ((D1Inst.T.packed 128 0x1cbcd96850667a5d23ae5c7f76ea07013bb308c817cee3eb1619f44c7790d5476c9179cd19bbd7884308435e35d8b6be6162600a52642852073c095873c0f809355c4a7847db178064ef7e526c51113014f8d9c75702268a78e8cf193ea47daf7bae15cc3f381a533dee6f900bff819411f037051b030d6a0f79157110e9e048).data ++ ((D1Inst.T.packed 128 0x19075ce368f253010b1209fd689eda24692fa0420cc10a195c41cee917e4865a2075474226b6a66416c69ff1594713ae46ead98c49a0deb65b62d593559f7251279743f5666ae79e39ddc01f363432130032d8b256dfe3e3240e5b4e1340516a3fa7be072d1109b3065638e667f37edc0e22cf5e36fbdb460892f40265aad588).data ++ ((D1Inst.T.packed 128 0x596dce519c2d3c7317c7b7722b96fc04616136e69d7c0484a3c6f023253ce283715225873801cfd5f97de51463c84ee54617d8b1e5dc1501cee0f802d4b87c603284c030d4535ef6cdc66256547c17f735de0a423b4ae15287b2acc14a061286bbbda19021560bf708c357a3bc746484744e1d823fb78f643e8054551ba4813).data ++ (D1Inst.T.packed 28 0x4c7185ce5ebf1405167e244e73f7235657c11ebe4522aee007b2d0b4).data))))
def wFrame_19 : Bytes := [0, 179] ++ ([2] ++ le32 540) ++ wBody_19
theorem wPieces_19 : Sequential.pieces wProof withdrawalClaims 19 540 = wBody_19 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 19 540 = slice x 1280 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_19
  refine (((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_right_eq _ _ 1280 540 384 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 384 540 128 412 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 384 128 128 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 128 128 0 (by decide) (by decide)).trans (slice_packed 128 0x1f3a00f3192b66bf071771194c97acb52b7bf3e745d850985b8d1c6a401a69d85991063016c8d8e81ee348446215b1b77a3b087140a68bc41d23eca20721fda07cb40c9244aa8c3a15cb28ff3f7eccec6fb70d567ad80ce501a9771f6729cdb32573ac6d104617833fcd745d6fb1173b601c4a0f2f893cbe6d38930648c7def9 0 128 0x1f3a00f3192b66bf071771194c97acb52b7bf3e745d850985b8d1c6a401a69d85991063016c8d8e81ee348446215b1b77a3b087140a68bc41d23eca20721fda07cb40c9244aa8c3a15cb28ff3f7eccec6fb70d567ad80ce501a9771f6729cdb32573ac6d104617833fcd745d6fb1173b601c4a0f2f893cbe6d38930648c7def9 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 412 256 156 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x1cbcd96850667a5d23ae5c7f76ea07013bb308c817cee3eb1619f44c7790d5476c9179cd19bbd7884308435e35d8b6be6162600a52642852073c095873c0f809355c4a7847db178064ef7e526c51113014f8d9c75702268a78e8cf193ea47daf7bae15cc3f381a533dee6f900bff819411f037051b030d6a0f79157110e9e048 0 128 0x1cbcd96850667a5d23ae5c7f76ea07013bb308c817cee3eb1619f44c7790d5476c9179cd19bbd7884308435e35d8b6be6162600a52642852073c095873c0f809355c4a7847db178064ef7e526c51113014f8d9c75702268a78e8cf193ea47daf7bae15cc3f381a533dee6f900bff819411f037051b030d6a0f79157110e9e048 (by decide) rfl) (slice_packed 128 0x19075ce368f253010b1209fd689eda24692fa0420cc10a195c41cee917e4865a2075474226b6a66416c69ff1594713ae46ead98c49a0deb65b62d593559f7251279743f5666ae79e39ddc01f363432130032d8b256dfe3e3240e5b4e1340516a3fa7be072d1109b3065638e667f37edc0e22cf5e36fbdb460892f40265aad588 0 128 0x19075ce368f253010b1209fd689eda24692fa0420cc10a195c41cee917e4865a2075474226b6a66416c69ff1594713ae46ead98c49a0deb65b62d593559f7251279743f5666ae79e39ddc01f363432130032d8b256dfe3e3240e5b4e1340516a3fa7be072d1109b3065638e667f37edc0e22cf5e36fbdb460892f40265aad588 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 156 128 28 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x596dce519c2d3c7317c7b7722b96fc04616136e69d7c0484a3c6f023253ce283715225873801cfd5f97de51463c84ee54617d8b1e5dc1501cee0f802d4b87c603284c030d4535ef6cdc66256547c17f735de0a423b4ae15287b2acc14a061286bbbda19021560bf708c357a3bc746484744e1d823fb78f643e8054551ba4813 0 128 0x596dce519c2d3c7317c7b7722b96fc04616136e69d7c0484a3c6f023253ce283715225873801cfd5f97de51463c84ee54617d8b1e5dc1501cee0f802d4b87c603284c030d4535ef6cdc66256547c17f735de0a423b4ae15287b2acc14a061286bbbda19021560bf708c357a3bc746484744e1d823fb78f643e8054551ba4813 (by decide) rfl) (slice_packed 128 0x4fdea21640f46c1587d88c54cdccb1189004ee12dba6c4003a78e656a1af50790551ad4d83ce646d795e5e5cf12872789bdbb469a0447c67d77ede1af24e1a0956273b6603d2e3099d8bf656ea61b7172791b2595758c0687797170a14a6af0000021c024c7185ce5ebf1405167e244e73f7235657c11ebe4522aee007b2d0b4 0 28 0x4c7185ce5ebf1405167e244e73f7235657c11ebe4522aee007b2d0b4 (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  try rfl
theorem wFrameBytes_19 : frameBytes wProof withdrawalClaims 19 = some wFrame_19 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_19 19 540 [2] (by decide) wPieces_19 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 19 = 1275 by decide]
    have h1 : slice wProof 1275 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_right_eq _ _ 1275 5 379 (by decide) (by decide)).trans ((slice_cat_left _ _ 379 5 (by decide)).trans ((slice_cat_right_eq _ _ 379 5 123 (by decide) (by decide)).trans ((slice_cat_left _ _ 123 5 (by decide)).trans (slice_packed 128 0x21c02794337e956a80b883860ac4164c66b90218bdc7a6ab17c2f50407da901bafedd1c92a664420c538f7f486d097b283cc25b5ce84c60169eb63fe6afd6396c9f112a4a96c67382acc80bb76a854028c9257472f74f65c5aed2000dd5621e678e6206c186980f7bdfe136bbfce17f2d030879a5da267d1aeccf2da948 123 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_19; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_19; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x1f3a00f3192b66bf071771194c97acb52b7bf3e745d850985b8d1c6a401a69d85991063016c8d8e81ee348446215b1b77a3b087140a68bc41d23eca20721fda07cb40c9244aa8c3a15cb28ff3f7eccec6fb70d567ad80ce501a9771f6729cdb32573ac6d104617833fcd745d6fb1173b601c4a0f2f893cbe6d38930648c7def9 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x1cbcd96850667a5d23ae5c7f76ea07013bb308c817cee3eb1619f44c7790d5476c9179cd19bbd7884308435e35d8b6be6162600a52642852073c095873c0f809355c4a7847db178064ef7e526c51113014f8d9c75702268a78e8cf193ea47daf7bae15cc3f381a533dee6f900bff819411f037051b030d6a0f79157110e9e048 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x19075ce368f253010b1209fd689eda24692fa0420cc10a195c41cee917e4865a2075474226b6a66416c69ff1594713ae46ead98c49a0deb65b62d593559f7251279743f5666ae79e39ddc01f363432130032d8b256dfe3e3240e5b4e1340516a3fa7be072d1109b3065638e667f37edc0e22cf5e36fbdb460892f40265aad588 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x596dce519c2d3c7317c7b7722b96fc04616136e69d7c0484a3c6f023253ce283715225873801cfd5f97de51463c84ee54617d8b1e5dc1501cee0f802d4b87c603284c030d4535ef6cdc66256547c17f735de0a423b4ae15287b2acc14a061286bbbda19021560bf708c357a3bc746484744e1d823fb78f643e8054551ba4813 (by decide)) (wordsOK_packed 7 0x4c7185ce5ebf1405167e244e73f7235657c11ebe4522aee007b2d0b4 (by decide))))))
theorem wFrame_len_19 : (wFrame_19).length = 547 := by
  unfold wFrame_19 wBody_19
  simp [le32, D1Inst.T.Sized.size]
theorem wFrame_sig_19 :
    (wFrame_19)[0]?.getD 0 = 0 ∧ (wFrame_19)[1]?.getD 0 = 179 ∧
    (wFrame_19)[2]?.getD 0 = 2 ∧ (wFrame_19)[3]?.getD 0 = 28 ∧
    (wFrame_19)[56]?.getD 0 = 204 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_19 wBody_19
  have hpre : ([0, 179] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x1f3a00f3192b66bf071771194c97acb52b7bf3e745d850985b8d1c6a401a69d85991063016c8d8e81ee348446215b1b77a3b087140a68bc41d23eca20721fda07cb40c9244aa8c3a15cb28ff3f7eccec6fb70d567ad80ce501a9771f6729cdb32573ac6d104617833fcd745d6fb1173b601c4a0f2f893cbe6d38930648c7def9 49]; decide

def wBody_20 : Bytes := ((D1Inst.T.packed 128 0x6f47caec32f98a2337b11a4a64306f1c7da8412009e9c3c24efb6e053fb1615f684fdea21640f46c1587d88c54cdccb1189004ee12dba6c4003a78e656a1af50790551ad4d83ce646d795e5e5cf12872789bdbb469a0447c67d77ede1af24e1a0956273b6603d2e3099d8bf656ea61b7172791b2595758c0687797170a14a6af).data ++ ((D1Inst.T.packed 128 0x4839e9cc640d51b37f7fef81119fc10c22f3467044d409070c58249272833c7f4fdf83734f4b56e440a74c0d6b4f194b130d490b0fe64b6d095fd2f065b7e40e160a5cac7c10c8157eb434d22b0f6e2a0cd08007427150f86979664c6c92c6ac32a564720a88a95e02d72d7346f3dd0902b7341f57ba7ff110ce88334f6e7930).data ++ ((D1Inst.T.packed 128 0xd54720e72c25cf571bf578c656abb8b15c97f7935439f0f63deafc4220c253d0f3fd19c348ae7fa3eb8a48f5777c60a3115f50e0d090b196cd2ae74537cbf2a4d8a65973abc04fa395a264e5146751033e3f33d557589c81c13caf24e3a57902b2a6d10205955b43349ea1f23c3b80e511bc4184615c11a35fb6da159f6af46).data ++ ((D1Inst.T.packed 128 0x2837310e3357eda4285a9f4978d26da07138bff553b5079166da1e8d5b7f27815fa2be022ee696f0168f93b027be46db2bc1f9fe34cb27c204d843ec29d0b0534e50598c7a50633966c17c1d61afb94a1a37fd2c154b33971f2dcdd64ffeb2d12e05619e6a61c7896ab45bf31fa612c7349af41c3092a62c7dade1a5222b233c).data ++ (D1Inst.T.packed 28 0xe854c49654bc774689424534e410ffb4724c33756bbcbaf48eebef4).data))))
def wFrame_20 : Bytes := [0, 180] ++ ([2] ++ le32 540) ++ wBody_20
theorem wPieces_20 : Sequential.pieces wProof withdrawalClaims 20 540 = wBody_20 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 20 540 = slice x 1825 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_20
  refine (((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_split_eq _ _ 1825 540 95 445 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 1825 95 929 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 929 95 417 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 417 95 161 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 161 95 33 (by decide) (by decide)).trans (slice_packed 128 0x4fdea21640f46c1587d88c54cdccb1189004ee12dba6c4003a78e656a1af50790551ad4d83ce646d795e5e5cf12872789bdbb469a0447c67d77ede1af24e1a0956273b6603d2e3099d8bf656ea61b7172791b2595758c0687797170a14a6af0000021c024c7185ce5ebf1405167e244e73f7235657c11ebe4522aee007b2d0b4 33 95 0x4fdea21640f46c1587d88c54cdccb1189004ee12dba6c4003a78e656a1af50790551ad4d83ce646d795e5e5cf12872789bdbb469a0447c67d77ede1af24e1a0956273b6603d2e3099d8bf656ea61b7172791b2595758c0687797170a14a6af (by decide) rfl))))) ((slice_cat_left _ _ 0 445 (by decide)).trans ((slice_cat_left _ _ 0 445 (by decide)).trans ((slice_cat_split_eq _ _ 0 445 256 189 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xdf83734f4b56e440a74c0d6b4f194b130d490b0fe64b6d095fd2f065b7e40e160a5cac7c10c8157eb434d22b0f6e2a0cd08007427150f86979664c6c92c6ac32a564720a88a95e02d72d7346f3dd0902b7341f57ba7ff110ce88334f6e79306f47caec32f98a2337b11a4a64306f1c7da8412009e9c3c24efb6e053fb1615f68 0 128 0xdf83734f4b56e440a74c0d6b4f194b130d490b0fe64b6d095fd2f065b7e40e160a5cac7c10c8157eb434d22b0f6e2a0cd08007427150f86979664c6c92c6ac32a564720a88a95e02d72d7346f3dd0902b7341f57ba7ff110ce88334f6e79306f47caec32f98a2337b11a4a64306f1c7da8412009e9c3c24efb6e053fb1615f68 (by decide) rfl) (slice_packed 128 0x3fd19c348ae7fa3eb8a48f5777c60a3115f50e0d090b196cd2ae74537cbf2a4d8a65973abc04fa395a264e5146751033e3f33d557589c81c13caf24e3a57902b2a6d10205955b43349ea1f23c3b80e511bc4184615c11a35fb6da159f6af464839e9cc640d51b37f7fef81119fc10c22f3467044d409070c58249272833c7f4f 0 128 0x3fd19c348ae7fa3eb8a48f5777c60a3115f50e0d090b196cd2ae74537cbf2a4d8a65973abc04fa395a264e5146751033e3f33d557589c81c13caf24e3a57902b2a6d10205955b43349ea1f23c3b80e511bc4184615c11a35fb6da159f6af464839e9cc640d51b37f7fef81119fc10c22f3467044d409070c58249272833c7f4f (by decide) rfl))) ((slice_cat_split_eq _ _ 0 189 128 61 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xa2be022ee696f0168f93b027be46db2bc1f9fe34cb27c204d843ec29d0b0534e50598c7a50633966c17c1d61afb94a1a37fd2c154b33971f2dcdd64ffeb2d12e05619e6a61c7896ab45bf31fa612c7349af41c3092a62c7dade1a5222b233c0d54720e72c25cf571bf578c656abb8b15c97f7935439f0f63deafc4220c253d0f 0 128 0xa2be022ee696f0168f93b027be46db2bc1f9fe34cb27c204d843ec29d0b0534e50598c7a50633966c17c1d61afb94a1a37fd2c154b33971f2dcdd64ffeb2d12e05619e6a61c7896ab45bf31fa612c7349af41c3092a62c7dade1a5222b233c0d54720e72c25cf571bf578c656abb8b15c97f7935439f0f63deafc4220c253d0f (by decide) rfl) (slice_packed 128 0xd1bc21de47864eebce9771be436a70dc9c0c3fc8b2d179a744787e44784174c9aeeb2fe5fccc123fc1cb0a5aae0b5a32211058adbd9039d48da511e67c020000021c020e854c49654bc774689424534e410ffb4724c33756bbcbaf48eebef42837310e3357eda4285a9f4978d26da07138bff553b5079166da1e8d5b7f27815f 0 61 0xe854c49654bc774689424534e410ffb4724c33756bbcbaf48eebef42837310e3357eda4285a9f4978d26da07138bff553b5079166da1e8d5b7f27815f (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 33) (n := 95) (k := 128) (x := 0xdf83734f4b56e440a74c0d6b4f194b130d490b0fe64b6d095fd2f065b7e40e160a5cac7c10c8157eb434d22b0f6e2a0cd08007427150f86979664c6c92c6ac32a564720a88a95e02d72d7346f3dd0902b7341f57ba7ff110ce88334f6e79306f47caec32f98a2337b11a4a64306f1c7da8412009e9c3c24efb6e053fb1615f68) (lo := 0x6f47caec32f98a2337b11a4a64306f1c7da8412009e9c3c24efb6e053fb1615f68) (hi := 0xdf83734f4b56e440a74c0d6b4f194b130d490b0fe64b6d095fd2f065b7e40e160a5cac7c10c8157eb434d22b0f6e2a0cd08007427150f86979664c6c92c6ac32a564720a88a95e02d72d7346f3dd0902b7341f57ba7ff110ce88334f6e7930) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0x4fdea21640f46c1587d88c54cdccb1189004ee12dba6c4003a78e656a1af50790551ad4d83ce646d795e5e5cf12872789bdbb469a0447c67d77ede1af24e1a0956273b6603d2e3099d8bf656ea61b7172791b2595758c0687797170a14a6af) (y := 0x6f47caec32f98a2337b11a4a64306f1c7da8412009e9c3c24efb6e053fb1615f68) (z := 0x6f47caec32f98a2337b11a4a64306f1c7da8412009e9c3c24efb6e053fb1615f684fdea21640f46c1587d88c54cdccb1189004ee12dba6c4003a78e656a1af50790551ad4d83ce646d795e5e5cf12872789bdbb469a0447c67d77ede1af24e1a0956273b6603d2e3099d8bf656ea61b7172791b2595758c0687797170a14a6af) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 33) (n := 95) (k := 128) (x := 0x3fd19c348ae7fa3eb8a48f5777c60a3115f50e0d090b196cd2ae74537cbf2a4d8a65973abc04fa395a264e5146751033e3f33d557589c81c13caf24e3a57902b2a6d10205955b43349ea1f23c3b80e511bc4184615c11a35fb6da159f6af464839e9cc640d51b37f7fef81119fc10c22f3467044d409070c58249272833c7f4f) (lo := 0x4839e9cc640d51b37f7fef81119fc10c22f3467044d409070c58249272833c7f4f) (hi := 0x3fd19c348ae7fa3eb8a48f5777c60a3115f50e0d090b196cd2ae74537cbf2a4d8a65973abc04fa395a264e5146751033e3f33d557589c81c13caf24e3a57902b2a6d10205955b43349ea1f23c3b80e511bc4184615c11a35fb6da159f6af46) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0xdf83734f4b56e440a74c0d6b4f194b130d490b0fe64b6d095fd2f065b7e40e160a5cac7c10c8157eb434d22b0f6e2a0cd08007427150f86979664c6c92c6ac32a564720a88a95e02d72d7346f3dd0902b7341f57ba7ff110ce88334f6e7930) (y := 0x4839e9cc640d51b37f7fef81119fc10c22f3467044d409070c58249272833c7f4f) (z := 0x4839e9cc640d51b37f7fef81119fc10c22f3467044d409070c58249272833c7f4fdf83734f4b56e440a74c0d6b4f194b130d490b0fe64b6d095fd2f065b7e40e160a5cac7c10c8157eb434d22b0f6e2a0cd08007427150f86979664c6c92c6ac32a564720a88a95e02d72d7346f3dd0902b7341f57ba7ff110ce88334f6e7930) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 33) (n := 95) (k := 128) (x := 0xa2be022ee696f0168f93b027be46db2bc1f9fe34cb27c204d843ec29d0b0534e50598c7a50633966c17c1d61afb94a1a37fd2c154b33971f2dcdd64ffeb2d12e05619e6a61c7896ab45bf31fa612c7349af41c3092a62c7dade1a5222b233c0d54720e72c25cf571bf578c656abb8b15c97f7935439f0f63deafc4220c253d0f) (lo := 0xd54720e72c25cf571bf578c656abb8b15c97f7935439f0f63deafc4220c253d0f) (hi := 0xa2be022ee696f0168f93b027be46db2bc1f9fe34cb27c204d843ec29d0b0534e50598c7a50633966c17c1d61afb94a1a37fd2c154b33971f2dcdd64ffeb2d12e05619e6a61c7896ab45bf31fa612c7349af41c3092a62c7dade1a5222b233c) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0x3fd19c348ae7fa3eb8a48f5777c60a3115f50e0d090b196cd2ae74537cbf2a4d8a65973abc04fa395a264e5146751033e3f33d557589c81c13caf24e3a57902b2a6d10205955b43349ea1f23c3b80e511bc4184615c11a35fb6da159f6af46) (y := 0xd54720e72c25cf571bf578c656abb8b15c97f7935439f0f63deafc4220c253d0f) (z := 0xd54720e72c25cf571bf578c656abb8b15c97f7935439f0f63deafc4220c253d0f3fd19c348ae7fa3eb8a48f5777c60a3115f50e0d090b196cd2ae74537cbf2a4d8a65973abc04fa395a264e5146751033e3f33d557589c81c13caf24e3a57902b2a6d10205955b43349ea1f23c3b80e511bc4184615c11a35fb6da159f6af46) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 33) (n := 28) (k := 61) (x := 0xe854c49654bc774689424534e410ffb4724c33756bbcbaf48eebef42837310e3357eda4285a9f4978d26da07138bff553b5079166da1e8d5b7f27815f) (lo := 0x2837310e3357eda4285a9f4978d26da07138bff553b5079166da1e8d5b7f27815f) (hi := 0xe854c49654bc774689424534e410ffb4724c33756bbcbaf48eebef4) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0xa2be022ee696f0168f93b027be46db2bc1f9fe34cb27c204d843ec29d0b0534e50598c7a50633966c17c1d61afb94a1a37fd2c154b33971f2dcdd64ffeb2d12e05619e6a61c7896ab45bf31fa612c7349af41c3092a62c7dade1a5222b233c) (y := 0x2837310e3357eda4285a9f4978d26da07138bff553b5079166da1e8d5b7f27815f) (z := 0x2837310e3357eda4285a9f4978d26da07138bff553b5079166da1e8d5b7f27815fa2be022ee696f0168f93b027be46db2bc1f9fe34cb27c204d843ec29d0b0534e50598c7a50633966c17c1d61afb94a1a37fd2c154b33971f2dcdd64ffeb2d12e05619e6a61c7896ab45bf31fa612c7349af41c3092a62c7dade1a5222b233c) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_20 : frameBytes wProof withdrawalClaims 20 = some wFrame_20 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_20 20 540 [2] (by decide) wPieces_20 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 20 = 1820 by decide]
    have h1 : slice wProof 1820 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_right_eq _ _ 1820 5 924 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 924 5 412 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 412 5 156 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 156 5 28 (by decide) (by decide)).trans (slice_packed 128 0x4fdea21640f46c1587d88c54cdccb1189004ee12dba6c4003a78e656a1af50790551ad4d83ce646d795e5e5cf12872789bdbb469a0447c67d77ede1af24e1a0956273b6603d2e3099d8bf656ea61b7172791b2595758c0687797170a14a6af0000021c024c7185ce5ebf1405167e244e73f7235657c11ebe4522aee007b2d0b4 28 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_20; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_20; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x6f47caec32f98a2337b11a4a64306f1c7da8412009e9c3c24efb6e053fb1615f684fdea21640f46c1587d88c54cdccb1189004ee12dba6c4003a78e656a1af50790551ad4d83ce646d795e5e5cf12872789bdbb469a0447c67d77ede1af24e1a0956273b6603d2e3099d8bf656ea61b7172791b2595758c0687797170a14a6af (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x4839e9cc640d51b37f7fef81119fc10c22f3467044d409070c58249272833c7f4fdf83734f4b56e440a74c0d6b4f194b130d490b0fe64b6d095fd2f065b7e40e160a5cac7c10c8157eb434d22b0f6e2a0cd08007427150f86979664c6c92c6ac32a564720a88a95e02d72d7346f3dd0902b7341f57ba7ff110ce88334f6e7930 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0xd54720e72c25cf571bf578c656abb8b15c97f7935439f0f63deafc4220c253d0f3fd19c348ae7fa3eb8a48f5777c60a3115f50e0d090b196cd2ae74537cbf2a4d8a65973abc04fa395a264e5146751033e3f33d557589c81c13caf24e3a57902b2a6d10205955b43349ea1f23c3b80e511bc4184615c11a35fb6da159f6af46 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x2837310e3357eda4285a9f4978d26da07138bff553b5079166da1e8d5b7f27815fa2be022ee696f0168f93b027be46db2bc1f9fe34cb27c204d843ec29d0b0534e50598c7a50633966c17c1d61afb94a1a37fd2c154b33971f2dcdd64ffeb2d12e05619e6a61c7896ab45bf31fa612c7349af41c3092a62c7dade1a5222b233c (by decide)) (wordsOK_packed 7 0xe854c49654bc774689424534e410ffb4724c33756bbcbaf48eebef4 (by decide))))))
theorem wFrame_len_20 : (wFrame_20).length = 547 := by
  unfold wFrame_20 wBody_20
  simp [le32, D1Inst.T.Sized.size]
theorem wFrame_sig_20 :
    (wFrame_20)[0]?.getD 0 = 0 ∧ (wFrame_20)[1]?.getD 0 = 180 ∧
    (wFrame_20)[2]?.getD 0 = 2 ∧ (wFrame_20)[3]?.getD 0 = 28 ∧
    (wFrame_20)[56]?.getD 0 = 40 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_20 wBody_20
  have hpre : ([0, 180] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x6f47caec32f98a2337b11a4a64306f1c7da8412009e9c3c24efb6e053fb1615f684fdea21640f46c1587d88c54cdccb1189004ee12dba6c4003a78e656a1af50790551ad4d83ce646d795e5e5cf12872789bdbb469a0447c67d77ede1af24e1a0956273b6603d2e3099d8bf656ea61b7172791b2595758c0687797170a14a6af 49]; decide

def wBody_21 : Bytes := ((D1Inst.T.packed 128 0x1d115acf0ea941a97f13107e01651eca1c8488d71f3a782d034fecd14fb270607cbb88e443ec8ede5f9b614d1b49d5f05481a7c4024a6a3a412eb760043d412a6b6ed1bc21de47864eebce9771be436a70dc9c0c3fc8b2d179a744787e44784174c9aeeb2fe5fccc123fc1cb0a5aae0b5a32211058adbd9039d48da511e67c02).data ++ ((D1Inst.T.packed 128 0x31bf6bb65e6ff25831a0d4450f1b718e60f672362f3a0ff966c497ef35ad1d5f7d73805a08e8ef6d1b7905e06de370641c0b33ee67194995498e8141276f77572860404675090d520be57bae108f2002608974e2290e9acf7a6faf613b4e8caf5a457adb538f6a831c1d4d8713095ae260809c4406704cf92ca4ea956bbb0dd3).data ++ ((D1Inst.T.packed 128 0x5ea504897f5c39ab40ad716b4c1e71080a64821b29f5d47a61dbb4e16b9a9cbb30cc98715670145d4d8b300a49cebf951ea2b0d31cf75d0832b99ac842f2374843a462d23ef38a3079af5ef053e0b26e5110ac3a2802d130266912f343cc55315c5be31827fee4e33314b3a81cdd19ec2161df235fb7a98248d39a7b4f5ab72f).data ++ ((D1Inst.T.packed 128 0x4c689e0468c192af359ca3ce6a8f3448246d202b1e22e0e34b14e33a127013016e65306504e8d33f616f6bcd075bebe5309994b513bd202b0ad054f43a5676894c35ca81725c6c895d14ed3f0959923a1db8c33868039f6a723e3ab8499d7d734823ae621ea6ba486118c21958b48c97226ff94e2288bc23581e60d11c2579e9).data ++ (D1Inst.T.packed 28 0x2148d3600d1948834920248b30ecec063dfe64c74cc5558207b3bd1e).data))))
def wFrame_21 : Bytes := [0, 181] ++ ([2] ++ le32 540) ++ wBody_21
theorem wPieces_21 : Sequential.pieces wProof withdrawalClaims 21 540 = wBody_21 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 21 540 = slice x 2370 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_21
  refine (((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_right_eq _ _ 2370 540 450 (by decide) (by decide)).trans ((slice_cat_left _ _ 450 540 (by decide)).trans ((slice_cat_split_eq _ _ 450 540 62 478 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 450 62 194 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 194 62 66 (by decide) (by decide)).trans (slice_packed 128 0xd1bc21de47864eebce9771be436a70dc9c0c3fc8b2d179a744787e44784174c9aeeb2fe5fccc123fc1cb0a5aae0b5a32211058adbd9039d48da511e67c020000021c020e854c49654bc774689424534e410ffb4724c33756bbcbaf48eebef42837310e3357eda4285a9f4978d26da07138bff553b5079166da1e8d5b7f27815f 66 62 0xd1bc21de47864eebce9771be436a70dc9c0c3fc8b2d179a744787e44784174c9aeeb2fe5fccc123fc1cb0a5aae0b5a32211058adbd9039d48da511e67c02 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 478 256 222 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x404675090d520be57bae108f2002608974e2290e9acf7a6faf613b4e8caf5a457adb538f6a831c1d4d8713095ae260809c4406704cf92ca4ea956bbb0dd31d115acf0ea941a97f13107e01651eca1c8488d71f3a782d034fecd14fb270607cbb88e443ec8ede5f9b614d1b49d5f05481a7c4024a6a3a412eb760043d412a6b6e 0 128 0x404675090d520be57bae108f2002608974e2290e9acf7a6faf613b4e8caf5a457adb538f6a831c1d4d8713095ae260809c4406704cf92ca4ea956bbb0dd31d115acf0ea941a97f13107e01651eca1c8488d71f3a782d034fecd14fb270607cbb88e443ec8ede5f9b614d1b49d5f05481a7c4024a6a3a412eb760043d412a6b6e (by decide) rfl) (slice_packed 128 0x62d23ef38a3079af5ef053e0b26e5110ac3a2802d130266912f343cc55315c5be31827fee4e33314b3a81cdd19ec2161df235fb7a98248d39a7b4f5ab72f31bf6bb65e6ff25831a0d4450f1b718e60f672362f3a0ff966c497ef35ad1d5f7d73805a08e8ef6d1b7905e06de370641c0b33ee67194995498e8141276f77572860 0 128 0x62d23ef38a3079af5ef053e0b26e5110ac3a2802d130266912f343cc55315c5be31827fee4e33314b3a81cdd19ec2161df235fb7a98248d39a7b4f5ab72f31bf6bb65e6ff25831a0d4450f1b718e60f672362f3a0ff966c497ef35ad1d5f7d73805a08e8ef6d1b7905e06de370641c0b33ee67194995498e8141276f77572860 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 222 128 94 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xca81725c6c895d14ed3f0959923a1db8c33868039f6a723e3ab8499d7d734823ae621ea6ba486118c21958b48c97226ff94e2288bc23581e60d11c2579e95ea504897f5c39ab40ad716b4c1e71080a64821b29f5d47a61dbb4e16b9a9cbb30cc98715670145d4d8b300a49cebf951ea2b0d31cf75d0832b99ac842f2374843a4 0 128 0xca81725c6c895d14ed3f0959923a1db8c33868039f6a723e3ab8499d7d734823ae621ea6ba486118c21958b48c97226ff94e2288bc23581e60d11c2579e95ea504897f5c39ab40ad716b4c1e71080a64821b29f5d47a61dbb4e16b9a9cbb30cc98715670145d4d8b300a49cebf951ea2b0d31cf75d0832b99ac842f2374843a4 (by decide) rfl) (slice_packed 128 0x8549048a7e673e27a17eaa54067a2e09ac20d763c5348bb8ba7b4bd8ea0000021c022148d3600d1948834920248b30ecec063dfe64c74cc5558207b3bd1e4c689e0468c192af359ca3ce6a8f3448246d202b1e22e0e34b14e33a127013016e65306504e8d33f616f6bcd075bebe5309994b513bd202b0ad054f43a5676894c35 0 94 0x2148d3600d1948834920248b30ecec063dfe64c74cc5558207b3bd1e4c689e0468c192af359ca3ce6a8f3448246d202b1e22e0e34b14e33a127013016e65306504e8d33f616f6bcd075bebe5309994b513bd202b0ad054f43a5676894c35 (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 66) (n := 62) (k := 128) (x := 0x404675090d520be57bae108f2002608974e2290e9acf7a6faf613b4e8caf5a457adb538f6a831c1d4d8713095ae260809c4406704cf92ca4ea956bbb0dd31d115acf0ea941a97f13107e01651eca1c8488d71f3a782d034fecd14fb270607cbb88e443ec8ede5f9b614d1b49d5f05481a7c4024a6a3a412eb760043d412a6b6e) (lo := 0x1d115acf0ea941a97f13107e01651eca1c8488d71f3a782d034fecd14fb270607cbb88e443ec8ede5f9b614d1b49d5f05481a7c4024a6a3a412eb760043d412a6b6e) (hi := 0x404675090d520be57bae108f2002608974e2290e9acf7a6faf613b4e8caf5a457adb538f6a831c1d4d8713095ae260809c4406704cf92ca4ea956bbb0dd3) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0xd1bc21de47864eebce9771be436a70dc9c0c3fc8b2d179a744787e44784174c9aeeb2fe5fccc123fc1cb0a5aae0b5a32211058adbd9039d48da511e67c02) (y := 0x1d115acf0ea941a97f13107e01651eca1c8488d71f3a782d034fecd14fb270607cbb88e443ec8ede5f9b614d1b49d5f05481a7c4024a6a3a412eb760043d412a6b6e) (z := 0x1d115acf0ea941a97f13107e01651eca1c8488d71f3a782d034fecd14fb270607cbb88e443ec8ede5f9b614d1b49d5f05481a7c4024a6a3a412eb760043d412a6b6ed1bc21de47864eebce9771be436a70dc9c0c3fc8b2d179a744787e44784174c9aeeb2fe5fccc123fc1cb0a5aae0b5a32211058adbd9039d48da511e67c02) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 66) (n := 62) (k := 128) (x := 0x62d23ef38a3079af5ef053e0b26e5110ac3a2802d130266912f343cc55315c5be31827fee4e33314b3a81cdd19ec2161df235fb7a98248d39a7b4f5ab72f31bf6bb65e6ff25831a0d4450f1b718e60f672362f3a0ff966c497ef35ad1d5f7d73805a08e8ef6d1b7905e06de370641c0b33ee67194995498e8141276f77572860) (lo := 0x31bf6bb65e6ff25831a0d4450f1b718e60f672362f3a0ff966c497ef35ad1d5f7d73805a08e8ef6d1b7905e06de370641c0b33ee67194995498e8141276f77572860) (hi := 0x62d23ef38a3079af5ef053e0b26e5110ac3a2802d130266912f343cc55315c5be31827fee4e33314b3a81cdd19ec2161df235fb7a98248d39a7b4f5ab72f) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0x404675090d520be57bae108f2002608974e2290e9acf7a6faf613b4e8caf5a457adb538f6a831c1d4d8713095ae260809c4406704cf92ca4ea956bbb0dd3) (y := 0x31bf6bb65e6ff25831a0d4450f1b718e60f672362f3a0ff966c497ef35ad1d5f7d73805a08e8ef6d1b7905e06de370641c0b33ee67194995498e8141276f77572860) (z := 0x31bf6bb65e6ff25831a0d4450f1b718e60f672362f3a0ff966c497ef35ad1d5f7d73805a08e8ef6d1b7905e06de370641c0b33ee67194995498e8141276f77572860404675090d520be57bae108f2002608974e2290e9acf7a6faf613b4e8caf5a457adb538f6a831c1d4d8713095ae260809c4406704cf92ca4ea956bbb0dd3) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 66) (n := 62) (k := 128) (x := 0xca81725c6c895d14ed3f0959923a1db8c33868039f6a723e3ab8499d7d734823ae621ea6ba486118c21958b48c97226ff94e2288bc23581e60d11c2579e95ea504897f5c39ab40ad716b4c1e71080a64821b29f5d47a61dbb4e16b9a9cbb30cc98715670145d4d8b300a49cebf951ea2b0d31cf75d0832b99ac842f2374843a4) (lo := 0x5ea504897f5c39ab40ad716b4c1e71080a64821b29f5d47a61dbb4e16b9a9cbb30cc98715670145d4d8b300a49cebf951ea2b0d31cf75d0832b99ac842f2374843a4) (hi := 0xca81725c6c895d14ed3f0959923a1db8c33868039f6a723e3ab8499d7d734823ae621ea6ba486118c21958b48c97226ff94e2288bc23581e60d11c2579e9) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0x62d23ef38a3079af5ef053e0b26e5110ac3a2802d130266912f343cc55315c5be31827fee4e33314b3a81cdd19ec2161df235fb7a98248d39a7b4f5ab72f) (y := 0x5ea504897f5c39ab40ad716b4c1e71080a64821b29f5d47a61dbb4e16b9a9cbb30cc98715670145d4d8b300a49cebf951ea2b0d31cf75d0832b99ac842f2374843a4) (z := 0x5ea504897f5c39ab40ad716b4c1e71080a64821b29f5d47a61dbb4e16b9a9cbb30cc98715670145d4d8b300a49cebf951ea2b0d31cf75d0832b99ac842f2374843a462d23ef38a3079af5ef053e0b26e5110ac3a2802d130266912f343cc55315c5be31827fee4e33314b3a81cdd19ec2161df235fb7a98248d39a7b4f5ab72f) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 66) (n := 28) (k := 94) (x := 0x2148d3600d1948834920248b30ecec063dfe64c74cc5558207b3bd1e4c689e0468c192af359ca3ce6a8f3448246d202b1e22e0e34b14e33a127013016e65306504e8d33f616f6bcd075bebe5309994b513bd202b0ad054f43a5676894c35) (lo := 0x4c689e0468c192af359ca3ce6a8f3448246d202b1e22e0e34b14e33a127013016e65306504e8d33f616f6bcd075bebe5309994b513bd202b0ad054f43a5676894c35) (hi := 0x2148d3600d1948834920248b30ecec063dfe64c74cc5558207b3bd1e) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0xca81725c6c895d14ed3f0959923a1db8c33868039f6a723e3ab8499d7d734823ae621ea6ba486118c21958b48c97226ff94e2288bc23581e60d11c2579e9) (y := 0x4c689e0468c192af359ca3ce6a8f3448246d202b1e22e0e34b14e33a127013016e65306504e8d33f616f6bcd075bebe5309994b513bd202b0ad054f43a5676894c35) (z := 0x4c689e0468c192af359ca3ce6a8f3448246d202b1e22e0e34b14e33a127013016e65306504e8d33f616f6bcd075bebe5309994b513bd202b0ad054f43a5676894c35ca81725c6c895d14ed3f0959923a1db8c33868039f6a723e3ab8499d7d734823ae621ea6ba486118c21958b48c97226ff94e2288bc23581e60d11c2579e9) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_21 : frameBytes wProof withdrawalClaims 21 = some wFrame_21 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_21 21 540 [2] (by decide) wPieces_21 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 21 = 2365 by decide]
    have h1 : slice wProof 2365 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_right_eq _ _ 2365 5 445 (by decide) (by decide)).trans ((slice_cat_left _ _ 445 5 (by decide)).trans ((slice_cat_left _ _ 445 5 (by decide)).trans ((slice_cat_right_eq _ _ 445 5 189 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 189 5 61 (by decide) (by decide)).trans (slice_packed 128 0xd1bc21de47864eebce9771be436a70dc9c0c3fc8b2d179a744787e44784174c9aeeb2fe5fccc123fc1cb0a5aae0b5a32211058adbd9039d48da511e67c020000021c020e854c49654bc774689424534e410ffb4724c33756bbcbaf48eebef42837310e3357eda4285a9f4978d26da07138bff553b5079166da1e8d5b7f27815f 61 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_21; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_21; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x1d115acf0ea941a97f13107e01651eca1c8488d71f3a782d034fecd14fb270607cbb88e443ec8ede5f9b614d1b49d5f05481a7c4024a6a3a412eb760043d412a6b6ed1bc21de47864eebce9771be436a70dc9c0c3fc8b2d179a744787e44784174c9aeeb2fe5fccc123fc1cb0a5aae0b5a32211058adbd9039d48da511e67c02 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x31bf6bb65e6ff25831a0d4450f1b718e60f672362f3a0ff966c497ef35ad1d5f7d73805a08e8ef6d1b7905e06de370641c0b33ee67194995498e8141276f77572860404675090d520be57bae108f2002608974e2290e9acf7a6faf613b4e8caf5a457adb538f6a831c1d4d8713095ae260809c4406704cf92ca4ea956bbb0dd3 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x5ea504897f5c39ab40ad716b4c1e71080a64821b29f5d47a61dbb4e16b9a9cbb30cc98715670145d4d8b300a49cebf951ea2b0d31cf75d0832b99ac842f2374843a462d23ef38a3079af5ef053e0b26e5110ac3a2802d130266912f343cc55315c5be31827fee4e33314b3a81cdd19ec2161df235fb7a98248d39a7b4f5ab72f (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x4c689e0468c192af359ca3ce6a8f3448246d202b1e22e0e34b14e33a127013016e65306504e8d33f616f6bcd075bebe5309994b513bd202b0ad054f43a5676894c35ca81725c6c895d14ed3f0959923a1db8c33868039f6a723e3ab8499d7d734823ae621ea6ba486118c21958b48c97226ff94e2288bc23581e60d11c2579e9 (by decide)) (wordsOK_packed 7 0x2148d3600d1948834920248b30ecec063dfe64c74cc5558207b3bd1e (by decide))))))
theorem wFrame_len_21 : (wFrame_21).length = 547 := by
  unfold wFrame_21 wBody_21
  simp [le32, D1Inst.T.Sized.size]
theorem wFrame_sig_21 :
    (wFrame_21)[0]?.getD 0 = 0 ∧ (wFrame_21)[1]?.getD 0 = 181 ∧
    (wFrame_21)[2]?.getD 0 = 2 ∧ (wFrame_21)[3]?.getD 0 = 28 ∧
    (wFrame_21)[56]?.getD 0 = 67 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_21 wBody_21
  have hpre : ([0, 181] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x1d115acf0ea941a97f13107e01651eca1c8488d71f3a782d034fecd14fb270607cbb88e443ec8ede5f9b614d1b49d5f05481a7c4024a6a3a412eb760043d412a6b6ed1bc21de47864eebce9771be436a70dc9c0c3fc8b2d179a744787e44784174c9aeeb2fe5fccc123fc1cb0a5aae0b5a32211058adbd9039d48da511e67c02 49]; decide

def wBody_22 : Bytes := ((D1Inst.T.packed 128 0xf2f7d0e261214c261f4cc4d16f7fd0f669cb5562dd51dbf2df5641b6636f6963a858e3e56c231796f505a6f45d9008e053413ea64a01d5471c399cf05a9cb502364b8ab49887ada4f33b59263667b1a03c6508c3fbd63f80e9bc0c7424931a526da4a8549048a7e673e27a17eaa54067a2e09ac20d763c5348bb8ba7b4bd8ea).data ++ ((D1Inst.T.packed 128 0x6586902e4a67614778670e65446228d04e13823d26b950831912bb432324937a4e47fbdd52a7f1ca754f9bc14158336618cbd7e232d8040274b951d65fbd7c8a0f86dbdd5ed451505f836d4304fe8b282c6fbec2001f935211c83cba76c4c0c518939a65611381a966be6da154edc6c37f0f28020beb4f466cb3a3aa5e75be10).data ++ ((D1Inst.T.packed 128 0x68ebffb57a80e23a73b82eec592c070b2feb00e630fec3b00731993262a38fcb126547ee126fcbd83ab57ecd08bdb1f34b7149486036683a58f4ac0f2307bb6d6d9a282153f76e1b146eaee1024b1384770eaa0d74e57e262253ec1a150d52b0498b7cfb07e502dd510ddca2678d6cf663621a6d0f09d99f28fe94620f15b53b).data ++ ((D1Inst.T.packed 128 0x50c9e13249d4c07e0b48dce76aa1897a5014395a77930c5d6f3838485188d2e47196a33439e4303c502b433c0373d0884d5c073d60d93d96601c291908ee2cfc63b5c6fe3bc425d21e4629f342f665cb14e10a9a042b64a36854f86b2a861a9211dd5178799a0911384853d37912b096506f0c694cc0abec56adcfd00c19b986).data ++ (D1Inst.T.packed 28 0x44ecd03a39196a861810b3ac180086e92cc914df6acb5bff120c563c).data))))
def wFrame_22 : Bytes := [0, 182] ++ ([2] ++ le32 540) ++ wBody_22
theorem wPieces_22 : Sequential.pieces wProof withdrawalClaims 22 540 = wBody_22 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 22 540 = slice x 2915 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_22
  refine (((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_right_eq _ _ 2915 540 995 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 995 540 29 511 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 995 29 483 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 483 29 227 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 227 29 99 (by decide) (by decide)).trans (slice_packed 128 0x8549048a7e673e27a17eaa54067a2e09ac20d763c5348bb8ba7b4bd8ea0000021c022148d3600d1948834920248b30ecec063dfe64c74cc5558207b3bd1e4c689e0468c192af359ca3ce6a8f3448246d202b1e22e0e34b14e33a127013016e65306504e8d33f616f6bcd075bebe5309994b513bd202b0ad054f43a5676894c35 99 29 0x8549048a7e673e27a17eaa54067a2e09ac20d763c5348bb8ba7b4bd8ea (by decide) rfl)))) ((slice_cat_left _ _ 0 511 (by decide)).trans ((slice_cat_split_eq _ _ 0 511 256 255 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x65611381a966be6da154edc6c37f0f28020beb4f466cb3a3aa5e75be100f2f7d0e261214c261f4cc4d16f7fd0f669cb5562dd51dbf2df5641b6636f6963a858e3e56c231796f505a6f45d9008e053413ea64a01d5471c399cf05a9cb502364b8ab49887ada4f33b59263667b1a03c6508c3fbd63f80e9bc0c7424931a526da4a 0 128 0x65611381a966be6da154edc6c37f0f28020beb4f466cb3a3aa5e75be100f2f7d0e261214c261f4cc4d16f7fd0f669cb5562dd51dbf2df5641b6636f6963a858e3e56c231796f505a6f45d9008e053413ea64a01d5471c399cf05a9cb502364b8ab49887ada4f33b59263667b1a03c6508c3fbd63f80e9bc0c7424931a526da4a (by decide) rfl) (slice_packed 128 0xfb07e502dd510ddca2678d6cf663621a6d0f09d99f28fe94620f15b53b6586902e4a67614778670e65446228d04e13823d26b950831912bb432324937a4e47fbdd52a7f1ca754f9bc14158336618cbd7e232d8040274b951d65fbd7c8a0f86dbdd5ed451505f836d4304fe8b282c6fbec2001f935211c83cba76c4c0c518939a 0 128 0xfb07e502dd510ddca2678d6cf663621a6d0f09d99f28fe94620f15b53b6586902e4a67614778670e65446228d04e13823d26b950831912bb432324937a4e47fbdd52a7f1ca754f9bc14158336618cbd7e232d8040274b951d65fbd7c8a0f86dbdd5ed451505f836d4304fe8b282c6fbec2001f935211c83cba76c4c0c518939a (by decide) rfl))) ((slice_cat_split_eq _ _ 0 255 128 127 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x78799a0911384853d37912b096506f0c694cc0abec56adcfd00c19b98668ebffb57a80e23a73b82eec592c070b2feb00e630fec3b00731993262a38fcb126547ee126fcbd83ab57ecd08bdb1f34b7149486036683a58f4ac0f2307bb6d6d9a282153f76e1b146eaee1024b1384770eaa0d74e57e262253ec1a150d52b0498b7c 0 128 0x78799a0911384853d37912b096506f0c694cc0abec56adcfd00c19b98668ebffb57a80e23a73b82eec592c070b2feb00e630fec3b00731993262a38fcb126547ee126fcbd83ab57ecd08bdb1f34b7149486036683a58f4ac0f2307bb6d6d9a282153f76e1b146eaee1024b1384770eaa0d74e57e262253ec1a150d52b0498b7c (by decide) rfl) (slice_packed 128 0x244ecd03a39196a861810b3ac180086e92cc914df6acb5bff120c563c50c9e13249d4c07e0b48dce76aa1897a5014395a77930c5d6f3838485188d2e47196a33439e4303c502b433c0373d0884d5c073d60d93d96601c291908ee2cfc63b5c6fe3bc425d21e4629f342f665cb14e10a9a042b64a36854f86b2a861a9211dd51 0 127 0x44ecd03a39196a861810b3ac180086e92cc914df6acb5bff120c563c50c9e13249d4c07e0b48dce76aa1897a5014395a77930c5d6f3838485188d2e47196a33439e4303c502b433c0373d0884d5c073d60d93d96601c291908ee2cfc63b5c6fe3bc425d21e4629f342f665cb14e10a9a042b64a36854f86b2a861a9211dd51 (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 99) (n := 29) (k := 128) (x := 0x65611381a966be6da154edc6c37f0f28020beb4f466cb3a3aa5e75be100f2f7d0e261214c261f4cc4d16f7fd0f669cb5562dd51dbf2df5641b6636f6963a858e3e56c231796f505a6f45d9008e053413ea64a01d5471c399cf05a9cb502364b8ab49887ada4f33b59263667b1a03c6508c3fbd63f80e9bc0c7424931a526da4a) (lo := 0xf2f7d0e261214c261f4cc4d16f7fd0f669cb5562dd51dbf2df5641b6636f6963a858e3e56c231796f505a6f45d9008e053413ea64a01d5471c399cf05a9cb502364b8ab49887ada4f33b59263667b1a03c6508c3fbd63f80e9bc0c7424931a526da4a) (hi := 0x65611381a966be6da154edc6c37f0f28020beb4f466cb3a3aa5e75be10) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0x8549048a7e673e27a17eaa54067a2e09ac20d763c5348bb8ba7b4bd8ea) (y := 0xf2f7d0e261214c261f4cc4d16f7fd0f669cb5562dd51dbf2df5641b6636f6963a858e3e56c231796f505a6f45d9008e053413ea64a01d5471c399cf05a9cb502364b8ab49887ada4f33b59263667b1a03c6508c3fbd63f80e9bc0c7424931a526da4a) (z := 0xf2f7d0e261214c261f4cc4d16f7fd0f669cb5562dd51dbf2df5641b6636f6963a858e3e56c231796f505a6f45d9008e053413ea64a01d5471c399cf05a9cb502364b8ab49887ada4f33b59263667b1a03c6508c3fbd63f80e9bc0c7424931a526da4a8549048a7e673e27a17eaa54067a2e09ac20d763c5348bb8ba7b4bd8ea) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 99) (n := 29) (k := 128) (x := 0xfb07e502dd510ddca2678d6cf663621a6d0f09d99f28fe94620f15b53b6586902e4a67614778670e65446228d04e13823d26b950831912bb432324937a4e47fbdd52a7f1ca754f9bc14158336618cbd7e232d8040274b951d65fbd7c8a0f86dbdd5ed451505f836d4304fe8b282c6fbec2001f935211c83cba76c4c0c518939a) (lo := 0x6586902e4a67614778670e65446228d04e13823d26b950831912bb432324937a4e47fbdd52a7f1ca754f9bc14158336618cbd7e232d8040274b951d65fbd7c8a0f86dbdd5ed451505f836d4304fe8b282c6fbec2001f935211c83cba76c4c0c518939a) (hi := 0xfb07e502dd510ddca2678d6cf663621a6d0f09d99f28fe94620f15b53b) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0x65611381a966be6da154edc6c37f0f28020beb4f466cb3a3aa5e75be10) (y := 0x6586902e4a67614778670e65446228d04e13823d26b950831912bb432324937a4e47fbdd52a7f1ca754f9bc14158336618cbd7e232d8040274b951d65fbd7c8a0f86dbdd5ed451505f836d4304fe8b282c6fbec2001f935211c83cba76c4c0c518939a) (z := 0x6586902e4a67614778670e65446228d04e13823d26b950831912bb432324937a4e47fbdd52a7f1ca754f9bc14158336618cbd7e232d8040274b951d65fbd7c8a0f86dbdd5ed451505f836d4304fe8b282c6fbec2001f935211c83cba76c4c0c518939a65611381a966be6da154edc6c37f0f28020beb4f466cb3a3aa5e75be10) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 99) (n := 29) (k := 128) (x := 0x78799a0911384853d37912b096506f0c694cc0abec56adcfd00c19b98668ebffb57a80e23a73b82eec592c070b2feb00e630fec3b00731993262a38fcb126547ee126fcbd83ab57ecd08bdb1f34b7149486036683a58f4ac0f2307bb6d6d9a282153f76e1b146eaee1024b1384770eaa0d74e57e262253ec1a150d52b0498b7c) (lo := 0x68ebffb57a80e23a73b82eec592c070b2feb00e630fec3b00731993262a38fcb126547ee126fcbd83ab57ecd08bdb1f34b7149486036683a58f4ac0f2307bb6d6d9a282153f76e1b146eaee1024b1384770eaa0d74e57e262253ec1a150d52b0498b7c) (hi := 0x78799a0911384853d37912b096506f0c694cc0abec56adcfd00c19b986) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0xfb07e502dd510ddca2678d6cf663621a6d0f09d99f28fe94620f15b53b) (y := 0x68ebffb57a80e23a73b82eec592c070b2feb00e630fec3b00731993262a38fcb126547ee126fcbd83ab57ecd08bdb1f34b7149486036683a58f4ac0f2307bb6d6d9a282153f76e1b146eaee1024b1384770eaa0d74e57e262253ec1a150d52b0498b7c) (z := 0x68ebffb57a80e23a73b82eec592c070b2feb00e630fec3b00731993262a38fcb126547ee126fcbd83ab57ecd08bdb1f34b7149486036683a58f4ac0f2307bb6d6d9a282153f76e1b146eaee1024b1384770eaa0d74e57e262253ec1a150d52b0498b7cfb07e502dd510ddca2678d6cf663621a6d0f09d99f28fe94620f15b53b) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 99) (n := 28) (k := 127) (x := 0x44ecd03a39196a861810b3ac180086e92cc914df6acb5bff120c563c50c9e13249d4c07e0b48dce76aa1897a5014395a77930c5d6f3838485188d2e47196a33439e4303c502b433c0373d0884d5c073d60d93d96601c291908ee2cfc63b5c6fe3bc425d21e4629f342f665cb14e10a9a042b64a36854f86b2a861a9211dd51) (lo := 0x50c9e13249d4c07e0b48dce76aa1897a5014395a77930c5d6f3838485188d2e47196a33439e4303c502b433c0373d0884d5c073d60d93d96601c291908ee2cfc63b5c6fe3bc425d21e4629f342f665cb14e10a9a042b64a36854f86b2a861a9211dd51) (hi := 0x44ecd03a39196a861810b3ac180086e92cc914df6acb5bff120c563c) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0x78799a0911384853d37912b096506f0c694cc0abec56adcfd00c19b986) (y := 0x50c9e13249d4c07e0b48dce76aa1897a5014395a77930c5d6f3838485188d2e47196a33439e4303c502b433c0373d0884d5c073d60d93d96601c291908ee2cfc63b5c6fe3bc425d21e4629f342f665cb14e10a9a042b64a36854f86b2a861a9211dd51) (z := 0x50c9e13249d4c07e0b48dce76aa1897a5014395a77930c5d6f3838485188d2e47196a33439e4303c502b433c0373d0884d5c073d60d93d96601c291908ee2cfc63b5c6fe3bc425d21e4629f342f665cb14e10a9a042b64a36854f86b2a861a9211dd5178799a0911384853d37912b096506f0c694cc0abec56adcfd00c19b986) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_22 : frameBytes wProof withdrawalClaims 22 = some wFrame_22 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_22 22 540 [2] (by decide) wPieces_22 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 22 = 2910 by decide]
    have h1 : slice wProof 2910 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_right_eq _ _ 2910 5 990 (by decide) (by decide)).trans ((slice_cat_left _ _ 990 5 (by decide)).trans ((slice_cat_right_eq _ _ 990 5 478 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 478 5 222 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 222 5 94 (by decide) (by decide)).trans (slice_packed 128 0x8549048a7e673e27a17eaa54067a2e09ac20d763c5348bb8ba7b4bd8ea0000021c022148d3600d1948834920248b30ecec063dfe64c74cc5558207b3bd1e4c689e0468c192af359ca3ce6a8f3448246d202b1e22e0e34b14e33a127013016e65306504e8d33f616f6bcd075bebe5309994b513bd202b0ad054f43a5676894c35 94 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_22; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_22; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0xf2f7d0e261214c261f4cc4d16f7fd0f669cb5562dd51dbf2df5641b6636f6963a858e3e56c231796f505a6f45d9008e053413ea64a01d5471c399cf05a9cb502364b8ab49887ada4f33b59263667b1a03c6508c3fbd63f80e9bc0c7424931a526da4a8549048a7e673e27a17eaa54067a2e09ac20d763c5348bb8ba7b4bd8ea (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x6586902e4a67614778670e65446228d04e13823d26b950831912bb432324937a4e47fbdd52a7f1ca754f9bc14158336618cbd7e232d8040274b951d65fbd7c8a0f86dbdd5ed451505f836d4304fe8b282c6fbec2001f935211c83cba76c4c0c518939a65611381a966be6da154edc6c37f0f28020beb4f466cb3a3aa5e75be10 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x68ebffb57a80e23a73b82eec592c070b2feb00e630fec3b00731993262a38fcb126547ee126fcbd83ab57ecd08bdb1f34b7149486036683a58f4ac0f2307bb6d6d9a282153f76e1b146eaee1024b1384770eaa0d74e57e262253ec1a150d52b0498b7cfb07e502dd510ddca2678d6cf663621a6d0f09d99f28fe94620f15b53b (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x50c9e13249d4c07e0b48dce76aa1897a5014395a77930c5d6f3838485188d2e47196a33439e4303c502b433c0373d0884d5c073d60d93d96601c291908ee2cfc63b5c6fe3bc425d21e4629f342f665cb14e10a9a042b64a36854f86b2a861a9211dd5178799a0911384853d37912b096506f0c694cc0abec56adcfd00c19b986 (by decide)) (wordsOK_packed 7 0x44ecd03a39196a861810b3ac180086e92cc914df6acb5bff120c563c (by decide))))))
theorem wFrame_len_22 : (wFrame_22).length = 547 := by
  unfold wFrame_22 wBody_22
  simp [le32, D1Inst.T.Sized.size]
theorem wFrame_sig_22 :
    (wFrame_22)[0]?.getD 0 = 0 ∧ (wFrame_22)[1]?.getD 0 = 182 ∧
    (wFrame_22)[2]?.getD 0 = 2 ∧ (wFrame_22)[3]?.getD 0 = 28 ∧
    (wFrame_22)[56]?.getD 0 = 123 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_22 wBody_22
  have hpre : ([0, 182] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0xf2f7d0e261214c261f4cc4d16f7fd0f669cb5562dd51dbf2df5641b6636f6963a858e3e56c231796f505a6f45d9008e053413ea64a01d5471c399cf05a9cb502364b8ab49887ada4f33b59263667b1a03c6508c3fbd63f80e9bc0c7424931a526da4a8549048a7e673e27a17eaa54067a2e09ac20d763c5348bb8ba7b4bd8ea 49]; decide

def wBody_23 : Bytes := ((D1Inst.T.packed 128 0x3cc5d3c369a9c5c8206a18557572bc6a468cbd24054e26495b9e706e73cd1fc20ee22899548402a505aaac912d50ffb1614ffe80502be17a6f5bfa0a36bd74415a032c6d1814463c5f2f1e9136eae75416716b3d6a66f40423e68b8643551014539616b65f6a3c4d299400c7362e04871b5fe3f42a2981ba5ff2c1c34870bbaa).data ++ ((D1Inst.T.packed 128 0x6fb928903fd3e40d5901f4e11ba8c34d0e7019e24e75fcee40a1878416e98099494082d53b8de37169238e991f9b4e306ada1bbe1b18e3e42ed1a53a241e252e572fb1151c3c9ee66479e6303ad583ea72168dab7a2db27e2eaa22b2168a6bae1a88e5ae5475160c1b7d717127f37f5f069db11e347c81e51367651054e72482).data ++ ((D1Inst.T.packed 128 0x645589b96b0c5b0f0dc6f3de706acf2638521a271898b57140a2a8c80765bb012a30cd2136c21c32353d1bc35370264e221f7b92310162756d4756b821b744101e704b0b7a83e7bb513296d95789e0ac7f5518d573d6f94007d95ae83f96ea003e6bd9495d65196a2852376703ca36ab012d375b213e59e554302bc139f8238e).data ++ ((D1Inst.T.packed 128 0x5922f1266d70645b5e598efc5ea5a4d46ee16ae76a2b66ad61b1f9ed1cc3fdd54577abad0220e110656d73e42cb8ed54136af76c6f94d002332533221f047732207a087e04bb5a4f5e5cb486487aa99a7d1f4eb101fb6b726eee20b22bd2e68a55b705d14d432e465b1b814612d4d8157336fff8440a2b51219d8d814d8cc6f6).data ++ (D1Inst.T.packed 28 0x449228f12b13feb54999d4d069fd1ea113a456181ff66b97013190f0).data))))
def wFrame_23 : Bytes := [0, 183] ++ ([2] ++ le32 540) ++ wBody_23
theorem wPieces_23 : Sequential.pieces wProof withdrawalClaims 23 540 = wBody_23 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 23 540 = slice x 3460 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_23
  refine (((slice_cat_left _ _ 3460 540 (by decide)).trans ((slice_cat_left _ _ 3460 540 (by decide)).trans ((slice_cat_left _ _ 3460 540 (by decide)).trans ((slice_cat_split_eq _ _ 3460 540 508 32 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 3460 508 1540 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 1540 508 516 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 516 508 4 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 4 508 252 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 4 252 124 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x69a9c5c8206a18557572bc6a468cbd24054e26495b9e706e73cd1fc20ee22899548402a505aaac912d50ffb1614ffe80502be17a6f5bfa0a36bd74415a032c6d1814463c5f2f1e9136eae75416716b3d6a66f40423e68b8643551014539616b65f6a3c4d299400c7362e04871b5fe3f42a2981ba5ff2c1c34870bbaa0000021c 4 124 0x69a9c5c8206a18557572bc6a468cbd24054e26495b9e706e73cd1fc20ee22899548402a505aaac912d50ffb1614ffe80502be17a6f5bfa0a36bd74415a032c6d1814463c5f2f1e9136eae75416716b3d6a66f40423e68b8643551014539616b65f6a3c4d299400c7362e04871b5fe3f42a2981ba5ff2c1c34870bbaa (by decide) rfl) (slice_packed 128 0x3fd3e40d5901f4e11ba8c34d0e7019e24e75fcee40a1878416e98099494082d53b8de37169238e991f9b4e306ada1bbe1b18e3e42ed1a53a241e252e572fb1151c3c9ee66479e6303ad583ea72168dab7a2db27e2eaa22b2168a6bae1a88e5ae5475160c1b7d717127f37f5f069db11e347c81e51367651054e724823cc5d3c3 0 128 0x3fd3e40d5901f4e11ba8c34d0e7019e24e75fcee40a1878416e98099494082d53b8de37169238e991f9b4e306ada1bbe1b18e3e42ed1a53a241e252e572fb1151c3c9ee66479e6303ad583ea72168dab7a2db27e2eaa22b2168a6bae1a88e5ae5475160c1b7d717127f37f5f069db11e347c81e51367651054e724823cc5d3c3 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x6b0c5b0f0dc6f3de706acf2638521a271898b57140a2a8c80765bb012a30cd2136c21c32353d1bc35370264e221f7b92310162756d4756b821b744101e704b0b7a83e7bb513296d95789e0ac7f5518d573d6f94007d95ae83f96ea003e6bd9495d65196a2852376703ca36ab012d375b213e59e554302bc139f8238e6fb92890 0 128 0x6b0c5b0f0dc6f3de706acf2638521a271898b57140a2a8c80765bb012a30cd2136c21c32353d1bc35370264e221f7b92310162756d4756b821b744101e704b0b7a83e7bb513296d95789e0ac7f5518d573d6f94007d95ae83f96ea003e6bd9495d65196a2852376703ca36ab012d375b213e59e554302bc139f8238e6fb92890 (by decide) rfl) (slice_packed 128 0x6d70645b5e598efc5ea5a4d46ee16ae76a2b66ad61b1f9ed1cc3fdd54577abad0220e110656d73e42cb8ed54136af76c6f94d002332533221f047732207a087e04bb5a4f5e5cb486487aa99a7d1f4eb101fb6b726eee20b22bd2e68a55b705d14d432e465b1b814612d4d8157336fff8440a2b51219d8d814d8cc6f6645589b9 0 128 0x6d70645b5e598efc5ea5a4d46ee16ae76a2b66ad61b1f9ed1cc3fdd54577abad0220e110656d73e42cb8ed54136af76c6f94d002332533221f047732207a087e04bb5a4f5e5cb486487aa99a7d1f4eb101fb6b726eee20b22bd2e68a55b705d14d432e465b1b814612d4d8157336fff8440a2b51219d8d814d8cc6f6645589b9 (by decide) rfl)))))))) ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans (slice_packed 128 0x6151d26663458e20a2c2b66acc8467115073d37a0611797aaab63a695270923f3b81195dd5a89a0c59e842016749f77a75f3cb4d496df26fa43fd2583c7c3b0dc6313a1f59685d716ee00d1426bf3b01aea5c71b353c0e367b27030000021c02449228f12b13feb54999d4d069fd1ea113a456181ff66b97013190f05922f126 0 32 0x449228f12b13feb54999d4d069fd1ea113a456181ff66b97013190f05922f126 (by decide) rfl)))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 4) (n := 124) (k := 128) (x := 0x3fd3e40d5901f4e11ba8c34d0e7019e24e75fcee40a1878416e98099494082d53b8de37169238e991f9b4e306ada1bbe1b18e3e42ed1a53a241e252e572fb1151c3c9ee66479e6303ad583ea72168dab7a2db27e2eaa22b2168a6bae1a88e5ae5475160c1b7d717127f37f5f069db11e347c81e51367651054e724823cc5d3c3) (lo := 0x3cc5d3c3) (hi := 0x3fd3e40d5901f4e11ba8c34d0e7019e24e75fcee40a1878416e98099494082d53b8de37169238e991f9b4e306ada1bbe1b18e3e42ed1a53a241e252e572fb1151c3c9ee66479e6303ad583ea72168dab7a2db27e2eaa22b2168a6bae1a88e5ae5475160c1b7d717127f37f5f069db11e347c81e51367651054e72482) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x69a9c5c8206a18557572bc6a468cbd24054e26495b9e706e73cd1fc20ee22899548402a505aaac912d50ffb1614ffe80502be17a6f5bfa0a36bd74415a032c6d1814463c5f2f1e9136eae75416716b3d6a66f40423e68b8643551014539616b65f6a3c4d299400c7362e04871b5fe3f42a2981ba5ff2c1c34870bbaa) (y := 0x3cc5d3c3) (z := 0x3cc5d3c369a9c5c8206a18557572bc6a468cbd24054e26495b9e706e73cd1fc20ee22899548402a505aaac912d50ffb1614ffe80502be17a6f5bfa0a36bd74415a032c6d1814463c5f2f1e9136eae75416716b3d6a66f40423e68b8643551014539616b65f6a3c4d299400c7362e04871b5fe3f42a2981ba5ff2c1c34870bbaa) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 4) (n := 124) (k := 128) (x := 0x6b0c5b0f0dc6f3de706acf2638521a271898b57140a2a8c80765bb012a30cd2136c21c32353d1bc35370264e221f7b92310162756d4756b821b744101e704b0b7a83e7bb513296d95789e0ac7f5518d573d6f94007d95ae83f96ea003e6bd9495d65196a2852376703ca36ab012d375b213e59e554302bc139f8238e6fb92890) (lo := 0x6fb92890) (hi := 0x6b0c5b0f0dc6f3de706acf2638521a271898b57140a2a8c80765bb012a30cd2136c21c32353d1bc35370264e221f7b92310162756d4756b821b744101e704b0b7a83e7bb513296d95789e0ac7f5518d573d6f94007d95ae83f96ea003e6bd9495d65196a2852376703ca36ab012d375b213e59e554302bc139f8238e) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x3fd3e40d5901f4e11ba8c34d0e7019e24e75fcee40a1878416e98099494082d53b8de37169238e991f9b4e306ada1bbe1b18e3e42ed1a53a241e252e572fb1151c3c9ee66479e6303ad583ea72168dab7a2db27e2eaa22b2168a6bae1a88e5ae5475160c1b7d717127f37f5f069db11e347c81e51367651054e72482) (y := 0x6fb92890) (z := 0x6fb928903fd3e40d5901f4e11ba8c34d0e7019e24e75fcee40a1878416e98099494082d53b8de37169238e991f9b4e306ada1bbe1b18e3e42ed1a53a241e252e572fb1151c3c9ee66479e6303ad583ea72168dab7a2db27e2eaa22b2168a6bae1a88e5ae5475160c1b7d717127f37f5f069db11e347c81e51367651054e72482) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 4) (n := 124) (k := 128) (x := 0x6d70645b5e598efc5ea5a4d46ee16ae76a2b66ad61b1f9ed1cc3fdd54577abad0220e110656d73e42cb8ed54136af76c6f94d002332533221f047732207a087e04bb5a4f5e5cb486487aa99a7d1f4eb101fb6b726eee20b22bd2e68a55b705d14d432e465b1b814612d4d8157336fff8440a2b51219d8d814d8cc6f6645589b9) (lo := 0x645589b9) (hi := 0x6d70645b5e598efc5ea5a4d46ee16ae76a2b66ad61b1f9ed1cc3fdd54577abad0220e110656d73e42cb8ed54136af76c6f94d002332533221f047732207a087e04bb5a4f5e5cb486487aa99a7d1f4eb101fb6b726eee20b22bd2e68a55b705d14d432e465b1b814612d4d8157336fff8440a2b51219d8d814d8cc6f6) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x6b0c5b0f0dc6f3de706acf2638521a271898b57140a2a8c80765bb012a30cd2136c21c32353d1bc35370264e221f7b92310162756d4756b821b744101e704b0b7a83e7bb513296d95789e0ac7f5518d573d6f94007d95ae83f96ea003e6bd9495d65196a2852376703ca36ab012d375b213e59e554302bc139f8238e) (y := 0x645589b9) (z := 0x645589b96b0c5b0f0dc6f3de706acf2638521a271898b57140a2a8c80765bb012a30cd2136c21c32353d1bc35370264e221f7b92310162756d4756b821b744101e704b0b7a83e7bb513296d95789e0ac7f5518d573d6f94007d95ae83f96ea003e6bd9495d65196a2852376703ca36ab012d375b213e59e554302bc139f8238e) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 4) (n := 28) (k := 32) (x := 0x449228f12b13feb54999d4d069fd1ea113a456181ff66b97013190f05922f126) (lo := 0x5922f126) (hi := 0x449228f12b13feb54999d4d069fd1ea113a456181ff66b97013190f0) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x6d70645b5e598efc5ea5a4d46ee16ae76a2b66ad61b1f9ed1cc3fdd54577abad0220e110656d73e42cb8ed54136af76c6f94d002332533221f047732207a087e04bb5a4f5e5cb486487aa99a7d1f4eb101fb6b726eee20b22bd2e68a55b705d14d432e465b1b814612d4d8157336fff8440a2b51219d8d814d8cc6f6) (y := 0x5922f126) (z := 0x5922f1266d70645b5e598efc5ea5a4d46ee16ae76a2b66ad61b1f9ed1cc3fdd54577abad0220e110656d73e42cb8ed54136af76c6f94d002332533221f047732207a087e04bb5a4f5e5cb486487aa99a7d1f4eb101fb6b726eee20b22bd2e68a55b705d14d432e465b1b814612d4d8157336fff8440a2b51219d8d814d8cc6f6) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_23 : frameBytes wProof withdrawalClaims 23 = some wFrame_23 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_23 23 540 [2] (by decide) wPieces_23 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 23 = 3455 by decide]
    have h1 : slice wProof 3455 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_right_eq _ _ 3455 5 1535 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 1535 5 511 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 511 5 1 4 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 511 1 255 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 255 1 127 (by decide) (by decide)).trans (slice_packed 128 0x244ecd03a39196a861810b3ac180086e92cc914df6acb5bff120c563c50c9e13249d4c07e0b48dce76aa1897a5014395a77930c5d6f3838485188d2e47196a33439e4303c502b433c0373d0884d5c073d60d93d96601c291908ee2cfc63b5c6fe3bc425d21e4629f342f665cb14e10a9a042b64a36854f86b2a861a9211dd51 127 1 0x2 (by decide) rfl))) ((slice_cat_left _ _ 0 4 (by decide)).trans ((slice_cat_left _ _ 0 4 (by decide)).trans (slice_packed 128 0x69a9c5c8206a18557572bc6a468cbd24054e26495b9e706e73cd1fc20ee22899548402a505aaac912d50ffb1614ffe80502be17a6f5bfa0a36bd74415a032c6d1814463c5f2f1e9136eae75416716b3d6a66f40423e68b8643551014539616b65f6a3c4d299400c7362e04871b5fe3f42a2981ba5ff2c1c34870bbaa0000021c 0 4 0x21c (by decide) rfl)))))))))))).trans ?_
      refine (packed_append_k (m := 1) (n := 4) (k := 5) (x := 0x2) (y := 0x21c) (z := 0x21c02) rfl rfl).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_23; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_23; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x3cc5d3c369a9c5c8206a18557572bc6a468cbd24054e26495b9e706e73cd1fc20ee22899548402a505aaac912d50ffb1614ffe80502be17a6f5bfa0a36bd74415a032c6d1814463c5f2f1e9136eae75416716b3d6a66f40423e68b8643551014539616b65f6a3c4d299400c7362e04871b5fe3f42a2981ba5ff2c1c34870bbaa (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x6fb928903fd3e40d5901f4e11ba8c34d0e7019e24e75fcee40a1878416e98099494082d53b8de37169238e991f9b4e306ada1bbe1b18e3e42ed1a53a241e252e572fb1151c3c9ee66479e6303ad583ea72168dab7a2db27e2eaa22b2168a6bae1a88e5ae5475160c1b7d717127f37f5f069db11e347c81e51367651054e72482 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x645589b96b0c5b0f0dc6f3de706acf2638521a271898b57140a2a8c80765bb012a30cd2136c21c32353d1bc35370264e221f7b92310162756d4756b821b744101e704b0b7a83e7bb513296d95789e0ac7f5518d573d6f94007d95ae83f96ea003e6bd9495d65196a2852376703ca36ab012d375b213e59e554302bc139f8238e (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x5922f1266d70645b5e598efc5ea5a4d46ee16ae76a2b66ad61b1f9ed1cc3fdd54577abad0220e110656d73e42cb8ed54136af76c6f94d002332533221f047732207a087e04bb5a4f5e5cb486487aa99a7d1f4eb101fb6b726eee20b22bd2e68a55b705d14d432e465b1b814612d4d8157336fff8440a2b51219d8d814d8cc6f6 (by decide)) (wordsOK_packed 7 0x449228f12b13feb54999d4d069fd1ea113a456181ff66b97013190f0 (by decide))))))
theorem wFrame_len_23 : (wFrame_23).length = 547 := by
  unfold wFrame_23 wBody_23
  simp [le32, D1Inst.T.Sized.size]
theorem wFrame_sig_23 :
    (wFrame_23)[0]?.getD 0 = 0 ∧ (wFrame_23)[1]?.getD 0 = 183 ∧
    (wFrame_23)[2]?.getD 0 = 2 ∧ (wFrame_23)[3]?.getD 0 = 28 ∧
    (wFrame_23)[56]?.getD 0 = 231 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_23 wBody_23
  have hpre : ([0, 183] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x3cc5d3c369a9c5c8206a18557572bc6a468cbd24054e26495b9e706e73cd1fc20ee22899548402a505aaac912d50ffb1614ffe80502be17a6f5bfa0a36bd74415a032c6d1814463c5f2f1e9136eae75416716b3d6a66f40423e68b8643551014539616b65f6a3c4d299400c7362e04871b5fe3f42a2981ba5ff2c1c34870bbaa 49]; decide

def wBody_24 : Bytes := ((D1Inst.T.packed 128 0x4761b09077fcc8c533840e995d6adb1b37b3ee06365f5c7a1ce51411088638a914a234133a6151d26663458e20a2c2b66acc8467115073d37a0611797aaab63a695270923f3b81195dd5a89a0c59e842016749f77a75f3cb4d496df26fa43fd2583c7c3b0dc6313a1f59685d716ee00d1426bf3b01aea5c71b353c0e367b2703).data ++ ((D1Inst.T.packed 128 0x52b75f6a43bda0510aa51d783683ad8847418d09621f4a02402a6b781c0aab390f9a942f6bc9085575b896ed570e32296cdf20ae1245eaca55acc66d341345a83c7b72250035b51561fd49d529014e9b2d94a8336794402f3f2ff5ec4b411d904b973f4c13709e0d33a6433d00268e110a190fb826b807d9519c5204026ac319).data ++ ((D1Inst.T.packed 128 0x5a4cd43e382eed9a049f75c407b0e8c3623b36a548351aeb232a19d62a2133283fa4b7dc65406a094129214226de317e6fb997ba29409c72227aa59e6bedfa972d5f1cba2e348cc717804ad0763ca49565071ce4163dafab170d55d50f632b6c52dc56334c08df2079fb815143327e6f2bd18aeb1a88ea1b5395842252c3d4a7).data ++ ((D1Inst.T.packed 128 0x4e7a25a807076db87e46ed472daac2f129540bd945140a05122b679c1275692f497c696f14c93e403ed4aeca58d9f6d520780b2e33323afd0ba32a0a0df47562165e4ee24a6b8f2035a295806fae343910eade270e35cfd347ac6f4307c6c72d56c4c6416bead7c5344ef48e195999bb25d92dab4aaf877b1867c8b30652e18a).data ++ (D1Inst.T.packed 28 0x7c179bc34615aa043f859c2c007b78512373171d4abe81cc7ad111ea).data))))
def wFrame_24 : Bytes := [0, 184] ++ ([2] ++ le32 540) ++ wBody_24
theorem wPieces_24 : Sequential.pieces wProof withdrawalClaims 24 540 = wBody_24 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 24 540 = slice x 4005 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_24
  refine (((slice_cat_left _ _ 4005 540 (by decide)).trans ((slice_cat_left _ _ 4005 540 (by decide)).trans ((slice_cat_left _ _ 4005 540 (by decide)).trans ((slice_cat_right_eq _ _ 4005 540 37 (by decide) (by decide)).trans ((slice_cat_left _ _ 37 540 (by decide)).trans ((slice_cat_left _ _ 37 540 (by decide)).trans ((slice_cat_split_eq _ _ 37 540 475 65 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 37 475 219 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 37 219 91 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x6151d26663458e20a2c2b66acc8467115073d37a0611797aaab63a695270923f3b81195dd5a89a0c59e842016749f77a75f3cb4d496df26fa43fd2583c7c3b0dc6313a1f59685d716ee00d1426bf3b01aea5c71b353c0e367b27030000021c02449228f12b13feb54999d4d069fd1ea113a456181ff66b97013190f05922f126 37 91 0x6151d26663458e20a2c2b66acc8467115073d37a0611797aaab63a695270923f3b81195dd5a89a0c59e842016749f77a75f3cb4d496df26fa43fd2583c7c3b0dc6313a1f59685d716ee00d1426bf3b01aea5c71b353c0e367b2703 (by decide) rfl) (slice_packed 128 0xc9085575b896ed570e32296cdf20ae1245eaca55acc66d341345a83c7b72250035b51561fd49d529014e9b2d94a8336794402f3f2ff5ec4b411d904b973f4c13709e0d33a6433d00268e110a190fb826b807d9519c5204026ac3194761b09077fcc8c533840e995d6adb1b37b3ee06365f5c7a1ce51411088638a914a234133a 0 128 0xc9085575b896ed570e32296cdf20ae1245eaca55acc66d341345a83c7b72250035b51561fd49d529014e9b2d94a8336794402f3f2ff5ec4b411d904b973f4c13709e0d33a6433d00268e110a190fb826b807d9519c5204026ac3194761b09077fcc8c533840e995d6adb1b37b3ee06365f5c7a1ce51411088638a914a234133a (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x406a094129214226de317e6fb997ba29409c72227aa59e6bedfa972d5f1cba2e348cc717804ad0763ca49565071ce4163dafab170d55d50f632b6c52dc56334c08df2079fb815143327e6f2bd18aeb1a88ea1b5395842252c3d4a752b75f6a43bda0510aa51d783683ad8847418d09621f4a02402a6b781c0aab390f9a942f6b 0 128 0x406a094129214226de317e6fb997ba29409c72227aa59e6bedfa972d5f1cba2e348cc717804ad0763ca49565071ce4163dafab170d55d50f632b6c52dc56334c08df2079fb815143327e6f2bd18aeb1a88ea1b5395842252c3d4a752b75f6a43bda0510aa51d783683ad8847418d09621f4a02402a6b781c0aab390f9a942f6b (by decide) rfl) (slice_packed 128 0xc93e403ed4aeca58d9f6d520780b2e33323afd0ba32a0a0df47562165e4ee24a6b8f2035a295806fae343910eade270e35cfd347ac6f4307c6c72d56c4c6416bead7c5344ef48e195999bb25d92dab4aaf877b1867c8b30652e18a5a4cd43e382eed9a049f75c407b0e8c3623b36a548351aeb232a19d62a2133283fa4b7dc65 0 128 0xc93e403ed4aeca58d9f6d520780b2e33323afd0ba32a0a0df47562165e4ee24a6b8f2035a295806fae343910eade270e35cfd347ac6f4307c6c72d56c4c6416bead7c5344ef48e195999bb25d92dab4aaf877b1867c8b30652e18a5a4cd43e382eed9a049f75c407b0e8c3623b36a548351aeb232a19d62a2133283fa4b7dc65 (by decide) rfl))))) ((slice_cat_left _ _ 0 65 (by decide)).trans ((slice_cat_left _ _ 0 65 (by decide)).trans (slice_packed 128 0xe5087b2b39f5439426be49fe0a5e6b323e0176f7af3e6b7f17df23168c2d4a73cff36e32a71c4a73561353e7cbc01efeef680b415f376de2ad810000021c027c179bc34615aa043f859c2c007b78512373171d4abe81cc7ad111ea4e7a25a807076db87e46ed472daac2f129540bd945140a05122b679c1275692f497c696f14 0 65 0x7c179bc34615aa043f859c2c007b78512373171d4abe81cc7ad111ea4e7a25a807076db87e46ed472daac2f129540bd945140a05122b679c1275692f497c696f14 (by decide) rfl)))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 37) (n := 91) (k := 128) (x := 0xc9085575b896ed570e32296cdf20ae1245eaca55acc66d341345a83c7b72250035b51561fd49d529014e9b2d94a8336794402f3f2ff5ec4b411d904b973f4c13709e0d33a6433d00268e110a190fb826b807d9519c5204026ac3194761b09077fcc8c533840e995d6adb1b37b3ee06365f5c7a1ce51411088638a914a234133a) (lo := 0x4761b09077fcc8c533840e995d6adb1b37b3ee06365f5c7a1ce51411088638a914a234133a) (hi := 0xc9085575b896ed570e32296cdf20ae1245eaca55acc66d341345a83c7b72250035b51561fd49d529014e9b2d94a8336794402f3f2ff5ec4b411d904b973f4c13709e0d33a6433d00268e110a190fb826b807d9519c5204026ac319) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0x6151d26663458e20a2c2b66acc8467115073d37a0611797aaab63a695270923f3b81195dd5a89a0c59e842016749f77a75f3cb4d496df26fa43fd2583c7c3b0dc6313a1f59685d716ee00d1426bf3b01aea5c71b353c0e367b2703) (y := 0x4761b09077fcc8c533840e995d6adb1b37b3ee06365f5c7a1ce51411088638a914a234133a) (z := 0x4761b09077fcc8c533840e995d6adb1b37b3ee06365f5c7a1ce51411088638a914a234133a6151d26663458e20a2c2b66acc8467115073d37a0611797aaab63a695270923f3b81195dd5a89a0c59e842016749f77a75f3cb4d496df26fa43fd2583c7c3b0dc6313a1f59685d716ee00d1426bf3b01aea5c71b353c0e367b2703) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 37) (n := 91) (k := 128) (x := 0x406a094129214226de317e6fb997ba29409c72227aa59e6bedfa972d5f1cba2e348cc717804ad0763ca49565071ce4163dafab170d55d50f632b6c52dc56334c08df2079fb815143327e6f2bd18aeb1a88ea1b5395842252c3d4a752b75f6a43bda0510aa51d783683ad8847418d09621f4a02402a6b781c0aab390f9a942f6b) (lo := 0x52b75f6a43bda0510aa51d783683ad8847418d09621f4a02402a6b781c0aab390f9a942f6b) (hi := 0x406a094129214226de317e6fb997ba29409c72227aa59e6bedfa972d5f1cba2e348cc717804ad0763ca49565071ce4163dafab170d55d50f632b6c52dc56334c08df2079fb815143327e6f2bd18aeb1a88ea1b5395842252c3d4a7) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0xc9085575b896ed570e32296cdf20ae1245eaca55acc66d341345a83c7b72250035b51561fd49d529014e9b2d94a8336794402f3f2ff5ec4b411d904b973f4c13709e0d33a6433d00268e110a190fb826b807d9519c5204026ac319) (y := 0x52b75f6a43bda0510aa51d783683ad8847418d09621f4a02402a6b781c0aab390f9a942f6b) (z := 0x52b75f6a43bda0510aa51d783683ad8847418d09621f4a02402a6b781c0aab390f9a942f6bc9085575b896ed570e32296cdf20ae1245eaca55acc66d341345a83c7b72250035b51561fd49d529014e9b2d94a8336794402f3f2ff5ec4b411d904b973f4c13709e0d33a6433d00268e110a190fb826b807d9519c5204026ac319) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 37) (n := 91) (k := 128) (x := 0xc93e403ed4aeca58d9f6d520780b2e33323afd0ba32a0a0df47562165e4ee24a6b8f2035a295806fae343910eade270e35cfd347ac6f4307c6c72d56c4c6416bead7c5344ef48e195999bb25d92dab4aaf877b1867c8b30652e18a5a4cd43e382eed9a049f75c407b0e8c3623b36a548351aeb232a19d62a2133283fa4b7dc65) (lo := 0x5a4cd43e382eed9a049f75c407b0e8c3623b36a548351aeb232a19d62a2133283fa4b7dc65) (hi := 0xc93e403ed4aeca58d9f6d520780b2e33323afd0ba32a0a0df47562165e4ee24a6b8f2035a295806fae343910eade270e35cfd347ac6f4307c6c72d56c4c6416bead7c5344ef48e195999bb25d92dab4aaf877b1867c8b30652e18a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0x406a094129214226de317e6fb997ba29409c72227aa59e6bedfa972d5f1cba2e348cc717804ad0763ca49565071ce4163dafab170d55d50f632b6c52dc56334c08df2079fb815143327e6f2bd18aeb1a88ea1b5395842252c3d4a7) (y := 0x5a4cd43e382eed9a049f75c407b0e8c3623b36a548351aeb232a19d62a2133283fa4b7dc65) (z := 0x5a4cd43e382eed9a049f75c407b0e8c3623b36a548351aeb232a19d62a2133283fa4b7dc65406a094129214226de317e6fb997ba29409c72227aa59e6bedfa972d5f1cba2e348cc717804ad0763ca49565071ce4163dafab170d55d50f632b6c52dc56334c08df2079fb815143327e6f2bd18aeb1a88ea1b5395842252c3d4a7) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 37) (n := 28) (k := 65) (x := 0x7c179bc34615aa043f859c2c007b78512373171d4abe81cc7ad111ea4e7a25a807076db87e46ed472daac2f129540bd945140a05122b679c1275692f497c696f14) (lo := 0x4e7a25a807076db87e46ed472daac2f129540bd945140a05122b679c1275692f497c696f14) (hi := 0x7c179bc34615aa043f859c2c007b78512373171d4abe81cc7ad111ea) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0xc93e403ed4aeca58d9f6d520780b2e33323afd0ba32a0a0df47562165e4ee24a6b8f2035a295806fae343910eade270e35cfd347ac6f4307c6c72d56c4c6416bead7c5344ef48e195999bb25d92dab4aaf877b1867c8b30652e18a) (y := 0x4e7a25a807076db87e46ed472daac2f129540bd945140a05122b679c1275692f497c696f14) (z := 0x4e7a25a807076db87e46ed472daac2f129540bd945140a05122b679c1275692f497c696f14c93e403ed4aeca58d9f6d520780b2e33323afd0ba32a0a0df47562165e4ee24a6b8f2035a295806fae343910eade270e35cfd347ac6f4307c6c72d56c4c6416bead7c5344ef48e195999bb25d92dab4aaf877b1867c8b30652e18a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_24 : frameBytes wProof withdrawalClaims 24 = some wFrame_24 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_24 24 540 [2] (by decide) wPieces_24 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 24 = 4000 by decide]
    have h1 : slice wProof 4000 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 4000 5 (by decide)).trans ((slice_cat_left _ _ 4000 5 (by decide)).trans ((slice_cat_left _ _ 4000 5 (by decide)).trans ((slice_cat_right_eq _ _ 4000 5 32 (by decide) (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans (slice_packed 128 0x6151d26663458e20a2c2b66acc8467115073d37a0611797aaab63a695270923f3b81195dd5a89a0c59e842016749f77a75f3cb4d496df26fa43fd2583c7c3b0dc6313a1f59685d716ee00d1426bf3b01aea5c71b353c0e367b27030000021c02449228f12b13feb54999d4d069fd1ea113a456181ff66b97013190f05922f126 32 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_24; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_24; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x4761b09077fcc8c533840e995d6adb1b37b3ee06365f5c7a1ce51411088638a914a234133a6151d26663458e20a2c2b66acc8467115073d37a0611797aaab63a695270923f3b81195dd5a89a0c59e842016749f77a75f3cb4d496df26fa43fd2583c7c3b0dc6313a1f59685d716ee00d1426bf3b01aea5c71b353c0e367b2703 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x52b75f6a43bda0510aa51d783683ad8847418d09621f4a02402a6b781c0aab390f9a942f6bc9085575b896ed570e32296cdf20ae1245eaca55acc66d341345a83c7b72250035b51561fd49d529014e9b2d94a8336794402f3f2ff5ec4b411d904b973f4c13709e0d33a6433d00268e110a190fb826b807d9519c5204026ac319 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x5a4cd43e382eed9a049f75c407b0e8c3623b36a548351aeb232a19d62a2133283fa4b7dc65406a094129214226de317e6fb997ba29409c72227aa59e6bedfa972d5f1cba2e348cc717804ad0763ca49565071ce4163dafab170d55d50f632b6c52dc56334c08df2079fb815143327e6f2bd18aeb1a88ea1b5395842252c3d4a7 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x4e7a25a807076db87e46ed472daac2f129540bd945140a05122b679c1275692f497c696f14c93e403ed4aeca58d9f6d520780b2e33323afd0ba32a0a0df47562165e4ee24a6b8f2035a295806fae343910eade270e35cfd347ac6f4307c6c72d56c4c6416bead7c5344ef48e195999bb25d92dab4aaf877b1867c8b30652e18a (by decide)) (wordsOK_packed 7 0x7c179bc34615aa043f859c2c007b78512373171d4abe81cc7ad111ea (by decide))))))
theorem wFrame_len_24 : (wFrame_24).length = 547 := by
  unfold wFrame_24 wBody_24
  simp [le32, D1Inst.T.Sized.size]
theorem wFrame_sig_24 :
    (wFrame_24)[0]?.getD 0 = 0 ∧ (wFrame_24)[1]?.getD 0 = 184 ∧
    (wFrame_24)[2]?.getD 0 = 2 ∧ (wFrame_24)[3]?.getD 0 = 28 ∧
    (wFrame_24)[56]?.getD 0 = 232 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_24 wBody_24
  have hpre : ([0, 184] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x4761b09077fcc8c533840e995d6adb1b37b3ee06365f5c7a1ce51411088638a914a234133a6151d26663458e20a2c2b66acc8467115073d37a0611797aaab63a695270923f3b81195dd5a89a0c59e842016749f77a75f3cb4d496df26fa43fd2583c7c3b0dc6313a1f59685d716ee00d1426bf3b01aea5c71b353c0e367b2703 49]; decide

def wBody_25 : Bytes := ((D1Inst.T.packed 128 0x27a5579028619545295f6c8740ad7fbe71a8293b412333ca01db3d96000767641520e18457698e9e2a702b0a630233f136ade49b094d6edb581e034e7f22fa245d521d5d2d80e5087b2b39f5439426be49fe0a5e6b323e0176f7af3e6b7f17df23168c2d4a73cff36e32a71c4a73561353e7cbc01efeef680b415f376de2ad81).data ++ ((D1Inst.T.packed 128 0x1833194a70dd05cf48c8c0061a1e79f26285fdce55dfdec94bdea6f2025905421c38ec565247d04153e9c36e31a04d935e69e287159b8b6e517a79aa7e6cdda238370f7c6de42ca36baf985a7734e0ff0c7ed48b49acae1468b7094c14b252b2529d3480350e86871f6f46583349590158c581440b6e78874635aaaf3594cbc6).data ++ ((D1Inst.T.packed 128 0x1f832d3408bdcb845d7be584143bf5c11c041c5549c486305659217c1e42971c1d5d214306e37369403ac7501b2d67027b851cbb62b8facd1d036d4c12ff90192e1638e966f666c64b821cc15d66a3e410909c793630a0623fad7921113190b461286d293ebc82696d71866b16099ccd7559308d3de104845a109b9f52778b57).data ++ ((D1Inst.T.packed 128 0x5097eb2a20d0439d3c21088c0416a124491bf9fd07b87b3e470108a50c9032857f055aa579a698dc0792dc36744326e75b3b4e475e631f620b8dbd9e5cbbf8364b4661661829ccf34e0ac7ef3daaae976a638b7059e5f1986a69eb11132f56aa5491a7817152ff011be09b1b17ca9b09354c707a22d6cc9d63d06d5932831d3a).data ++ (D1Inst.T.packed 28 0x251d94fe5b21084b595530576ab2f0144ff353b3177780f81a91b08d).data))))
def wFrame_25 : Bytes := [0, 185] ++ ([2] ++ le32 540) ++ wBody_25
theorem wPieces_25 : Sequential.pieces wProof withdrawalClaims 25 540 = wBody_25 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 25 540 = slice x 4550 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_25
  refine (((slice_cat_left _ _ 4550 540 (by decide)).trans ((slice_cat_left _ _ 4550 540 (by decide)).trans ((slice_cat_left _ _ 4550 540 (by decide)).trans ((slice_cat_right_eq _ _ 4550 540 582 (by decide) (by decide)).trans ((slice_cat_left _ _ 582 540 (by decide)).trans ((slice_cat_split_eq _ _ 582 540 442 98 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 582 442 70 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 70 442 186 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 70 186 58 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xe5087b2b39f5439426be49fe0a5e6b323e0176f7af3e6b7f17df23168c2d4a73cff36e32a71c4a73561353e7cbc01efeef680b415f376de2ad810000021c027c179bc34615aa043f859c2c007b78512373171d4abe81cc7ad111ea4e7a25a807076db87e46ed472daac2f129540bd945140a05122b679c1275692f497c696f14 70 58 0xe5087b2b39f5439426be49fe0a5e6b323e0176f7af3e6b7f17df23168c2d4a73cff36e32a71c4a73561353e7cbc01efeef680b415f376de2ad81 (by decide) rfl) (slice_packed 128 0x2ca36baf985a7734e0ff0c7ed48b49acae1468b7094c14b252b2529d3480350e86871f6f46583349590158c581440b6e78874635aaaf3594cbc627a5579028619545295f6c8740ad7fbe71a8293b412333ca01db3d96000767641520e18457698e9e2a702b0a630233f136ade49b094d6edb581e034e7f22fa245d521d5d2d80 0 128 0x2ca36baf985a7734e0ff0c7ed48b49acae1468b7094c14b252b2529d3480350e86871f6f46583349590158c581440b6e78874635aaaf3594cbc627a5579028619545295f6c8740ad7fbe71a8293b412333ca01db3d96000767641520e18457698e9e2a702b0a630233f136ade49b094d6edb581e034e7f22fa245d521d5d2d80 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x66c64b821cc15d66a3e410909c793630a0623fad7921113190b461286d293ebc82696d71866b16099ccd7559308d3de104845a109b9f52778b571833194a70dd05cf48c8c0061a1e79f26285fdce55dfdec94bdea6f2025905421c38ec565247d04153e9c36e31a04d935e69e287159b8b6e517a79aa7e6cdda238370f7c6de4 0 128 0x66c64b821cc15d66a3e410909c793630a0623fad7921113190b461286d293ebc82696d71866b16099ccd7559308d3de104845a109b9f52778b571833194a70dd05cf48c8c0061a1e79f26285fdce55dfdec94bdea6f2025905421c38ec565247d04153e9c36e31a04d935e69e287159b8b6e517a79aa7e6cdda238370f7c6de4 (by decide) rfl) (slice_packed 128 0xccf34e0ac7ef3daaae976a638b7059e5f1986a69eb11132f56aa5491a7817152ff011be09b1b17ca9b09354c707a22d6cc9d63d06d5932831d3a1f832d3408bdcb845d7be584143bf5c11c041c5549c486305659217c1e42971c1d5d214306e37369403ac7501b2d67027b851cbb62b8facd1d036d4c12ff90192e1638e966f6 0 128 0xccf34e0ac7ef3daaae976a638b7059e5f1986a69eb11132f56aa5491a7817152ff011be09b1b17ca9b09354c707a22d6cc9d63d06d5932831d3a1f832d3408bdcb845d7be584143bf5c11c041c5549c486305659217c1e42971c1d5d214306e37369403ac7501b2d67027b851cbb62b8facd1d036d4c12ff90192e1638e966f6 (by decide) rfl)))))) ((slice_cat_left _ _ 0 98 (by decide)).trans ((slice_cat_left _ _ 0 98 (by decide)).trans ((slice_cat_left _ _ 0 98 (by decide)).trans (slice_packed 128 0x54115950b7424701f87b0c90352b760f3665b090655817b02e0000021c02251d94fe5b21084b595530576ab2f0144ff353b3177780f81a91b08d5097eb2a20d0439d3c21088c0416a124491bf9fd07b87b3e470108a50c9032857f055aa579a698dc0792dc36744326e75b3b4e475e631f620b8dbd9e5cbbf8364b4661661829 0 98 0x251d94fe5b21084b595530576ab2f0144ff353b3177780f81a91b08d5097eb2a20d0439d3c21088c0416a124491bf9fd07b87b3e470108a50c9032857f055aa579a698dc0792dc36744326e75b3b4e475e631f620b8dbd9e5cbbf8364b4661661829 (by decide) rfl)))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 70) (n := 58) (k := 128) (x := 0x2ca36baf985a7734e0ff0c7ed48b49acae1468b7094c14b252b2529d3480350e86871f6f46583349590158c581440b6e78874635aaaf3594cbc627a5579028619545295f6c8740ad7fbe71a8293b412333ca01db3d96000767641520e18457698e9e2a702b0a630233f136ade49b094d6edb581e034e7f22fa245d521d5d2d80) (lo := 0x27a5579028619545295f6c8740ad7fbe71a8293b412333ca01db3d96000767641520e18457698e9e2a702b0a630233f136ade49b094d6edb581e034e7f22fa245d521d5d2d80) (hi := 0x2ca36baf985a7734e0ff0c7ed48b49acae1468b7094c14b252b2529d3480350e86871f6f46583349590158c581440b6e78874635aaaf3594cbc6) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0xe5087b2b39f5439426be49fe0a5e6b323e0176f7af3e6b7f17df23168c2d4a73cff36e32a71c4a73561353e7cbc01efeef680b415f376de2ad81) (y := 0x27a5579028619545295f6c8740ad7fbe71a8293b412333ca01db3d96000767641520e18457698e9e2a702b0a630233f136ade49b094d6edb581e034e7f22fa245d521d5d2d80) (z := 0x27a5579028619545295f6c8740ad7fbe71a8293b412333ca01db3d96000767641520e18457698e9e2a702b0a630233f136ade49b094d6edb581e034e7f22fa245d521d5d2d80e5087b2b39f5439426be49fe0a5e6b323e0176f7af3e6b7f17df23168c2d4a73cff36e32a71c4a73561353e7cbc01efeef680b415f376de2ad81) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 70) (n := 58) (k := 128) (x := 0x66c64b821cc15d66a3e410909c793630a0623fad7921113190b461286d293ebc82696d71866b16099ccd7559308d3de104845a109b9f52778b571833194a70dd05cf48c8c0061a1e79f26285fdce55dfdec94bdea6f2025905421c38ec565247d04153e9c36e31a04d935e69e287159b8b6e517a79aa7e6cdda238370f7c6de4) (lo := 0x1833194a70dd05cf48c8c0061a1e79f26285fdce55dfdec94bdea6f2025905421c38ec565247d04153e9c36e31a04d935e69e287159b8b6e517a79aa7e6cdda238370f7c6de4) (hi := 0x66c64b821cc15d66a3e410909c793630a0623fad7921113190b461286d293ebc82696d71866b16099ccd7559308d3de104845a109b9f52778b57) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0x2ca36baf985a7734e0ff0c7ed48b49acae1468b7094c14b252b2529d3480350e86871f6f46583349590158c581440b6e78874635aaaf3594cbc6) (y := 0x1833194a70dd05cf48c8c0061a1e79f26285fdce55dfdec94bdea6f2025905421c38ec565247d04153e9c36e31a04d935e69e287159b8b6e517a79aa7e6cdda238370f7c6de4) (z := 0x1833194a70dd05cf48c8c0061a1e79f26285fdce55dfdec94bdea6f2025905421c38ec565247d04153e9c36e31a04d935e69e287159b8b6e517a79aa7e6cdda238370f7c6de42ca36baf985a7734e0ff0c7ed48b49acae1468b7094c14b252b2529d3480350e86871f6f46583349590158c581440b6e78874635aaaf3594cbc6) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 70) (n := 58) (k := 128) (x := 0xccf34e0ac7ef3daaae976a638b7059e5f1986a69eb11132f56aa5491a7817152ff011be09b1b17ca9b09354c707a22d6cc9d63d06d5932831d3a1f832d3408bdcb845d7be584143bf5c11c041c5549c486305659217c1e42971c1d5d214306e37369403ac7501b2d67027b851cbb62b8facd1d036d4c12ff90192e1638e966f6) (lo := 0x1f832d3408bdcb845d7be584143bf5c11c041c5549c486305659217c1e42971c1d5d214306e37369403ac7501b2d67027b851cbb62b8facd1d036d4c12ff90192e1638e966f6) (hi := 0xccf34e0ac7ef3daaae976a638b7059e5f1986a69eb11132f56aa5491a7817152ff011be09b1b17ca9b09354c707a22d6cc9d63d06d5932831d3a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0x66c64b821cc15d66a3e410909c793630a0623fad7921113190b461286d293ebc82696d71866b16099ccd7559308d3de104845a109b9f52778b57) (y := 0x1f832d3408bdcb845d7be584143bf5c11c041c5549c486305659217c1e42971c1d5d214306e37369403ac7501b2d67027b851cbb62b8facd1d036d4c12ff90192e1638e966f6) (z := 0x1f832d3408bdcb845d7be584143bf5c11c041c5549c486305659217c1e42971c1d5d214306e37369403ac7501b2d67027b851cbb62b8facd1d036d4c12ff90192e1638e966f666c64b821cc15d66a3e410909c793630a0623fad7921113190b461286d293ebc82696d71866b16099ccd7559308d3de104845a109b9f52778b57) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 70) (n := 28) (k := 98) (x := 0x251d94fe5b21084b595530576ab2f0144ff353b3177780f81a91b08d5097eb2a20d0439d3c21088c0416a124491bf9fd07b87b3e470108a50c9032857f055aa579a698dc0792dc36744326e75b3b4e475e631f620b8dbd9e5cbbf8364b4661661829) (lo := 0x5097eb2a20d0439d3c21088c0416a124491bf9fd07b87b3e470108a50c9032857f055aa579a698dc0792dc36744326e75b3b4e475e631f620b8dbd9e5cbbf8364b4661661829) (hi := 0x251d94fe5b21084b595530576ab2f0144ff353b3177780f81a91b08d) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0xccf34e0ac7ef3daaae976a638b7059e5f1986a69eb11132f56aa5491a7817152ff011be09b1b17ca9b09354c707a22d6cc9d63d06d5932831d3a) (y := 0x5097eb2a20d0439d3c21088c0416a124491bf9fd07b87b3e470108a50c9032857f055aa579a698dc0792dc36744326e75b3b4e475e631f620b8dbd9e5cbbf8364b4661661829) (z := 0x5097eb2a20d0439d3c21088c0416a124491bf9fd07b87b3e470108a50c9032857f055aa579a698dc0792dc36744326e75b3b4e475e631f620b8dbd9e5cbbf8364b4661661829ccf34e0ac7ef3daaae976a638b7059e5f1986a69eb11132f56aa5491a7817152ff011be09b1b17ca9b09354c707a22d6cc9d63d06d5932831d3a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem wFrameBytes_25 : frameBytes wProof withdrawalClaims 25 = some wFrame_25 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_25 25 540 [2] (by decide) wPieces_25 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 25 = 4545 by decide]
    have h1 : slice wProof 4545 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 4545 5 (by decide)).trans ((slice_cat_left _ _ 4545 5 (by decide)).trans ((slice_cat_left _ _ 4545 5 (by decide)).trans ((slice_cat_right_eq _ _ 4545 5 577 (by decide) (by decide)).trans ((slice_cat_left _ _ 577 5 (by decide)).trans ((slice_cat_left _ _ 577 5 (by decide)).trans ((slice_cat_right_eq _ _ 577 5 65 (by decide) (by decide)).trans ((slice_cat_left _ _ 65 5 (by decide)).trans ((slice_cat_left _ _ 65 5 (by decide)).trans (slice_packed 128 0xe5087b2b39f5439426be49fe0a5e6b323e0176f7af3e6b7f17df23168c2d4a73cff36e32a71c4a73561353e7cbc01efeef680b415f376de2ad810000021c027c179bc34615aa043f859c2c007b78512373171d4abe81cc7ad111ea4e7a25a807076db87e46ed472daac2f129540bd945140a05122b679c1275692f497c696f14 65 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_25; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_25; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x27a5579028619545295f6c8740ad7fbe71a8293b412333ca01db3d96000767641520e18457698e9e2a702b0a630233f136ade49b094d6edb581e034e7f22fa245d521d5d2d80e5087b2b39f5439426be49fe0a5e6b323e0176f7af3e6b7f17df23168c2d4a73cff36e32a71c4a73561353e7cbc01efeef680b415f376de2ad81 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x1833194a70dd05cf48c8c0061a1e79f26285fdce55dfdec94bdea6f2025905421c38ec565247d04153e9c36e31a04d935e69e287159b8b6e517a79aa7e6cdda238370f7c6de42ca36baf985a7734e0ff0c7ed48b49acae1468b7094c14b252b2529d3480350e86871f6f46583349590158c581440b6e78874635aaaf3594cbc6 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x1f832d3408bdcb845d7be584143bf5c11c041c5549c486305659217c1e42971c1d5d214306e37369403ac7501b2d67027b851cbb62b8facd1d036d4c12ff90192e1638e966f666c64b821cc15d66a3e410909c793630a0623fad7921113190b461286d293ebc82696d71866b16099ccd7559308d3de104845a109b9f52778b57 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x5097eb2a20d0439d3c21088c0416a124491bf9fd07b87b3e470108a50c9032857f055aa579a698dc0792dc36744326e75b3b4e475e631f620b8dbd9e5cbbf8364b4661661829ccf34e0ac7ef3daaae976a638b7059e5f1986a69eb11132f56aa5491a7817152ff011be09b1b17ca9b09354c707a22d6cc9d63d06d5932831d3a (by decide)) (wordsOK_packed 7 0x251d94fe5b21084b595530576ab2f0144ff353b3177780f81a91b08d (by decide))))))
theorem wFrame_len_25 : (wFrame_25).length = 547 := by
  unfold wFrame_25 wBody_25
  simp [le32, D1Inst.T.Sized.size]
theorem wFrame_sig_25 :
    (wFrame_25)[0]?.getD 0 = 0 ∧ (wFrame_25)[1]?.getD 0 = 185 ∧
    (wFrame_25)[2]?.getD 0 = 2 ∧ (wFrame_25)[3]?.getD 0 = 28 ∧
    (wFrame_25)[56]?.getD 0 = 38 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_25 wBody_25
  have hpre : ([0, 185] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x27a5579028619545295f6c8740ad7fbe71a8293b412333ca01db3d96000767641520e18457698e9e2a702b0a630233f136ade49b094d6edb581e034e7f22fa245d521d5d2d80e5087b2b39f5439426be49fe0a5e6b323e0176f7af3e6b7f17df23168c2d4a73cff36e32a71c4a73561353e7cbc01efeef680b415f376de2ad81 49]; decide

def wBody_26 : Bytes := ((D1Inst.T.packed 128 0x27b42e335d45ebc55fbf28c4562a356251db813e5eb0a376423382793e84ba2938213f66765941040023561a7eb6ee5b1d225f2758c92bbd7ecd523072bee1e3765eeecc56263f281cdb69ec7fdfb494683fa5857ce0881772ee6b376886abe5001bef8849a22754115950b7424701f87b0c90352b760f3665b090655817b02e).data ++ ((D1Inst.T.packed 128 0x6075372932c0cbe93ee7da387acc80430c89222c56046d8946af96a4590f4ba01445312018ef835c7e7c976a0ff399987f13cdb16d7de29d619c7c4e3b43a09f42fa0bb50a72f1ef374caacc010c55270ab1b1882824774c3fec92a84d9d50766d0025332dc603c2472ba2623bc15aac46954f1807dbb68324162a1776cc2179).data ++ ((D1Inst.T.packed 128 0x7c3207b058ea5b193fb624607825d84203181866378a60f1466a9fab13347b6f4e380ccd186c2cbf7df27b2d63cdc5df48552d8711c02836269844773de73bbc7fb8d7870dc150df0d4ef2912e234a97481f3dd97febc8eb2740471a40cc2d316355842c7ebb41e92e5d80a9428f41e370da34a53ab08a3b449fc41a55c57cfa).data ++ ((D1Inst.T.packed 128 0x604f92221ff43eed6a8e28c017b35e22418f4cee5f3bf45820ee7e28073e3583674df7f1332d044a178ca75a174d4f4d7501571464cce0970d2147071d3818d009c1938832c78fe40002e3696f23c1b729837905354e1a024de4391312c2911d7664f7a41a1680b60f6769fc3104a4b851e53f39671bd6307525fc7d2cf9e85e).data ++ (D1Inst.T.packed 28 0x781c9bd94ed6323b1ea2f0f96e2f81e21f18440f0a397e9a2c2edd11).data))))
def wFrame_26 : Bytes := [0, 186] ++ ([2] ++ le32 540) ++ wBody_26
theorem wPieces_26 : Sequential.pieces wProof withdrawalClaims 26 540 = wBody_26 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 26 540 = slice x 5095 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, wProof_eq]; unfold wBody_26
  refine (((slice_cat_left _ _ 5095 540 (by decide)).trans ((slice_cat_left _ _ 5095 540 (by decide)).trans ((slice_cat_left _ _ 5095 540 (by decide)).trans ((slice_cat_right_eq _ _ 5095 540 1127 (by decide) (by decide)).trans ((slice_cat_left _ _ 1127 540 (by decide)).trans ((slice_cat_right_eq _ _ 1127 540 103 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 103 540 409 131 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 103 409 153 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 103 153 25 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x54115950b7424701f87b0c90352b760f3665b090655817b02e0000021c02251d94fe5b21084b595530576ab2f0144ff353b3177780f81a91b08d5097eb2a20d0439d3c21088c0416a124491bf9fd07b87b3e470108a50c9032857f055aa579a698dc0792dc36744326e75b3b4e475e631f620b8dbd9e5cbbf8364b4661661829 103 25 0x54115950b7424701f87b0c90352b760f3665b090655817b02e (by decide) rfl) (slice_packed 128 0xc2472ba2623bc15aac46954f1807dbb68324162a1776cc217927b42e335d45ebc55fbf28c4562a356251db813e5eb0a376423382793e84ba2938213f66765941040023561a7eb6ee5b1d225f2758c92bbd7ecd523072bee1e3765eeecc56263f281cdb69ec7fdfb494683fa5857ce0881772ee6b376886abe5001bef8849a227 0 128 0xc2472ba2623bc15aac46954f1807dbb68324162a1776cc217927b42e335d45ebc55fbf28c4562a356251db813e5eb0a376423382793e84ba2938213f66765941040023561a7eb6ee5b1d225f2758c92bbd7ecd523072bee1e3765eeecc56263f281cdb69ec7fdfb494683fa5857ce0881772ee6b376886abe5001bef8849a227 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xe92e5d80a9428f41e370da34a53ab08a3b449fc41a55c57cfa6075372932c0cbe93ee7da387acc80430c89222c56046d8946af96a4590f4ba01445312018ef835c7e7c976a0ff399987f13cdb16d7de29d619c7c4e3b43a09f42fa0bb50a72f1ef374caacc010c55270ab1b1882824774c3fec92a84d9d50766d0025332dc603 0 128 0xe92e5d80a9428f41e370da34a53ab08a3b449fc41a55c57cfa6075372932c0cbe93ee7da387acc80430c89222c56046d8946af96a4590f4ba01445312018ef835c7e7c976a0ff399987f13cdb16d7de29d619c7c4e3b43a09f42fa0bb50a72f1ef374caacc010c55270ab1b1882824774c3fec92a84d9d50766d0025332dc603 (by decide) rfl) (slice_packed 128 0xb60f6769fc3104a4b851e53f39671bd6307525fc7d2cf9e85e7c3207b058ea5b193fb624607825d84203181866378a60f1466a9fab13347b6f4e380ccd186c2cbf7df27b2d63cdc5df48552d8711c02836269844773de73bbc7fb8d7870dc150df0d4ef2912e234a97481f3dd97febc8eb2740471a40cc2d316355842c7ebb41 0 128 0xb60f6769fc3104a4b851e53f39671bd6307525fc7d2cf9e85e7c3207b058ea5b193fb624607825d84203181866378a60f1466a9fab13347b6f4e380ccd186c2cbf7df27b2d63cdc5df48552d8711c02836269844773de73bbc7fb8d7870dc150df0d4ef2912e234a97481f3dd97febc8eb2740471a40cc2d316355842c7ebb41 (by decide) rfl))))) ((slice_cat_left _ _ 0 131 (by decide)).trans ((slice_cat_split_eq _ _ 0 131 128 3 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xd94ed6323b1ea2f0f96e2f81e21f18440f0a397e9a2c2edd11604f92221ff43eed6a8e28c017b35e22418f4cee5f3bf45820ee7e28073e3583674df7f1332d044a178ca75a174d4f4d7501571464cce0970d2147071d3818d009c1938832c78fe40002e3696f23c1b729837905354e1a024de4391312c2911d7664f7a41a1680 0 128 0xd94ed6323b1ea2f0f96e2f81e21f18440f0a397e9a2c2edd11604f92221ff43eed6a8e28c017b35e22418f4cee5f3bf45820ee7e28073e3583674df7f1332d044a178ca75a174d4f4d7501571464cce0970d2147071d3818d009c1938832c78fe40002e3696f23c1b729837905354e1a024de4391312c2911d7664f7a41a1680 (by decide) rfl) (slice_packed 128 0x1e05b4b75e5bfbaf4f47e2f56928593459a518640d008b675ee521154bbd27c72576187d72e350c24852bedd7ea9f9231272c7290492287e040051cd66b0fecf321329cf5136ace01ed990f63f06525c63d038f171de30212759b3be3d67c49f45d3c2ad0b4dfeef51a412d414025e51581b89c469781fe10000096003781c9b 0 3 0x781c9b (by decide) rfl))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0xc2472ba2623bc15aac46954f1807dbb68324162a1776cc217927b42e335d45ebc55fbf28c4562a356251db813e5eb0a376423382793e84ba2938213f66765941040023561a7eb6ee5b1d225f2758c92bbd7ecd523072bee1e3765eeecc56263f281cdb69ec7fdfb494683fa5857ce0881772ee6b376886abe5001bef8849a227) (lo := 0x27b42e335d45ebc55fbf28c4562a356251db813e5eb0a376423382793e84ba2938213f66765941040023561a7eb6ee5b1d225f2758c92bbd7ecd523072bee1e3765eeecc56263f281cdb69ec7fdfb494683fa5857ce0881772ee6b376886abe5001bef8849a227) (hi := 0xc2472ba2623bc15aac46954f1807dbb68324162a1776cc2179) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0x54115950b7424701f87b0c90352b760f3665b090655817b02e) (y := 0x27b42e335d45ebc55fbf28c4562a356251db813e5eb0a376423382793e84ba2938213f66765941040023561a7eb6ee5b1d225f2758c92bbd7ecd523072bee1e3765eeecc56263f281cdb69ec7fdfb494683fa5857ce0881772ee6b376886abe5001bef8849a227) (z := 0x27b42e335d45ebc55fbf28c4562a356251db813e5eb0a376423382793e84ba2938213f66765941040023561a7eb6ee5b1d225f2758c92bbd7ecd523072bee1e3765eeecc56263f281cdb69ec7fdfb494683fa5857ce0881772ee6b376886abe5001bef8849a22754115950b7424701f87b0c90352b760f3665b090655817b02e) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0xe92e5d80a9428f41e370da34a53ab08a3b449fc41a55c57cfa6075372932c0cbe93ee7da387acc80430c89222c56046d8946af96a4590f4ba01445312018ef835c7e7c976a0ff399987f13cdb16d7de29d619c7c4e3b43a09f42fa0bb50a72f1ef374caacc010c55270ab1b1882824774c3fec92a84d9d50766d0025332dc603) (lo := 0x6075372932c0cbe93ee7da387acc80430c89222c56046d8946af96a4590f4ba01445312018ef835c7e7c976a0ff399987f13cdb16d7de29d619c7c4e3b43a09f42fa0bb50a72f1ef374caacc010c55270ab1b1882824774c3fec92a84d9d50766d0025332dc603) (hi := 0xe92e5d80a9428f41e370da34a53ab08a3b449fc41a55c57cfa) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0xc2472ba2623bc15aac46954f1807dbb68324162a1776cc2179) (y := 0x6075372932c0cbe93ee7da387acc80430c89222c56046d8946af96a4590f4ba01445312018ef835c7e7c976a0ff399987f13cdb16d7de29d619c7c4e3b43a09f42fa0bb50a72f1ef374caacc010c55270ab1b1882824774c3fec92a84d9d50766d0025332dc603) (z := 0x6075372932c0cbe93ee7da387acc80430c89222c56046d8946af96a4590f4ba01445312018ef835c7e7c976a0ff399987f13cdb16d7de29d619c7c4e3b43a09f42fa0bb50a72f1ef374caacc010c55270ab1b1882824774c3fec92a84d9d50766d0025332dc603c2472ba2623bc15aac46954f1807dbb68324162a1776cc2179) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0xb60f6769fc3104a4b851e53f39671bd6307525fc7d2cf9e85e7c3207b058ea5b193fb624607825d84203181866378a60f1466a9fab13347b6f4e380ccd186c2cbf7df27b2d63cdc5df48552d8711c02836269844773de73bbc7fb8d7870dc150df0d4ef2912e234a97481f3dd97febc8eb2740471a40cc2d316355842c7ebb41) (lo := 0x7c3207b058ea5b193fb624607825d84203181866378a60f1466a9fab13347b6f4e380ccd186c2cbf7df27b2d63cdc5df48552d8711c02836269844773de73bbc7fb8d7870dc150df0d4ef2912e234a97481f3dd97febc8eb2740471a40cc2d316355842c7ebb41) (hi := 0xb60f6769fc3104a4b851e53f39671bd6307525fc7d2cf9e85e) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0xe92e5d80a9428f41e370da34a53ab08a3b449fc41a55c57cfa) (y := 0x7c3207b058ea5b193fb624607825d84203181866378a60f1466a9fab13347b6f4e380ccd186c2cbf7df27b2d63cdc5df48552d8711c02836269844773de73bbc7fb8d7870dc150df0d4ef2912e234a97481f3dd97febc8eb2740471a40cc2d316355842c7ebb41) (z := 0x7c3207b058ea5b193fb624607825d84203181866378a60f1466a9fab13347b6f4e380ccd186c2cbf7df27b2d63cdc5df48552d8711c02836269844773de73bbc7fb8d7870dc150df0d4ef2912e234a97481f3dd97febc8eb2740471a40cc2d316355842c7ebb41e92e5d80a9428f41e370da34a53ab08a3b449fc41a55c57cfa) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0xd94ed6323b1ea2f0f96e2f81e21f18440f0a397e9a2c2edd11604f92221ff43eed6a8e28c017b35e22418f4cee5f3bf45820ee7e28073e3583674df7f1332d044a178ca75a174d4f4d7501571464cce0970d2147071d3818d009c1938832c78fe40002e3696f23c1b729837905354e1a024de4391312c2911d7664f7a41a1680) (lo := 0x604f92221ff43eed6a8e28c017b35e22418f4cee5f3bf45820ee7e28073e3583674df7f1332d044a178ca75a174d4f4d7501571464cce0970d2147071d3818d009c1938832c78fe40002e3696f23c1b729837905354e1a024de4391312c2911d7664f7a41a1680) (hi := 0xd94ed6323b1ea2f0f96e2f81e21f18440f0a397e9a2c2edd11) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0xb60f6769fc3104a4b851e53f39671bd6307525fc7d2cf9e85e) (y := 0x604f92221ff43eed6a8e28c017b35e22418f4cee5f3bf45820ee7e28073e3583674df7f1332d044a178ca75a174d4f4d7501571464cce0970d2147071d3818d009c1938832c78fe40002e3696f23c1b729837905354e1a024de4391312c2911d7664f7a41a1680) (z := 0x604f92221ff43eed6a8e28c017b35e22418f4cee5f3bf45820ee7e28073e3583674df7f1332d044a178ca75a174d4f4d7501571464cce0970d2147071d3818d009c1938832c78fe40002e3696f23c1b729837905354e1a024de4391312c2911d7664f7a41a1680b60f6769fc3104a4b851e53f39671bd6307525fc7d2cf9e85e) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_k (m := 25) (n := 3) (k := 28) (x := 0xd94ed6323b1ea2f0f96e2f81e21f18440f0a397e9a2c2edd11) (y := 0x781c9b) (z := 0x781c9bd94ed6323b1ea2f0f96e2f81e21f18440f0a397e9a2c2edd11) rfl rfl).trans ?_
  rfl
theorem wFrameBytes_26 : frameBytes wProof withdrawalClaims 26 = some wFrame_26 := by
  refine frameBytes_of_parts wProof withdrawalClaims wBody_26 26 540 [2] (by decide) wPieces_26 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 26 = 5090 by decide]
    have h1 : slice wProof 5090 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [wProof_eq]; refine (((slice_cat_left _ _ 5090 5 (by decide)).trans ((slice_cat_left _ _ 5090 5 (by decide)).trans ((slice_cat_left _ _ 5090 5 (by decide)).trans ((slice_cat_right_eq _ _ 5090 5 1122 (by decide) (by decide)).trans ((slice_cat_left _ _ 1122 5 (by decide)).trans ((slice_cat_right_eq _ _ 1122 5 98 (by decide) (by decide)).trans ((slice_cat_left _ _ 98 5 (by decide)).trans ((slice_cat_left _ _ 98 5 (by decide)).trans ((slice_cat_left _ _ 98 5 (by decide)).trans (slice_packed 128 0x54115950b7424701f87b0c90352b760f3665b090655817b02e0000021c02251d94fe5b21084b595530576ab2f0144ff353b3177780f81a91b08d5097eb2a20d0439d3c21088c0416a124491bf9fd07b87b3e470108a50c9032857f055aa579a698dc0792dc36744326e75b3b4e475e631f620b8dbd9e5cbbf8364b4661661829 98 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold wBody_26; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold wBody_26; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x27b42e335d45ebc55fbf28c4562a356251db813e5eb0a376423382793e84ba2938213f66765941040023561a7eb6ee5b1d225f2758c92bbd7ecd523072bee1e3765eeecc56263f281cdb69ec7fdfb494683fa5857ce0881772ee6b376886abe5001bef8849a22754115950b7424701f87b0c90352b760f3665b090655817b02e (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x6075372932c0cbe93ee7da387acc80430c89222c56046d8946af96a4590f4ba01445312018ef835c7e7c976a0ff399987f13cdb16d7de29d619c7c4e3b43a09f42fa0bb50a72f1ef374caacc010c55270ab1b1882824774c3fec92a84d9d50766d0025332dc603c2472ba2623bc15aac46954f1807dbb68324162a1776cc2179 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x7c3207b058ea5b193fb624607825d84203181866378a60f1466a9fab13347b6f4e380ccd186c2cbf7df27b2d63cdc5df48552d8711c02836269844773de73bbc7fb8d7870dc150df0d4ef2912e234a97481f3dd97febc8eb2740471a40cc2d316355842c7ebb41e92e5d80a9428f41e370da34a53ab08a3b449fc41a55c57cfa (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x604f92221ff43eed6a8e28c017b35e22418f4cee5f3bf45820ee7e28073e3583674df7f1332d044a178ca75a174d4f4d7501571464cce0970d2147071d3818d009c1938832c78fe40002e3696f23c1b729837905354e1a024de4391312c2911d7664f7a41a1680b60f6769fc3104a4b851e53f39671bd6307525fc7d2cf9e85e (by decide)) (wordsOK_packed 7 0x781c9bd94ed6323b1ea2f0f96e2f81e21f18440f0a397e9a2c2edd11 (by decide))))))
theorem wFrame_len_26 : (wFrame_26).length = 547 := by
  unfold wFrame_26 wBody_26
  simp [le32, D1Inst.T.Sized.size]
theorem wFrame_sig_26 :
    (wFrame_26)[0]?.getD 0 = 0 ∧ (wFrame_26)[1]?.getD 0 = 186 ∧
    (wFrame_26)[2]?.getD 0 = 2 ∧ (wFrame_26)[3]?.getD 0 = 28 ∧
    (wFrame_26)[56]?.getD 0 = 180 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold wFrame_26 wBody_26
  have hpre : ([0, 186] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x27b42e335d45ebc55fbf28c4562a356251db813e5eb0a376423382793e84ba2938213f66765941040023561a7eb6ee5b1d225f2758c92bbd7ecd523072bee1e3765eeecc56263f281cdb69ec7fdfb494683fa5857ce0881772ee6b376886abe5001bef8849a22754115950b7424701f87b0c90352b760f3665b090655817b02e 49]; decide

#print axioms wFrameBytes_26
end V2Model.D1Replay
