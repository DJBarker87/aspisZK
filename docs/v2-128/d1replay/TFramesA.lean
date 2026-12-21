import d1replay.TProof

/-!
# T frame bodies, `frameBytes`, lengths, and `keySig` accessors (rows 0..26)
-/

namespace V2Model.D1Replay
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Concrete
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

def tBody_0 : Bytes := []
def tFrame_0 : Bytes := [0, 160] ++ ([0] ++ le32 0) ++ tBody_0
theorem tPieces_0 : Sequential.pieces tProof transferClaims 0 0 = tBody_0 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 0 0 = slice x 53 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_0 : frameBytes tProof transferClaims 0 = some tFrame_0 := by
  refine frameBytes_of_parts tProof transferClaims tBody_0 0 0 [0] (by decide) tPieces_0 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 0 = 48 by decide]
    have h1 : slice tProof 48 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans (slice_packed 128 0xbc7a0444545a1028d922746bc3ed54b1b5518848546279f62ffe3deef151f04800000020010000000000000000000000000000000000000000fc379823f902692282c3e2973840d1d8941810cf0a69762b189a805689f756ce00000000000000023446355349505341 48 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_0 : (tFrame_0).length = 7 := by
  unfold tFrame_0 tBody_0
  simp [le32]
theorem tFrame_sig_0 :
    (tFrame_0)[0]?.getD 0 = 0 ∧ (tFrame_0)[1]?.getD 0 = 160 ∧
    (tFrame_0)[2]?.getD 0 = 0 ∧ (tFrame_0)[3]?.getD 0 = 0 ∧
    (tFrame_0)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_0]; decide)]; rfl

def tBody_1 : Bytes := []
def tFrame_1 : Bytes := [0, 161] ++ ([0] ++ le32 0) ++ tBody_1
theorem tPieces_1 : Sequential.pieces tProof transferClaims 1 0 = tBody_1 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 1 0 = slice x 58 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_1 : frameBytes tProof transferClaims 1 = some tFrame_1 := by
  refine frameBytes_of_parts tProof transferClaims tBody_1 1 0 [0] (by decide) tPieces_1 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 1 = 53 by decide]
    have h1 : slice tProof 53 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans (slice_packed 128 0xbc7a0444545a1028d922746bc3ed54b1b5518848546279f62ffe3deef151f04800000020010000000000000000000000000000000000000000fc379823f902692282c3e2973840d1d8941810cf0a69762b189a805689f756ce00000000000000023446355349505341 53 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_1 : (tFrame_1).length = 7 := by
  unfold tFrame_1 tBody_1
  simp [le32]
theorem tFrame_sig_1 :
    (tFrame_1)[0]?.getD 0 = 0 ∧ (tFrame_1)[1]?.getD 0 = 161 ∧
    (tFrame_1)[2]?.getD 0 = 0 ∧ (tFrame_1)[3]?.getD 0 = 0 ∧
    (tFrame_1)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_1]; decide)]; rfl

def tBody_2 : Bytes := []
def tFrame_2 : Bytes := [0, 162] ++ ([0] ++ le32 0) ++ tBody_2
theorem tPieces_2 : Sequential.pieces tProof transferClaims 2 0 = tBody_2 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 2 0 = slice x 63 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_2 : frameBytes tProof transferClaims 2 = some tFrame_2 := by
  refine frameBytes_of_parts tProof transferClaims tBody_2 2 0 [0] (by decide) tPieces_2 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 2 = 58 by decide]
    have h1 : slice tProof 58 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans (slice_packed 128 0xbc7a0444545a1028d922746bc3ed54b1b5518848546279f62ffe3deef151f04800000020010000000000000000000000000000000000000000fc379823f902692282c3e2973840d1d8941810cf0a69762b189a805689f756ce00000000000000023446355349505341 58 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_2 : (tFrame_2).length = 7 := by
  unfold tFrame_2 tBody_2
  simp [le32]
theorem tFrame_sig_2 :
    (tFrame_2)[0]?.getD 0 = 0 ∧ (tFrame_2)[1]?.getD 0 = 162 ∧
    (tFrame_2)[2]?.getD 0 = 0 ∧ (tFrame_2)[3]?.getD 0 = 0 ∧
    (tFrame_2)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_2]; decide)]; rfl

def tBody_3 : Bytes := []
def tFrame_3 : Bytes := [0, 163] ++ ([0] ++ le32 0) ++ tBody_3
theorem tPieces_3 : Sequential.pieces tProof transferClaims 3 0 = tBody_3 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 3 0 = slice x 68 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_3 : frameBytes tProof transferClaims 3 = some tFrame_3 := by
  refine frameBytes_of_parts tProof transferClaims tBody_3 3 0 [0] (by decide) tPieces_3 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 3 = 63 by decide]
    have h1 : slice tProof 63 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans (slice_packed 128 0xbc7a0444545a1028d922746bc3ed54b1b5518848546279f62ffe3deef151f04800000020010000000000000000000000000000000000000000fc379823f902692282c3e2973840d1d8941810cf0a69762b189a805689f756ce00000000000000023446355349505341 63 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_3 : (tFrame_3).length = 7 := by
  unfold tFrame_3 tBody_3
  simp [le32]
theorem tFrame_sig_3 :
    (tFrame_3)[0]?.getD 0 = 0 ∧ (tFrame_3)[1]?.getD 0 = 163 ∧
    (tFrame_3)[2]?.getD 0 = 0 ∧ (tFrame_3)[3]?.getD 0 = 0 ∧
    (tFrame_3)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_3]; decide)]; rfl

def tBody_4 : Bytes := (D1Inst.T.packed 32 0xbc7a0444545a1028d922746bc3ed54b1b5518848546279f62ffe3deef151f048).data
def tFrame_4 : Bytes := [0, 164] ++ ([1] ++ le32 32) ++ tBody_4
theorem tPieces_4 : Sequential.pieces tProof transferClaims 4 32 = tBody_4 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 4 32 = slice x 73 32 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_4
  refine (((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans (slice_packed 128 0xbc7a0444545a1028d922746bc3ed54b1b5518848546279f62ffe3deef151f04800000020010000000000000000000000000000000000000000fc379823f902692282c3e2973840d1d8941810cf0a69762b189a805689f756ce00000000000000023446355349505341 73 32 0xbc7a0444545a1028d922746bc3ed54b1b5518848546279f62ffe3deef151f048 (by decide) rfl)))))))))).trans ?_
  rfl
theorem tFrameBytes_4 : frameBytes tProof transferClaims 4 = some tFrame_4 := by
  refine frameBytes_of_parts tProof transferClaims tBody_4 4 32 [1] (by decide) tPieces_4 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 4 = 68 by decide]
    have h1 : slice tProof 68 5 = (D1Inst.T.packed 5 0x2001).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans (slice_packed 128 0xbc7a0444545a1028d922746bc3ed54b1b5518848546279f62ffe3deef151f04800000020010000000000000000000000000000000000000000fc379823f902692282c3e2973840d1d8941810cf0a69762b189a805689f756ce00000000000000023446355349505341 68 5 0x2001 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([1] ++ le32 32) = (D1Inst.T.packed 5 0x2001).data :=
      eq_packed_of_check _ 5 0x2001 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_4; exact D1Inst.T.Sized.size _
  · intro h; exact absurd rfl h
theorem tFrame_len_4 : (tFrame_4).length = 39 := by
  unfold tFrame_4 tBody_4
  simp [le32, D1Inst.T.Sized.size]
theorem tFrame_sig_4 :
    (tFrame_4)[0]?.getD 0 = 0 ∧ (tFrame_4)[1]?.getD 0 = 164 ∧
    (tFrame_4)[2]?.getD 0 = 1 ∧ (tFrame_4)[3]?.getD 0 = 32 ∧
    (tFrame_4)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_4]; decide)]; rfl

def tBody_5 : Bytes := []
def tFrame_5 : Bytes := [0, 165] ++ ([0] ++ le32 0) ++ tBody_5
theorem tPieces_5 : Sequential.pieces tProof transferClaims 5 0 = tBody_5 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 5 0 = slice x 110 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_5 : frameBytes tProof transferClaims 5 = some tFrame_5 := by
  refine frameBytes_of_parts tProof transferClaims tBody_5 5 0 [0] (by decide) tPieces_5 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 5 = 105 by decide]
    have h1 : slice tProof 105 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans (slice_packed 128 0xbc7a0444545a1028d922746bc3ed54b1b5518848546279f62ffe3deef151f04800000020010000000000000000000000000000000000000000fc379823f902692282c3e2973840d1d8941810cf0a69762b189a805689f756ce00000000000000023446355349505341 105 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_5 : (tFrame_5).length = 7 := by
  unfold tFrame_5 tBody_5
  simp [le32]
theorem tFrame_sig_5 :
    (tFrame_5)[0]?.getD 0 = 0 ∧ (tFrame_5)[1]?.getD 0 = 165 ∧
    (tFrame_5)[2]?.getD 0 = 0 ∧ (tFrame_5)[3]?.getD 0 = 0 ∧
    (tFrame_5)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_5]; decide)]; rfl

def tBody_6 : Bytes := []
def tFrame_6 : Bytes := [0, 166] ++ ([0] ++ le32 0) ++ tBody_6
theorem tPieces_6 : Sequential.pieces tProof transferClaims 6 0 = tBody_6 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 6 0 = slice x 115 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_6 : frameBytes tProof transferClaims 6 = some tFrame_6 := by
  refine frameBytes_of_parts tProof transferClaims tBody_6 6 0 [0] (by decide) tPieces_6 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 6 = 110 by decide]
    have h1 : slice tProof 110 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans (slice_packed 128 0xbc7a0444545a1028d922746bc3ed54b1b5518848546279f62ffe3deef151f04800000020010000000000000000000000000000000000000000fc379823f902692282c3e2973840d1d8941810cf0a69762b189a805689f756ce00000000000000023446355349505341 110 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_6 : (tFrame_6).length = 7 := by
  unfold tFrame_6 tBody_6
  simp [le32]
theorem tFrame_sig_6 :
    (tFrame_6)[0]?.getD 0 = 0 ∧ (tFrame_6)[1]?.getD 0 = 166 ∧
    (tFrame_6)[2]?.getD 0 = 0 ∧ (tFrame_6)[3]?.getD 0 = 0 ∧
    (tFrame_6)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_6]; decide)]; rfl

def tBody_7 : Bytes := []
def tFrame_7 : Bytes := [0, 167] ++ ([0] ++ le32 0) ++ tBody_7
theorem tPieces_7 : Sequential.pieces tProof transferClaims 7 0 = tBody_7 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 7 0 = slice x 120 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_7 : frameBytes tProof transferClaims 7 = some tFrame_7 := by
  refine frameBytes_of_parts tProof transferClaims tBody_7 7 0 [0] (by decide) tPieces_7 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 7 = 115 by decide]
    have h1 : slice tProof 115 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans (slice_packed 128 0xbc7a0444545a1028d922746bc3ed54b1b5518848546279f62ffe3deef151f04800000020010000000000000000000000000000000000000000fc379823f902692282c3e2973840d1d8941810cf0a69762b189a805689f756ce00000000000000023446355349505341 115 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_7 : (tFrame_7).length = 7 := by
  unfold tFrame_7 tBody_7
  simp [le32]
theorem tFrame_sig_7 :
    (tFrame_7)[0]?.getD 0 = 0 ∧ (tFrame_7)[1]?.getD 0 = 167 ∧
    (tFrame_7)[2]?.getD 0 = 0 ∧ (tFrame_7)[3]?.getD 0 = 0 ∧
    (tFrame_7)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_7]; decide)]; rfl

def tBody_8 : Bytes := []
def tFrame_8 : Bytes := [0, 168] ++ ([0] ++ le32 0) ++ tBody_8
theorem tPieces_8 : Sequential.pieces tProof transferClaims 8 0 = tBody_8 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 8 0 = slice x 125 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_8 : frameBytes tProof transferClaims 8 = some tFrame_8 := by
  refine frameBytes_of_parts tProof transferClaims tBody_8 8 0 [0] (by decide) tPieces_8 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 8 = 120 by decide]
    have h1 : slice tProof 120 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans (slice_packed 128 0xbc7a0444545a1028d922746bc3ed54b1b5518848546279f62ffe3deef151f04800000020010000000000000000000000000000000000000000fc379823f902692282c3e2973840d1d8941810cf0a69762b189a805689f756ce00000000000000023446355349505341 120 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_8 : (tFrame_8).length = 7 := by
  unfold tFrame_8 tBody_8
  simp [le32]
theorem tFrame_sig_8 :
    (tFrame_8)[0]?.getD 0 = 0 ∧ (tFrame_8)[1]?.getD 0 = 168 ∧
    (tFrame_8)[2]?.getD 0 = 0 ∧ (tFrame_8)[3]?.getD 0 = 0 ∧
    (tFrame_8)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_8]; decide)]; rfl

def tBody_9 : Bytes := []
def tFrame_9 : Bytes := [0, 169] ++ ([0] ++ le32 0) ++ tBody_9
theorem tPieces_9 : Sequential.pieces tProof transferClaims 9 0 = tBody_9 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 9 0 = slice x 130 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_9 : frameBytes tProof transferClaims 9 = some tFrame_9 := by
  refine frameBytes_of_parts tProof transferClaims tBody_9 9 0 [0] (by decide) tPieces_9 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 9 = 125 by decide]
    have h1 : slice tProof 125 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_split_eq _ _ 125 5 3 2 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xbc7a0444545a1028d922746bc3ed54b1b5518848546279f62ffe3deef151f04800000020010000000000000000000000000000000000000000fc379823f902692282c3e2973840d1d8941810cf0a69762b189a805689f756ce00000000000000023446355349505341 125 3 0x0 (by decide) rfl) ((slice_cat_left _ _ 0 2 (by decide)).trans (slice_packed 128 0x6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac420000021c020f76d054128cc0651b17d57f508de51857e3ae8100000014020000000000000000000000000000000000000000000000000000000000000000 0 2 0x0 (by decide) rfl)))))))))))).trans ?_
      refine (packed_append_k (m := 3) (n := 2) (k := 5) (x := 0x0) (y := 0x0) (z := 0x0) rfl rfl).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_9 : (tFrame_9).length = 7 := by
  unfold tFrame_9 tBody_9
  simp [le32]
theorem tFrame_sig_9 :
    (tFrame_9)[0]?.getD 0 = 0 ∧ (tFrame_9)[1]?.getD 0 = 169 ∧
    (tFrame_9)[2]?.getD 0 = 0 ∧ (tFrame_9)[3]?.getD 0 = 0 ∧
    (tFrame_9)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_9]; decide)]; rfl

def tBody_10 : Bytes := []
def tFrame_10 : Bytes := [0, 170] ++ ([0] ++ le32 0) ++ tBody_10
theorem tPieces_10 : Sequential.pieces tProof transferClaims 10 0 = tBody_10 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 10 0 = slice x 135 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_10 : frameBytes tProof transferClaims 10 = some tFrame_10 := by
  refine frameBytes_of_parts tProof transferClaims tBody_10 10 0 [0] (by decide) tPieces_10 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 10 = 130 by decide]
    have h1 : slice tProof 130 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_right_eq _ _ 130 5 2 (by decide) (by decide)).trans ((slice_cat_left _ _ 2 5 (by decide)).trans (slice_packed 128 0x6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac420000021c020f76d054128cc0651b17d57f508de51857e3ae8100000014020000000000000000000000000000000000000000000000000000000000000000 2 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_10 : (tFrame_10).length = 7 := by
  unfold tFrame_10 tBody_10
  simp [le32]
theorem tFrame_sig_10 :
    (tFrame_10)[0]?.getD 0 = 0 ∧ (tFrame_10)[1]?.getD 0 = 170 ∧
    (tFrame_10)[2]?.getD 0 = 0 ∧ (tFrame_10)[3]?.getD 0 = 0 ∧
    (tFrame_10)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_10]; decide)]; rfl

def tBody_11 : Bytes := []
def tFrame_11 : Bytes := [0, 171] ++ ([0] ++ le32 0) ++ tBody_11
theorem tPieces_11 : Sequential.pieces tProof transferClaims 11 0 = tBody_11 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 11 0 = slice x 140 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_11 : frameBytes tProof transferClaims 11 = some tFrame_11 := by
  refine frameBytes_of_parts tProof transferClaims tBody_11 11 0 [0] (by decide) tPieces_11 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 11 = 135 by decide]
    have h1 : slice tProof 135 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_right_eq _ _ 135 5 7 (by decide) (by decide)).trans ((slice_cat_left _ _ 7 5 (by decide)).trans (slice_packed 128 0x6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac420000021c020f76d054128cc0651b17d57f508de51857e3ae8100000014020000000000000000000000000000000000000000000000000000000000000000 7 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_11 : (tFrame_11).length = 7 := by
  unfold tFrame_11 tBody_11
  simp [le32]
theorem tFrame_sig_11 :
    (tFrame_11)[0]?.getD 0 = 0 ∧ (tFrame_11)[1]?.getD 0 = 171 ∧
    (tFrame_11)[2]?.getD 0 = 0 ∧ (tFrame_11)[3]?.getD 0 = 0 ∧
    (tFrame_11)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_11]; decide)]; rfl

def tBody_12 : Bytes := []
def tFrame_12 : Bytes := [0, 172] ++ ([0] ++ le32 0) ++ tBody_12
theorem tPieces_12 : Sequential.pieces tProof transferClaims 12 0 = tBody_12 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 12 0 = slice x 145 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_12 : frameBytes tProof transferClaims 12 = some tFrame_12 := by
  refine frameBytes_of_parts tProof transferClaims tBody_12 12 0 [0] (by decide) tPieces_12 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 12 = 140 by decide]
    have h1 : slice tProof 140 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_right_eq _ _ 140 5 12 (by decide) (by decide)).trans ((slice_cat_left _ _ 12 5 (by decide)).trans (slice_packed 128 0x6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac420000021c020f76d054128cc0651b17d57f508de51857e3ae8100000014020000000000000000000000000000000000000000000000000000000000000000 12 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_12 : (tFrame_12).length = 7 := by
  unfold tFrame_12 tBody_12
  simp [le32]
theorem tFrame_sig_12 :
    (tFrame_12)[0]?.getD 0 = 0 ∧ (tFrame_12)[1]?.getD 0 = 172 ∧
    (tFrame_12)[2]?.getD 0 = 0 ∧ (tFrame_12)[3]?.getD 0 = 0 ∧
    (tFrame_12)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_12]; decide)]; rfl

def tBody_13 : Bytes := []
def tFrame_13 : Bytes := [0, 173] ++ ([0] ++ le32 0) ++ tBody_13
theorem tPieces_13 : Sequential.pieces tProof transferClaims 13 0 = tBody_13 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 13 0 = slice x 150 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_13 : frameBytes tProof transferClaims 13 = some tFrame_13 := by
  refine frameBytes_of_parts tProof transferClaims tBody_13 13 0 [0] (by decide) tPieces_13 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 13 = 145 by decide]
    have h1 : slice tProof 145 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_right_eq _ _ 145 5 17 (by decide) (by decide)).trans ((slice_cat_left _ _ 17 5 (by decide)).trans (slice_packed 128 0x6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac420000021c020f76d054128cc0651b17d57f508de51857e3ae8100000014020000000000000000000000000000000000000000000000000000000000000000 17 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_13 : (tFrame_13).length = 7 := by
  unfold tFrame_13 tBody_13
  simp [le32]
theorem tFrame_sig_13 :
    (tFrame_13)[0]?.getD 0 = 0 ∧ (tFrame_13)[1]?.getD 0 = 173 ∧
    (tFrame_13)[2]?.getD 0 = 0 ∧ (tFrame_13)[3]?.getD 0 = 0 ∧
    (tFrame_13)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_13]; decide)]; rfl

def tBody_14 : Bytes := []
def tFrame_14 : Bytes := [0, 174] ++ ([0] ++ le32 0) ++ tBody_14
theorem tPieces_14 : Sequential.pieces tProof transferClaims 14 0 = tBody_14 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 14 0 = slice x 155 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_14 : frameBytes tProof transferClaims 14 = some tFrame_14 := by
  refine frameBytes_of_parts tProof transferClaims tBody_14 14 0 [0] (by decide) tPieces_14 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 14 = 150 by decide]
    have h1 : slice tProof 150 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_right_eq _ _ 150 5 22 (by decide) (by decide)).trans ((slice_cat_left _ _ 22 5 (by decide)).trans (slice_packed 128 0x6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac420000021c020f76d054128cc0651b17d57f508de51857e3ae8100000014020000000000000000000000000000000000000000000000000000000000000000 22 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_14 : (tFrame_14).length = 7 := by
  unfold tFrame_14 tBody_14
  simp [le32]
theorem tFrame_sig_14 :
    (tFrame_14)[0]?.getD 0 = 0 ∧ (tFrame_14)[1]?.getD 0 = 174 ∧
    (tFrame_14)[2]?.getD 0 = 0 ∧ (tFrame_14)[3]?.getD 0 = 0 ∧
    (tFrame_14)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_14]; decide)]; rfl

def tBody_15 : Bytes := []
def tFrame_15 : Bytes := [0, 175] ++ ([0] ++ le32 0) ++ tBody_15
theorem tPieces_15 : Sequential.pieces tProof transferClaims 15 0 = tBody_15 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 15 0 = slice x 160 0 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, slice_zero]; rfl
theorem tFrameBytes_15 : frameBytes tProof transferClaims 15 = some tFrame_15 := by
  refine frameBytes_of_parts tProof transferClaims tBody_15 15 0 [0] (by decide) tPieces_15 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 15 = 155 by decide]
    have h1 : slice tProof 155 5 = (D1Inst.T.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_right_eq _ _ 155 5 27 (by decide) (by decide)).trans ((slice_cat_left _ _ 27 5 (by decide)).trans (slice_packed 128 0x6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac420000021c020f76d054128cc0651b17d57f508de51857e3ae8100000014020000000000000000000000000000000000000000000000000000000000000000 27 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (D1Inst.T.packed 5 0x0).data :=
      eq_packed_of_check _ 5 0x0 rfl rfl
    exact h1.trans h2.symm
  · rfl
  · intro _; rw [ite_eq_right (by decide)]; exact wordsOK_nil
theorem tFrame_len_15 : (tFrame_15).length = 7 := by
  unfold tFrame_15 tBody_15
  simp [le32]
theorem tFrame_sig_15 :
    (tFrame_15)[0]?.getD 0 = 0 ∧ (tFrame_15)[1]?.getD 0 = 175 ∧
    (tFrame_15)[2]?.getD 0 = 0 ∧ (tFrame_15)[3]?.getD 0 = 0 ∧
    (tFrame_15)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_15]; decide)]; rfl

def tBody_16 : Bytes := (D1Inst.T.packed 20 0xf76d054128cc0651b17d57f508de51857e3ae81).data
def tFrame_16 : Bytes := [0, 176] ++ ([2] ++ le32 20) ++ tBody_16
theorem tPieces_16 : Sequential.pieces tProof transferClaims 16 20 = tBody_16 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 16 20 = slice x 165 20 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_16
  refine (((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_right_eq _ _ 165 20 37 (by decide) (by decide)).trans ((slice_cat_left _ _ 37 20 (by decide)).trans (slice_packed 128 0x6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac420000021c020f76d054128cc0651b17d57f508de51857e3ae8100000014020000000000000000000000000000000000000000000000000000000000000000 37 20 0xf76d054128cc0651b17d57f508de51857e3ae81 (by decide) rfl))))))))))).trans ?_
  rfl
theorem tFrameBytes_16 : frameBytes tProof transferClaims 16 = some tFrame_16 := by
  refine frameBytes_of_parts tProof transferClaims tBody_16 16 20 [2] (by decide) tPieces_16 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 16 = 160 by decide]
    have h1 : slice tProof 160 5 = (D1Inst.T.packed 5 0x1402).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_right_eq _ _ 160 5 32 (by decide) (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans (slice_packed 128 0x6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac420000021c020f76d054128cc0651b17d57f508de51857e3ae8100000014020000000000000000000000000000000000000000000000000000000000000000 32 5 0x1402 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 20) = (D1Inst.T.packed 5 0x1402).data :=
      eq_packed_of_check _ 5 0x1402 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_16; exact D1Inst.T.Sized.size _
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_16; exact (wordsOK_packed 5 0xf76d054128cc0651b17d57f508de51857e3ae81 (by decide))
theorem tFrame_len_16 : (tFrame_16).length = 27 := by
  unfold tFrame_16 tBody_16
  simp [le32, D1Inst.T.Sized.size]
theorem tFrame_sig_16 :
    (tFrame_16)[0]?.getD 0 = 0 ∧ (tFrame_16)[1]?.getD 0 = 176 ∧
    (tFrame_16)[2]?.getD 0 = 2 ∧ (tFrame_16)[3]?.getD 0 = 20 ∧
    (tFrame_16)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_16]; decide)]; rfl

def tBody_17 : Bytes := ((D1Inst.T.packed 128 0x606b36085dfe42b07c8d58427c54b9786b8fd42f65219fe41a17d7f718dc58bc4c3e887e0e185a0c7218217702da027718fc229e616c01ec5040b644483e6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac42).data ++ ((D1Inst.T.packed 128 0x66abe60030074a34445cffc474b87d1b6ea3e8191b1bc910395991b34ae78f7527a6cb8c75558f5722a585084f78c208581b0f3c1f5a53145aced90e6817f87d2ef43291214b9ff3546ea445730a6bbe3502abaa00a4de3842a4adba4582e701582bb82d251ed65b1032dd7374ab85a1400bc6591383e01e005d74566e54c077).data ++ ((D1Inst.T.packed 128 0x6e3e72ea25cea33a5853c67d339e31eb1bcf546d27f4478c061e94a0207fdf231598ded72ca2f7b90ed38b5116912cd3230751cf3ae887756ca4c70f652843be30c90d53067791711ab517f644e5cf93344c43b30045dcda1aca459339fd46876570b23b6455fcd46a34a901291c30350b1306c40aa74e9a13f0656230edbe11).data ++ ((D1Inst.T.packed 128 0x1e4369a87b7d54d6411402d068b636a544b56ee47b96d80a2c475a5826ea602013404ea04f3eb3173a490c1e3aa21f594c731706405d4e7c5a1881296f2e106972e03c00700af50a64b3a1274e3e5abb10432d0726f246db7352a80c612f4ec347e1a977570144716a378efb2aad89d32ca8df896f54668a0bcc030e6e7eacaa).data ++ (D1Inst.T.packed 28 0x788d1fc1662a627d02fa23e364fa41c468ab9cb560a668d01616b910).data))))
def tFrame_17 : Bytes := [0, 177] ++ ([2] ++ le32 540) ++ tBody_17
theorem tPieces_17 : Sequential.pieces tProof transferClaims 17 540 = tBody_17 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 17 540 = slice x 190 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_17
  refine (((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_split_eq _ _ 190 540 194 346 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 190 194 62 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 62 194 66 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac420000021c020f76d054128cc0651b17d57f508de51857e3ae8100000014020000000000000000000000000000000000000000000000000000000000000000 62 66 0x6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac42 (by decide) rfl) (slice_packed 128 0xf87d2ef43291214b9ff3546ea445730a6bbe3502abaa00a4de3842a4adba4582e701582bb82d251ed65b1032dd7374ab85a1400bc6591383e01e005d74566e54c077606b36085dfe42b07c8d58427c54b9786b8fd42f65219fe41a17d7f718dc58bc4c3e887e0e185a0c7218217702da027718fc229e616c01ec5040b644483e 0 128 0xf87d2ef43291214b9ff3546ea445730a6bbe3502abaa00a4de3842a4adba4582e701582bb82d251ed65b1032dd7374ab85a1400bc6591383e01e005d74566e54c077606b36085dfe42b07c8d58427c54b9786b8fd42f65219fe41a17d7f718dc58bc4c3e887e0e185a0c7218217702da027718fc229e616c01ec5040b644483e (by decide) rfl)))) ((slice_cat_split_eq _ _ 0 346 256 90 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x43be30c90d53067791711ab517f644e5cf93344c43b30045dcda1aca459339fd46876570b23b6455fcd46a34a901291c30350b1306c40aa74e9a13f0656230edbe1166abe60030074a34445cffc474b87d1b6ea3e8191b1bc910395991b34ae78f7527a6cb8c75558f5722a585084f78c208581b0f3c1f5a53145aced90e6817 0 128 0x43be30c90d53067791711ab517f644e5cf93344c43b30045dcda1aca459339fd46876570b23b6455fcd46a34a901291c30350b1306c40aa74e9a13f0656230edbe1166abe60030074a34445cffc474b87d1b6ea3e8191b1bc910395991b34ae78f7527a6cb8c75558f5722a585084f78c208581b0f3c1f5a53145aced90e6817 (by decide) rfl) (slice_packed 128 0x106972e03c00700af50a64b3a1274e3e5abb10432d0726f246db7352a80c612f4ec347e1a977570144716a378efb2aad89d32ca8df896f54668a0bcc030e6e7eacaa6e3e72ea25cea33a5853c67d339e31eb1bcf546d27f4478c061e94a0207fdf231598ded72ca2f7b90ed38b5116912cd3230751cf3ae887756ca4c70f6528 0 128 0x106972e03c00700af50a64b3a1274e3e5abb10432d0726f246db7352a80c612f4ec347e1a977570144716a378efb2aad89d32ca8df896f54668a0bcc030e6e7eacaa6e3e72ea25cea33a5853c67d339e31eb1bcf546d27f4478c061e94a0207fdf231598ded72ca2f7b90ed38b5116912cd3230751cf3ae887756ca4c70f6528 (by decide) rfl))) ((slice_cat_left _ _ 0 90 (by decide)).trans (slice_packed 128 0x55258117a32fb31f00089ed16f4f5c935f2e1c958846fcc2c4479cad0e4e6cb5eb0000021c02788d1fc1662a627d02fa23e364fa41c468ab9cb560a668d01616b9101e4369a87b7d54d6411402d068b636a544b56ee47b96d80a2c475a5826ea602013404ea04f3eb3173a490c1e3aa21f594c731706405d4e7c5a1881296f2e 0 90 0x788d1fc1662a627d02fa23e364fa41c468ab9cb560a668d01616b9101e4369a87b7d54d6411402d068b636a544b56ee47b96d80a2c475a5826ea602013404ea04f3eb3173a490c1e3aa21f594c731706405d4e7c5a1881296f2e (by decide) rfl))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 62) (n := 66) (k := 128) (x := 0xf87d2ef43291214b9ff3546ea445730a6bbe3502abaa00a4de3842a4adba4582e701582bb82d251ed65b1032dd7374ab85a1400bc6591383e01e005d74566e54c077606b36085dfe42b07c8d58427c54b9786b8fd42f65219fe41a17d7f718dc58bc4c3e887e0e185a0c7218217702da027718fc229e616c01ec5040b644483e) (lo := 0x606b36085dfe42b07c8d58427c54b9786b8fd42f65219fe41a17d7f718dc58bc4c3e887e0e185a0c7218217702da027718fc229e616c01ec5040b644483e) (hi := 0xf87d2ef43291214b9ff3546ea445730a6bbe3502abaa00a4de3842a4adba4582e701582bb82d251ed65b1032dd7374ab85a1400bc6591383e01e005d74566e54c077) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0x6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac42) (y := 0x606b36085dfe42b07c8d58427c54b9786b8fd42f65219fe41a17d7f718dc58bc4c3e887e0e185a0c7218217702da027718fc229e616c01ec5040b644483e) (z := 0x606b36085dfe42b07c8d58427c54b9786b8fd42f65219fe41a17d7f718dc58bc4c3e887e0e185a0c7218217702da027718fc229e616c01ec5040b644483e6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac42) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 62) (n := 66) (k := 128) (x := 0x43be30c90d53067791711ab517f644e5cf93344c43b30045dcda1aca459339fd46876570b23b6455fcd46a34a901291c30350b1306c40aa74e9a13f0656230edbe1166abe60030074a34445cffc474b87d1b6ea3e8191b1bc910395991b34ae78f7527a6cb8c75558f5722a585084f78c208581b0f3c1f5a53145aced90e6817) (lo := 0x66abe60030074a34445cffc474b87d1b6ea3e8191b1bc910395991b34ae78f7527a6cb8c75558f5722a585084f78c208581b0f3c1f5a53145aced90e6817) (hi := 0x43be30c90d53067791711ab517f644e5cf93344c43b30045dcda1aca459339fd46876570b23b6455fcd46a34a901291c30350b1306c40aa74e9a13f0656230edbe11) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0xf87d2ef43291214b9ff3546ea445730a6bbe3502abaa00a4de3842a4adba4582e701582bb82d251ed65b1032dd7374ab85a1400bc6591383e01e005d74566e54c077) (y := 0x66abe60030074a34445cffc474b87d1b6ea3e8191b1bc910395991b34ae78f7527a6cb8c75558f5722a585084f78c208581b0f3c1f5a53145aced90e6817) (z := 0x66abe60030074a34445cffc474b87d1b6ea3e8191b1bc910395991b34ae78f7527a6cb8c75558f5722a585084f78c208581b0f3c1f5a53145aced90e6817f87d2ef43291214b9ff3546ea445730a6bbe3502abaa00a4de3842a4adba4582e701582bb82d251ed65b1032dd7374ab85a1400bc6591383e01e005d74566e54c077) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 62) (n := 66) (k := 128) (x := 0x106972e03c00700af50a64b3a1274e3e5abb10432d0726f246db7352a80c612f4ec347e1a977570144716a378efb2aad89d32ca8df896f54668a0bcc030e6e7eacaa6e3e72ea25cea33a5853c67d339e31eb1bcf546d27f4478c061e94a0207fdf231598ded72ca2f7b90ed38b5116912cd3230751cf3ae887756ca4c70f6528) (lo := 0x6e3e72ea25cea33a5853c67d339e31eb1bcf546d27f4478c061e94a0207fdf231598ded72ca2f7b90ed38b5116912cd3230751cf3ae887756ca4c70f6528) (hi := 0x106972e03c00700af50a64b3a1274e3e5abb10432d0726f246db7352a80c612f4ec347e1a977570144716a378efb2aad89d32ca8df896f54668a0bcc030e6e7eacaa) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0x43be30c90d53067791711ab517f644e5cf93344c43b30045dcda1aca459339fd46876570b23b6455fcd46a34a901291c30350b1306c40aa74e9a13f0656230edbe11) (y := 0x6e3e72ea25cea33a5853c67d339e31eb1bcf546d27f4478c061e94a0207fdf231598ded72ca2f7b90ed38b5116912cd3230751cf3ae887756ca4c70f6528) (z := 0x6e3e72ea25cea33a5853c67d339e31eb1bcf546d27f4478c061e94a0207fdf231598ded72ca2f7b90ed38b5116912cd3230751cf3ae887756ca4c70f652843be30c90d53067791711ab517f644e5cf93344c43b30045dcda1aca459339fd46876570b23b6455fcd46a34a901291c30350b1306c40aa74e9a13f0656230edbe11) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 62) (n := 28) (k := 90) (x := 0x788d1fc1662a627d02fa23e364fa41c468ab9cb560a668d01616b9101e4369a87b7d54d6411402d068b636a544b56ee47b96d80a2c475a5826ea602013404ea04f3eb3173a490c1e3aa21f594c731706405d4e7c5a1881296f2e) (lo := 0x1e4369a87b7d54d6411402d068b636a544b56ee47b96d80a2c475a5826ea602013404ea04f3eb3173a490c1e3aa21f594c731706405d4e7c5a1881296f2e) (hi := 0x788d1fc1662a627d02fa23e364fa41c468ab9cb560a668d01616b910) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0x106972e03c00700af50a64b3a1274e3e5abb10432d0726f246db7352a80c612f4ec347e1a977570144716a378efb2aad89d32ca8df896f54668a0bcc030e6e7eacaa) (y := 0x1e4369a87b7d54d6411402d068b636a544b56ee47b96d80a2c475a5826ea602013404ea04f3eb3173a490c1e3aa21f594c731706405d4e7c5a1881296f2e) (z := 0x1e4369a87b7d54d6411402d068b636a544b56ee47b96d80a2c475a5826ea602013404ea04f3eb3173a490c1e3aa21f594c731706405d4e7c5a1881296f2e106972e03c00700af50a64b3a1274e3e5abb10432d0726f246db7352a80c612f4ec347e1a977570144716a378efb2aad89d32ca8df896f54668a0bcc030e6e7eacaa) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_17 : frameBytes tProof transferClaims 17 = some tFrame_17 := by
  refine frameBytes_of_parts tProof transferClaims tBody_17 17 540 [2] (by decide) tPieces_17 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 17 = 185 by decide]
    have h1 : slice tProof 185 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_right_eq _ _ 185 5 57 (by decide) (by decide)).trans ((slice_cat_left _ _ 57 5 (by decide)).trans (slice_packed 128 0x6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac420000021c020f76d054128cc0651b17d57f508de51857e3ae8100000014020000000000000000000000000000000000000000000000000000000000000000 57 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_17; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_17; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x606b36085dfe42b07c8d58427c54b9786b8fd42f65219fe41a17d7f718dc58bc4c3e887e0e185a0c7218217702da027718fc229e616c01ec5040b644483e6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac42 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x66abe60030074a34445cffc474b87d1b6ea3e8191b1bc910395991b34ae78f7527a6cb8c75558f5722a585084f78c208581b0f3c1f5a53145aced90e6817f87d2ef43291214b9ff3546ea445730a6bbe3502abaa00a4de3842a4adba4582e701582bb82d251ed65b1032dd7374ab85a1400bc6591383e01e005d74566e54c077 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x6e3e72ea25cea33a5853c67d339e31eb1bcf546d27f4478c061e94a0207fdf231598ded72ca2f7b90ed38b5116912cd3230751cf3ae887756ca4c70f652843be30c90d53067791711ab517f644e5cf93344c43b30045dcda1aca459339fd46876570b23b6455fcd46a34a901291c30350b1306c40aa74e9a13f0656230edbe11 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x1e4369a87b7d54d6411402d068b636a544b56ee47b96d80a2c475a5826ea602013404ea04f3eb3173a490c1e3aa21f594c731706405d4e7c5a1881296f2e106972e03c00700af50a64b3a1274e3e5abb10432d0726f246db7352a80c612f4ec347e1a977570144716a378efb2aad89d32ca8df896f54668a0bcc030e6e7eacaa (by decide)) (wordsOK_packed 7 0x788d1fc1662a627d02fa23e364fa41c468ab9cb560a668d01616b910 (by decide))))))
theorem tFrame_len_17 : (tFrame_17).length = 547 := by
  unfold tFrame_17 tBody_17
  simp [le32, D1Inst.T.Sized.size]
theorem tFrame_sig_17 :
    (tFrame_17)[0]?.getD 0 = 0 ∧ (tFrame_17)[1]?.getD 0 = 177 ∧
    (tFrame_17)[2]?.getD 0 = 2 ∧ (tFrame_17)[3]?.getD 0 = 28 ∧
    (tFrame_17)[56]?.getD 0 = 170 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_17 tBody_17
  have hpre : ([0, 177] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x606b36085dfe42b07c8d58427c54b9786b8fd42f65219fe41a17d7f718dc58bc4c3e887e0e185a0c7218217702da027718fc229e616c01ec5040b644483e6e6933610eb455c9d030766580dc466baaff71b0fcaf496a0ca71a010d101196ccf51385b441476a09021620b1fd28c96615419fd2e34c41f55a036e3f8e2f14ac42 49]; decide

def tBody_18 : Bytes := ((D1Inst.T.packed 128 0x467f659b4b7ec4142c7e598b140e0f4267b6caa9612e4b746211de943d552a446f3412c307ffc54b7d0e59516fcd024511adb9f22a8611c56a6d4a0f23757a3c1c88ff5f27d3eed02336b05b70cc4aff1e79f44f57336d3c6e85f8fe1d8a1855258117a32fb31f00089ed16f4f5c935f2e1c958846fcc2c4479cad0e4e6cb5eb).data ++ ((D1Inst.T.packed 128 0x5f2862082723ce8859fe3749308fc56547c06a805b11404d2052d7fb38ce4c8f046e5d12788b26df13fad6be2ab401877d0766a374cff6da4fb1d80552c0e332607a01742d9cbafe0f94c3774eb79a897dcc6c3b5d7a3d7f68d47d7444d4464503ace07f22c1901a6ce902990f49a10368a03ca0258a1a4915c97ef87287b348).data ++ ((D1Inst.T.packed 128 0x71afff28481f61b37b6fbbdd2525c8d437196a6c0d9cd5692c2afe4869b61a7f3af7f2086c0537427192cf785772be3d2bf203342de523365df958806587974006c0d6d31b5bfd2b30ceb67742d320f46425b3c03b2f089e683d5ab348f45318479f86a312d43572529752ad6791f0f97368f01a2cd9fa31277169a730429ae9).data ++ ((D1Inst.T.packed 128 0x44e3e7a516f3e4da65f677aa733920a84abccdb21180f76002c518c43f6e91f03388234c2ac4f2a051619f8156129fa94fa3d0be6d21bc55734a7cf9529519230d15c2e31b4d3cd34cb069da620519b83ef1bed16b4eb05a2f6f80d40c6b01a2303d379e04e070d44705c50421d0ec200615d51508dfdbbd5fdee0e455d70c85).data ++ (D1Inst.T.packed 28 0x1d6ba00351492754733c5b61791a75a8231b394e18a24575724d35a7).data))))
def tFrame_18 : Bytes := [0, 178] ++ ([2] ++ le32 540) ++ tBody_18
theorem tPieces_18 : Sequential.pieces tProof transferClaims 18 540 = tBody_18 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 18 540 = slice x 735 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_18
  refine (((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_split_eq _ _ 735 540 161 379 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 735 161 351 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 351 161 95 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 95 161 33 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x55258117a32fb31f00089ed16f4f5c935f2e1c958846fcc2c4479cad0e4e6cb5eb0000021c02788d1fc1662a627d02fa23e364fa41c468ab9cb560a668d01616b9101e4369a87b7d54d6411402d068b636a544b56ee47b96d80a2c475a5826ea602013404ea04f3eb3173a490c1e3aa21f594c731706405d4e7c5a1881296f2e 95 33 0x55258117a32fb31f00089ed16f4f5c935f2e1c958846fcc2c4479cad0e4e6cb5eb (by decide) rfl) (slice_packed 128 0x4503ace07f22c1901a6ce902990f49a10368a03ca0258a1a4915c97ef87287b348467f659b4b7ec4142c7e598b140e0f4267b6caa9612e4b746211de943d552a446f3412c307ffc54b7d0e59516fcd024511adb9f22a8611c56a6d4a0f23757a3c1c88ff5f27d3eed02336b05b70cc4aff1e79f44f57336d3c6e85f8fe1d8a18 0 128 0x4503ace07f22c1901a6ce902990f49a10368a03ca0258a1a4915c97ef87287b348467f659b4b7ec4142c7e598b140e0f4267b6caa9612e4b746211de943d552a446f3412c307ffc54b7d0e59516fcd024511adb9f22a8611c56a6d4a0f23757a3c1c88ff5f27d3eed02336b05b70cc4aff1e79f44f57336d3c6e85f8fe1d8a18 (by decide) rfl))))) ((slice_cat_left _ _ 0 379 (by decide)).trans ((slice_cat_split_eq _ _ 0 379 256 123 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x18479f86a312d43572529752ad6791f0f97368f01a2cd9fa31277169a730429ae95f2862082723ce8859fe3749308fc56547c06a805b11404d2052d7fb38ce4c8f046e5d12788b26df13fad6be2ab401877d0766a374cff6da4fb1d80552c0e332607a01742d9cbafe0f94c3774eb79a897dcc6c3b5d7a3d7f68d47d7444d446 0 128 0x18479f86a312d43572529752ad6791f0f97368f01a2cd9fa31277169a730429ae95f2862082723ce8859fe3749308fc56547c06a805b11404d2052d7fb38ce4c8f046e5d12788b26df13fad6be2ab401877d0766a374cff6da4fb1d80552c0e332607a01742d9cbafe0f94c3774eb79a897dcc6c3b5d7a3d7f68d47d7444d446 (by decide) rfl) (slice_packed 128 0xa2303d379e04e070d44705c50421d0ec200615d51508dfdbbd5fdee0e455d70c8571afff28481f61b37b6fbbdd2525c8d437196a6c0d9cd5692c2afe4869b61a7f3af7f2086c0537427192cf785772be3d2bf203342de523365df958806587974006c0d6d31b5bfd2b30ceb67742d320f46425b3c03b2f089e683d5ab348f453 0 128 0xa2303d379e04e070d44705c50421d0ec200615d51508dfdbbd5fdee0e455d70c8571afff28481f61b37b6fbbdd2525c8d437196a6c0d9cd5692c2afe4869b61a7f3af7f2086c0537427192cf785772be3d2bf203342de523365df958806587974006c0d6d31b5bfd2b30ceb67742d320f46425b3c03b2f089e683d5ab348f453 (by decide) rfl))) ((slice_cat_left _ _ 0 123 (by decide)).trans (slice_packed 128 0x21c021d6ba00351492754733c5b61791a75a8231b394e18a24575724d35a744e3e7a516f3e4da65f677aa733920a84abccdb21180f76002c518c43f6e91f03388234c2ac4f2a051619f8156129fa94fa3d0be6d21bc55734a7cf9529519230d15c2e31b4d3cd34cb069da620519b83ef1bed16b4eb05a2f6f80d40c6b01 0 123 0x1d6ba00351492754733c5b61791a75a8231b394e18a24575724d35a744e3e7a516f3e4da65f677aa733920a84abccdb21180f76002c518c43f6e91f03388234c2ac4f2a051619f8156129fa94fa3d0be6d21bc55734a7cf9529519230d15c2e31b4d3cd34cb069da620519b83ef1bed16b4eb05a2f6f80d40c6b01 (by decide) rfl))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 95) (n := 33) (k := 128) (x := 0x4503ace07f22c1901a6ce902990f49a10368a03ca0258a1a4915c97ef87287b348467f659b4b7ec4142c7e598b140e0f4267b6caa9612e4b746211de943d552a446f3412c307ffc54b7d0e59516fcd024511adb9f22a8611c56a6d4a0f23757a3c1c88ff5f27d3eed02336b05b70cc4aff1e79f44f57336d3c6e85f8fe1d8a18) (lo := 0x467f659b4b7ec4142c7e598b140e0f4267b6caa9612e4b746211de943d552a446f3412c307ffc54b7d0e59516fcd024511adb9f22a8611c56a6d4a0f23757a3c1c88ff5f27d3eed02336b05b70cc4aff1e79f44f57336d3c6e85f8fe1d8a18) (hi := 0x4503ace07f22c1901a6ce902990f49a10368a03ca0258a1a4915c97ef87287b348) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0x55258117a32fb31f00089ed16f4f5c935f2e1c958846fcc2c4479cad0e4e6cb5eb) (y := 0x467f659b4b7ec4142c7e598b140e0f4267b6caa9612e4b746211de943d552a446f3412c307ffc54b7d0e59516fcd024511adb9f22a8611c56a6d4a0f23757a3c1c88ff5f27d3eed02336b05b70cc4aff1e79f44f57336d3c6e85f8fe1d8a18) (z := 0x467f659b4b7ec4142c7e598b140e0f4267b6caa9612e4b746211de943d552a446f3412c307ffc54b7d0e59516fcd024511adb9f22a8611c56a6d4a0f23757a3c1c88ff5f27d3eed02336b05b70cc4aff1e79f44f57336d3c6e85f8fe1d8a1855258117a32fb31f00089ed16f4f5c935f2e1c958846fcc2c4479cad0e4e6cb5eb) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 95) (n := 33) (k := 128) (x := 0x18479f86a312d43572529752ad6791f0f97368f01a2cd9fa31277169a730429ae95f2862082723ce8859fe3749308fc56547c06a805b11404d2052d7fb38ce4c8f046e5d12788b26df13fad6be2ab401877d0766a374cff6da4fb1d80552c0e332607a01742d9cbafe0f94c3774eb79a897dcc6c3b5d7a3d7f68d47d7444d446) (lo := 0x5f2862082723ce8859fe3749308fc56547c06a805b11404d2052d7fb38ce4c8f046e5d12788b26df13fad6be2ab401877d0766a374cff6da4fb1d80552c0e332607a01742d9cbafe0f94c3774eb79a897dcc6c3b5d7a3d7f68d47d7444d446) (hi := 0x18479f86a312d43572529752ad6791f0f97368f01a2cd9fa31277169a730429ae9) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0x4503ace07f22c1901a6ce902990f49a10368a03ca0258a1a4915c97ef87287b348) (y := 0x5f2862082723ce8859fe3749308fc56547c06a805b11404d2052d7fb38ce4c8f046e5d12788b26df13fad6be2ab401877d0766a374cff6da4fb1d80552c0e332607a01742d9cbafe0f94c3774eb79a897dcc6c3b5d7a3d7f68d47d7444d446) (z := 0x5f2862082723ce8859fe3749308fc56547c06a805b11404d2052d7fb38ce4c8f046e5d12788b26df13fad6be2ab401877d0766a374cff6da4fb1d80552c0e332607a01742d9cbafe0f94c3774eb79a897dcc6c3b5d7a3d7f68d47d7444d4464503ace07f22c1901a6ce902990f49a10368a03ca0258a1a4915c97ef87287b348) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 95) (n := 33) (k := 128) (x := 0xa2303d379e04e070d44705c50421d0ec200615d51508dfdbbd5fdee0e455d70c8571afff28481f61b37b6fbbdd2525c8d437196a6c0d9cd5692c2afe4869b61a7f3af7f2086c0537427192cf785772be3d2bf203342de523365df958806587974006c0d6d31b5bfd2b30ceb67742d320f46425b3c03b2f089e683d5ab348f453) (lo := 0x71afff28481f61b37b6fbbdd2525c8d437196a6c0d9cd5692c2afe4869b61a7f3af7f2086c0537427192cf785772be3d2bf203342de523365df958806587974006c0d6d31b5bfd2b30ceb67742d320f46425b3c03b2f089e683d5ab348f453) (hi := 0xa2303d379e04e070d44705c50421d0ec200615d51508dfdbbd5fdee0e455d70c85) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0x18479f86a312d43572529752ad6791f0f97368f01a2cd9fa31277169a730429ae9) (y := 0x71afff28481f61b37b6fbbdd2525c8d437196a6c0d9cd5692c2afe4869b61a7f3af7f2086c0537427192cf785772be3d2bf203342de523365df958806587974006c0d6d31b5bfd2b30ceb67742d320f46425b3c03b2f089e683d5ab348f453) (z := 0x71afff28481f61b37b6fbbdd2525c8d437196a6c0d9cd5692c2afe4869b61a7f3af7f2086c0537427192cf785772be3d2bf203342de523365df958806587974006c0d6d31b5bfd2b30ceb67742d320f46425b3c03b2f089e683d5ab348f45318479f86a312d43572529752ad6791f0f97368f01a2cd9fa31277169a730429ae9) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 95) (n := 28) (k := 123) (x := 0x1d6ba00351492754733c5b61791a75a8231b394e18a24575724d35a744e3e7a516f3e4da65f677aa733920a84abccdb21180f76002c518c43f6e91f03388234c2ac4f2a051619f8156129fa94fa3d0be6d21bc55734a7cf9529519230d15c2e31b4d3cd34cb069da620519b83ef1bed16b4eb05a2f6f80d40c6b01) (lo := 0x44e3e7a516f3e4da65f677aa733920a84abccdb21180f76002c518c43f6e91f03388234c2ac4f2a051619f8156129fa94fa3d0be6d21bc55734a7cf9529519230d15c2e31b4d3cd34cb069da620519b83ef1bed16b4eb05a2f6f80d40c6b01) (hi := 0x1d6ba00351492754733c5b61791a75a8231b394e18a24575724d35a7) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0xa2303d379e04e070d44705c50421d0ec200615d51508dfdbbd5fdee0e455d70c85) (y := 0x44e3e7a516f3e4da65f677aa733920a84abccdb21180f76002c518c43f6e91f03388234c2ac4f2a051619f8156129fa94fa3d0be6d21bc55734a7cf9529519230d15c2e31b4d3cd34cb069da620519b83ef1bed16b4eb05a2f6f80d40c6b01) (z := 0x44e3e7a516f3e4da65f677aa733920a84abccdb21180f76002c518c43f6e91f03388234c2ac4f2a051619f8156129fa94fa3d0be6d21bc55734a7cf9529519230d15c2e31b4d3cd34cb069da620519b83ef1bed16b4eb05a2f6f80d40c6b01a2303d379e04e070d44705c50421d0ec200615d51508dfdbbd5fdee0e455d70c85) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_18 : frameBytes tProof transferClaims 18 = some tFrame_18 := by
  refine frameBytes_of_parts tProof transferClaims tBody_18 18 540 [2] (by decide) tPieces_18 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 18 = 730 by decide]
    have h1 : slice tProof 730 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_right_eq _ _ 730 5 346 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 346 5 90 (by decide) (by decide)).trans ((slice_cat_left _ _ 90 5 (by decide)).trans (slice_packed 128 0x55258117a32fb31f00089ed16f4f5c935f2e1c958846fcc2c4479cad0e4e6cb5eb0000021c02788d1fc1662a627d02fa23e364fa41c468ab9cb560a668d01616b9101e4369a87b7d54d6411402d068b636a544b56ee47b96d80a2c475a5826ea602013404ea04f3eb3173a490c1e3aa21f594c731706405d4e7c5a1881296f2e 90 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_18; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_18; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x467f659b4b7ec4142c7e598b140e0f4267b6caa9612e4b746211de943d552a446f3412c307ffc54b7d0e59516fcd024511adb9f22a8611c56a6d4a0f23757a3c1c88ff5f27d3eed02336b05b70cc4aff1e79f44f57336d3c6e85f8fe1d8a1855258117a32fb31f00089ed16f4f5c935f2e1c958846fcc2c4479cad0e4e6cb5eb (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x5f2862082723ce8859fe3749308fc56547c06a805b11404d2052d7fb38ce4c8f046e5d12788b26df13fad6be2ab401877d0766a374cff6da4fb1d80552c0e332607a01742d9cbafe0f94c3774eb79a897dcc6c3b5d7a3d7f68d47d7444d4464503ace07f22c1901a6ce902990f49a10368a03ca0258a1a4915c97ef87287b348 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x71afff28481f61b37b6fbbdd2525c8d437196a6c0d9cd5692c2afe4869b61a7f3af7f2086c0537427192cf785772be3d2bf203342de523365df958806587974006c0d6d31b5bfd2b30ceb67742d320f46425b3c03b2f089e683d5ab348f45318479f86a312d43572529752ad6791f0f97368f01a2cd9fa31277169a730429ae9 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x44e3e7a516f3e4da65f677aa733920a84abccdb21180f76002c518c43f6e91f03388234c2ac4f2a051619f8156129fa94fa3d0be6d21bc55734a7cf9529519230d15c2e31b4d3cd34cb069da620519b83ef1bed16b4eb05a2f6f80d40c6b01a2303d379e04e070d44705c50421d0ec200615d51508dfdbbd5fdee0e455d70c85 (by decide)) (wordsOK_packed 7 0x1d6ba00351492754733c5b61791a75a8231b394e18a24575724d35a7 (by decide))))))
theorem tFrame_len_18 : (tFrame_18).length = 547 := by
  unfold tFrame_18 tBody_18
  simp [le32, D1Inst.T.Sized.size]
theorem tFrame_sig_18 :
    (tFrame_18)[0]?.getD 0 = 0 ∧ (tFrame_18)[1]?.getD 0 = 178 ∧
    (tFrame_18)[2]?.getD 0 = 2 ∧ (tFrame_18)[3]?.getD 0 = 28 ∧
    (tFrame_18)[56]?.getD 0 = 74 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_18 tBody_18
  have hpre : ([0, 178] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x467f659b4b7ec4142c7e598b140e0f4267b6caa9612e4b746211de943d552a446f3412c307ffc54b7d0e59516fcd024511adb9f22a8611c56a6d4a0f23757a3c1c88ff5f27d3eed02336b05b70cc4aff1e79f44f57336d3c6e85f8fe1d8a1855258117a32fb31f00089ed16f4f5c935f2e1c958846fcc2c4479cad0e4e6cb5eb 49]; decide

def tBody_19 : Bytes := ((D1Inst.T.packed 128 0x226640c85fd0bc5e12af8b1c15eb4cb11e49ed5f153e59380f92d5772be523961454d66265e1651b312fc58f527535114117004b7b8fcba913f28db460f6308a2d2c230143c4dda225c80b1e1fbaf6b6419257503bb7491e1fb185d215813acf046c14201227ba4a2c1b610250e2fe911e1296e61c6f62f05b3aed294f44da3b).data ++ ((D1Inst.T.packed 128 0x4fd6ccb08daaca37ed9769e3ec67bb676d613fb3c9b8bc51b9ca0a02bc8b9e734a6dd2e0da0d81502e7a71714d374322d62bd6d488c32be691a991b52bc23495c786433082c8a7e3ae859053de2f3cd7680393c4e94951f1accb03f57f4d8e36b56b99177bd32484705db2d51b542b92343b59429661cfb43c7da1a311516f0).data ++ ((D1Inst.T.packed 128 0x2eed7d121c9422aa6a07e0d213e9d86f0c1abd502811a3a3006182056f42c54e73d5e34d028620f830e3e5ca339c9f5868ec6f2f12cc5a420b7c2f09646b10fa75b608e92f3bbd363dd9699329eebe801642a886714a598713058da202253f68148e774c029f34d74839009a6eb9d5e04b87a6334afd730b5bb11ca52c2dedb8).data ++ ((D1Inst.T.packed 128 0x4a492f4b018632897b07db145bd356f53a32f86e37bb466c6f38e1c97f6660ec0d232a5160d69e1d2b4060596a02f80b3cd407a634737fbb362a25a34bc5cc0e3375d5e4317b46b94fc032733dc7defc2dd5388668678fd45bb5de6a12fe08b7758e11733e4b979854d5838570c18f9312cdd77a1e9ea06f7f97ae1c287382c8).data ++ (D1Inst.T.packed 28 0x7a5d70cf2e5c455d3b529781370c61d85d05bc8a239b61907d0a90b1).data))))
def tFrame_19 : Bytes := [0, 179] ++ ([2] ++ le32 540) ++ tBody_19
theorem tPieces_19 : Sequential.pieces tProof transferClaims 19 540 = tBody_19 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 19 540 = slice x 1280 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_19
  refine (((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_right_eq _ _ 1280 540 384 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 384 540 128 412 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 384 128 128 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 128 128 0 (by decide) (by decide)).trans (slice_packed 128 0x226640c85fd0bc5e12af8b1c15eb4cb11e49ed5f153e59380f92d5772be523961454d66265e1651b312fc58f527535114117004b7b8fcba913f28db460f6308a2d2c230143c4dda225c80b1e1fbaf6b6419257503bb7491e1fb185d215813acf046c14201227ba4a2c1b610250e2fe911e1296e61c6f62f05b3aed294f44da3b 0 128 0x226640c85fd0bc5e12af8b1c15eb4cb11e49ed5f153e59380f92d5772be523961454d66265e1651b312fc58f527535114117004b7b8fcba913f28db460f6308a2d2c230143c4dda225c80b1e1fbaf6b6419257503bb7491e1fb185d215813acf046c14201227ba4a2c1b610250e2fe911e1296e61c6f62f05b3aed294f44da3b (by decide) rfl))) ((slice_cat_split_eq _ _ 0 412 256 156 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x4fd6ccb08daaca37ed9769e3ec67bb676d613fb3c9b8bc51b9ca0a02bc8b9e734a6dd2e0da0d81502e7a71714d374322d62bd6d488c32be691a991b52bc23495c786433082c8a7e3ae859053de2f3cd7680393c4e94951f1accb03f57f4d8e36b56b99177bd32484705db2d51b542b92343b59429661cfb43c7da1a311516f0 0 128 0x4fd6ccb08daaca37ed9769e3ec67bb676d613fb3c9b8bc51b9ca0a02bc8b9e734a6dd2e0da0d81502e7a71714d374322d62bd6d488c32be691a991b52bc23495c786433082c8a7e3ae859053de2f3cd7680393c4e94951f1accb03f57f4d8e36b56b99177bd32484705db2d51b542b92343b59429661cfb43c7da1a311516f0 (by decide) rfl) (slice_packed 128 0x2eed7d121c9422aa6a07e0d213e9d86f0c1abd502811a3a3006182056f42c54e73d5e34d028620f830e3e5ca339c9f5868ec6f2f12cc5a420b7c2f09646b10fa75b608e92f3bbd363dd9699329eebe801642a886714a598713058da202253f68148e774c029f34d74839009a6eb9d5e04b87a6334afd730b5bb11ca52c2dedb8 0 128 0x2eed7d121c9422aa6a07e0d213e9d86f0c1abd502811a3a3006182056f42c54e73d5e34d028620f830e3e5ca339c9f5868ec6f2f12cc5a420b7c2f09646b10fa75b608e92f3bbd363dd9699329eebe801642a886714a598713058da202253f68148e774c029f34d74839009a6eb9d5e04b87a6334afd730b5bb11ca52c2dedb8 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 156 128 28 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x4a492f4b018632897b07db145bd356f53a32f86e37bb466c6f38e1c97f6660ec0d232a5160d69e1d2b4060596a02f80b3cd407a634737fbb362a25a34bc5cc0e3375d5e4317b46b94fc032733dc7defc2dd5388668678fd45bb5de6a12fe08b7758e11733e4b979854d5838570c18f9312cdd77a1e9ea06f7f97ae1c287382c8 0 128 0x4a492f4b018632897b07db145bd356f53a32f86e37bb466c6f38e1c97f6660ec0d232a5160d69e1d2b4060596a02f80b3cd407a634737fbb362a25a34bc5cc0e3375d5e4317b46b94fc032733dc7defc2dd5388668678fd45bb5de6a12fe08b7758e11733e4b979854d5838570c18f9312cdd77a1e9ea06f7f97ae1c287382c8 (by decide) rfl) (slice_packed 128 0x2c6c9602159ab41d1a53a252f9afa86dbf36402ceb43ef56f29efa19eea01b1d1868641218fba10e4dedc73186759d6093c43d38dd17452a660a8b64893ce66e46584d1945185076ed82e84305ca5d597dfb2d52849abe30cffb7d7a5496050000021c027a5d70cf2e5c455d3b529781370c61d85d05bc8a239b61907d0a90b1 0 28 0x7a5d70cf2e5c455d3b529781370c61d85d05bc8a239b61907d0a90b1 (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  try rfl
theorem tFrameBytes_19 : frameBytes tProof transferClaims 19 = some tFrame_19 := by
  refine frameBytes_of_parts tProof transferClaims tBody_19 19 540 [2] (by decide) tPieces_19 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 19 = 1275 by decide]
    have h1 : slice tProof 1275 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_right_eq _ _ 1275 5 379 (by decide) (by decide)).trans ((slice_cat_left _ _ 379 5 (by decide)).trans ((slice_cat_right_eq _ _ 379 5 123 (by decide) (by decide)).trans ((slice_cat_left _ _ 123 5 (by decide)).trans (slice_packed 128 0x21c021d6ba00351492754733c5b61791a75a8231b394e18a24575724d35a744e3e7a516f3e4da65f677aa733920a84abccdb21180f76002c518c43f6e91f03388234c2ac4f2a051619f8156129fa94fa3d0be6d21bc55734a7cf9529519230d15c2e31b4d3cd34cb069da620519b83ef1bed16b4eb05a2f6f80d40c6b01 123 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_19; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_19; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x226640c85fd0bc5e12af8b1c15eb4cb11e49ed5f153e59380f92d5772be523961454d66265e1651b312fc58f527535114117004b7b8fcba913f28db460f6308a2d2c230143c4dda225c80b1e1fbaf6b6419257503bb7491e1fb185d215813acf046c14201227ba4a2c1b610250e2fe911e1296e61c6f62f05b3aed294f44da3b (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x4fd6ccb08daaca37ed9769e3ec67bb676d613fb3c9b8bc51b9ca0a02bc8b9e734a6dd2e0da0d81502e7a71714d374322d62bd6d488c32be691a991b52bc23495c786433082c8a7e3ae859053de2f3cd7680393c4e94951f1accb03f57f4d8e36b56b99177bd32484705db2d51b542b92343b59429661cfb43c7da1a311516f0 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x2eed7d121c9422aa6a07e0d213e9d86f0c1abd502811a3a3006182056f42c54e73d5e34d028620f830e3e5ca339c9f5868ec6f2f12cc5a420b7c2f09646b10fa75b608e92f3bbd363dd9699329eebe801642a886714a598713058da202253f68148e774c029f34d74839009a6eb9d5e04b87a6334afd730b5bb11ca52c2dedb8 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x4a492f4b018632897b07db145bd356f53a32f86e37bb466c6f38e1c97f6660ec0d232a5160d69e1d2b4060596a02f80b3cd407a634737fbb362a25a34bc5cc0e3375d5e4317b46b94fc032733dc7defc2dd5388668678fd45bb5de6a12fe08b7758e11733e4b979854d5838570c18f9312cdd77a1e9ea06f7f97ae1c287382c8 (by decide)) (wordsOK_packed 7 0x7a5d70cf2e5c455d3b529781370c61d85d05bc8a239b61907d0a90b1 (by decide))))))
theorem tFrame_len_19 : (tFrame_19).length = 547 := by
  unfold tFrame_19 tBody_19
  simp [le32, D1Inst.T.Sized.size]
theorem tFrame_sig_19 :
    (tFrame_19)[0]?.getD 0 = 0 ∧ (tFrame_19)[1]?.getD 0 = 179 ∧
    (tFrame_19)[2]?.getD 0 = 2 ∧ (tFrame_19)[3]?.getD 0 = 28 ∧
    (tFrame_19)[56]?.getD 0 = 246 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_19 tBody_19
  have hpre : ([0, 179] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x226640c85fd0bc5e12af8b1c15eb4cb11e49ed5f153e59380f92d5772be523961454d66265e1651b312fc58f527535114117004b7b8fcba913f28db460f6308a2d2c230143c4dda225c80b1e1fbaf6b6419257503bb7491e1fb185d215813acf046c14201227ba4a2c1b610250e2fe911e1296e61c6f62f05b3aed294f44da3b 49]; decide

def tBody_20 : Bytes := ((D1Inst.T.packed 128 0x2126581d6296bcef007180624f7954026ce5f5ee4e54f1c9627565d057901a4f252c6c9602159ab41d1a53a252f9afa86dbf36402ceb43ef56f29efa19eea01b1d1868641218fba10e4dedc73186759d6093c43d38dd17452a660a8b64893ce66e46584d1945185076ed82e84305ca5d597dfb2d52849abe30cffb7d7a549605).data ++ ((D1Inst.T.packed 128 0x3c0101b818585e307284a71b7a5bda0565da661719f4c2774e6160bd578a42f17d1aea2f5d91003a0940acff20344b3c0bf3bb7645078e4c28d844704ff6d8e25c85b7015fd3a3d555b8499f121dfbb96b35cebe3295cad435b058015c3fb40e6574486f2cbf2d893d126e4353bac076743f3196176febbb62feb5cc51d2870a).data ++ ((D1Inst.T.packed 128 0x5e4f403c7c8faad3110f9eb055ebb7796849737608eb73a717b61a080f6d2e1e6ae775ff1e5ad2d265b85be37d36d78b64f041080eee1e827cef9a5a0a077aaa0c5322c0721071be59e758cf67eca89a6b86f5d165b3ef19020d1c6349a001a4532e65fc28098cf07138739904010933591faf7754ab299902fbad7d7e54886a).data ++ ((D1Inst.T.packed 128 0x74f4a96b686944fc12afe9381b7f70fd5a06695b110e6f915c6764270e2c9e1b107bf8a9109063df798c7d7754398d80202b12d166980f1a7862564677a9d51538b7b35e2257e9d77da2e0b86ee34b217a652cc96b53eb77749cae073fc172bc6738f9b5653f8d23035122995e2b09381d56e2cb7527778872be94870c20008d).data ++ (D1Inst.T.packed 28 0x404099a652bee43909fd1d7a5c8b75db6a6d0efe62a5dcf86fe5c3a2).data))))
def tFrame_20 : Bytes := [0, 180] ++ ([2] ++ le32 540) ++ tBody_20
theorem tPieces_20 : Sequential.pieces tProof transferClaims 20 540 = tBody_20 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 20 540 = slice x 1825 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_20
  refine (((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_split_eq _ _ 1825 540 95 445 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 1825 95 929 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 929 95 417 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 417 95 161 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 161 95 33 (by decide) (by decide)).trans (slice_packed 128 0x2c6c9602159ab41d1a53a252f9afa86dbf36402ceb43ef56f29efa19eea01b1d1868641218fba10e4dedc73186759d6093c43d38dd17452a660a8b64893ce66e46584d1945185076ed82e84305ca5d597dfb2d52849abe30cffb7d7a5496050000021c027a5d70cf2e5c455d3b529781370c61d85d05bc8a239b61907d0a90b1 33 95 0x2c6c9602159ab41d1a53a252f9afa86dbf36402ceb43ef56f29efa19eea01b1d1868641218fba10e4dedc73186759d6093c43d38dd17452a660a8b64893ce66e46584d1945185076ed82e84305ca5d597dfb2d52849abe30cffb7d7a549605 (by decide) rfl))))) ((slice_cat_left _ _ 0 445 (by decide)).trans ((slice_cat_left _ _ 0 445 (by decide)).trans ((slice_cat_split_eq _ _ 0 445 256 189 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x1aea2f5d91003a0940acff20344b3c0bf3bb7645078e4c28d844704ff6d8e25c85b7015fd3a3d555b8499f121dfbb96b35cebe3295cad435b058015c3fb40e6574486f2cbf2d893d126e4353bac076743f3196176febbb62feb5cc51d2870a2126581d6296bcef007180624f7954026ce5f5ee4e54f1c9627565d057901a4f25 0 128 0x1aea2f5d91003a0940acff20344b3c0bf3bb7645078e4c28d844704ff6d8e25c85b7015fd3a3d555b8499f121dfbb96b35cebe3295cad435b058015c3fb40e6574486f2cbf2d893d126e4353bac076743f3196176febbb62feb5cc51d2870a2126581d6296bcef007180624f7954026ce5f5ee4e54f1c9627565d057901a4f25 (by decide) rfl) (slice_packed 128 0xe775ff1e5ad2d265b85be37d36d78b64f041080eee1e827cef9a5a0a077aaa0c5322c0721071be59e758cf67eca89a6b86f5d165b3ef19020d1c6349a001a4532e65fc28098cf07138739904010933591faf7754ab299902fbad7d7e54886a3c0101b818585e307284a71b7a5bda0565da661719f4c2774e6160bd578a42f17d 0 128 0xe775ff1e5ad2d265b85be37d36d78b64f041080eee1e827cef9a5a0a077aaa0c5322c0721071be59e758cf67eca89a6b86f5d165b3ef19020d1c6349a001a4532e65fc28098cf07138739904010933591faf7754ab299902fbad7d7e54886a3c0101b818585e307284a71b7a5bda0565da661719f4c2774e6160bd578a42f17d (by decide) rfl))) ((slice_cat_split_eq _ _ 0 189 128 61 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x7bf8a9109063df798c7d7754398d80202b12d166980f1a7862564677a9d51538b7b35e2257e9d77da2e0b86ee34b217a652cc96b53eb77749cae073fc172bc6738f9b5653f8d23035122995e2b09381d56e2cb7527778872be94870c20008d5e4f403c7c8faad3110f9eb055ebb7796849737608eb73a717b61a080f6d2e1e6a 0 128 0x7bf8a9109063df798c7d7754398d80202b12d166980f1a7862564677a9d51538b7b35e2257e9d77da2e0b86ee34b217a652cc96b53eb77749cae073fc172bc6738f9b5653f8d23035122995e2b09381d56e2cb7527778872be94870c20008d5e4f403c7c8faad3110f9eb055ebb7796849737608eb73a717b61a080f6d2e1e6a (by decide) rfl) (slice_packed 128 0x74a3e688fb552e14c240f053b1700c833e66485a5bf4e9e806f7663d58b5011de1e07e97f5530d39d0d2a903ca93b1747763269654127babfd379c5c14c0000021c02404099a652bee43909fd1d7a5c8b75db6a6d0efe62a5dcf86fe5c3a274f4a96b686944fc12afe9381b7f70fd5a06695b110e6f915c6764270e2c9e1b10 0 61 0x404099a652bee43909fd1d7a5c8b75db6a6d0efe62a5dcf86fe5c3a274f4a96b686944fc12afe9381b7f70fd5a06695b110e6f915c6764270e2c9e1b10 (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 33) (n := 95) (k := 128) (x := 0x1aea2f5d91003a0940acff20344b3c0bf3bb7645078e4c28d844704ff6d8e25c85b7015fd3a3d555b8499f121dfbb96b35cebe3295cad435b058015c3fb40e6574486f2cbf2d893d126e4353bac076743f3196176febbb62feb5cc51d2870a2126581d6296bcef007180624f7954026ce5f5ee4e54f1c9627565d057901a4f25) (lo := 0x2126581d6296bcef007180624f7954026ce5f5ee4e54f1c9627565d057901a4f25) (hi := 0x1aea2f5d91003a0940acff20344b3c0bf3bb7645078e4c28d844704ff6d8e25c85b7015fd3a3d555b8499f121dfbb96b35cebe3295cad435b058015c3fb40e6574486f2cbf2d893d126e4353bac076743f3196176febbb62feb5cc51d2870a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0x2c6c9602159ab41d1a53a252f9afa86dbf36402ceb43ef56f29efa19eea01b1d1868641218fba10e4dedc73186759d6093c43d38dd17452a660a8b64893ce66e46584d1945185076ed82e84305ca5d597dfb2d52849abe30cffb7d7a549605) (y := 0x2126581d6296bcef007180624f7954026ce5f5ee4e54f1c9627565d057901a4f25) (z := 0x2126581d6296bcef007180624f7954026ce5f5ee4e54f1c9627565d057901a4f252c6c9602159ab41d1a53a252f9afa86dbf36402ceb43ef56f29efa19eea01b1d1868641218fba10e4dedc73186759d6093c43d38dd17452a660a8b64893ce66e46584d1945185076ed82e84305ca5d597dfb2d52849abe30cffb7d7a549605) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 33) (n := 95) (k := 128) (x := 0xe775ff1e5ad2d265b85be37d36d78b64f041080eee1e827cef9a5a0a077aaa0c5322c0721071be59e758cf67eca89a6b86f5d165b3ef19020d1c6349a001a4532e65fc28098cf07138739904010933591faf7754ab299902fbad7d7e54886a3c0101b818585e307284a71b7a5bda0565da661719f4c2774e6160bd578a42f17d) (lo := 0x3c0101b818585e307284a71b7a5bda0565da661719f4c2774e6160bd578a42f17d) (hi := 0xe775ff1e5ad2d265b85be37d36d78b64f041080eee1e827cef9a5a0a077aaa0c5322c0721071be59e758cf67eca89a6b86f5d165b3ef19020d1c6349a001a4532e65fc28098cf07138739904010933591faf7754ab299902fbad7d7e54886a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0x1aea2f5d91003a0940acff20344b3c0bf3bb7645078e4c28d844704ff6d8e25c85b7015fd3a3d555b8499f121dfbb96b35cebe3295cad435b058015c3fb40e6574486f2cbf2d893d126e4353bac076743f3196176febbb62feb5cc51d2870a) (y := 0x3c0101b818585e307284a71b7a5bda0565da661719f4c2774e6160bd578a42f17d) (z := 0x3c0101b818585e307284a71b7a5bda0565da661719f4c2774e6160bd578a42f17d1aea2f5d91003a0940acff20344b3c0bf3bb7645078e4c28d844704ff6d8e25c85b7015fd3a3d555b8499f121dfbb96b35cebe3295cad435b058015c3fb40e6574486f2cbf2d893d126e4353bac076743f3196176febbb62feb5cc51d2870a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 33) (n := 95) (k := 128) (x := 0x7bf8a9109063df798c7d7754398d80202b12d166980f1a7862564677a9d51538b7b35e2257e9d77da2e0b86ee34b217a652cc96b53eb77749cae073fc172bc6738f9b5653f8d23035122995e2b09381d56e2cb7527778872be94870c20008d5e4f403c7c8faad3110f9eb055ebb7796849737608eb73a717b61a080f6d2e1e6a) (lo := 0x5e4f403c7c8faad3110f9eb055ebb7796849737608eb73a717b61a080f6d2e1e6a) (hi := 0x7bf8a9109063df798c7d7754398d80202b12d166980f1a7862564677a9d51538b7b35e2257e9d77da2e0b86ee34b217a652cc96b53eb77749cae073fc172bc6738f9b5653f8d23035122995e2b09381d56e2cb7527778872be94870c20008d) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0xe775ff1e5ad2d265b85be37d36d78b64f041080eee1e827cef9a5a0a077aaa0c5322c0721071be59e758cf67eca89a6b86f5d165b3ef19020d1c6349a001a4532e65fc28098cf07138739904010933591faf7754ab299902fbad7d7e54886a) (y := 0x5e4f403c7c8faad3110f9eb055ebb7796849737608eb73a717b61a080f6d2e1e6a) (z := 0x5e4f403c7c8faad3110f9eb055ebb7796849737608eb73a717b61a080f6d2e1e6ae775ff1e5ad2d265b85be37d36d78b64f041080eee1e827cef9a5a0a077aaa0c5322c0721071be59e758cf67eca89a6b86f5d165b3ef19020d1c6349a001a4532e65fc28098cf07138739904010933591faf7754ab299902fbad7d7e54886a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 33) (n := 28) (k := 61) (x := 0x404099a652bee43909fd1d7a5c8b75db6a6d0efe62a5dcf86fe5c3a274f4a96b686944fc12afe9381b7f70fd5a06695b110e6f915c6764270e2c9e1b10) (lo := 0x74f4a96b686944fc12afe9381b7f70fd5a06695b110e6f915c6764270e2c9e1b10) (hi := 0x404099a652bee43909fd1d7a5c8b75db6a6d0efe62a5dcf86fe5c3a2) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0x7bf8a9109063df798c7d7754398d80202b12d166980f1a7862564677a9d51538b7b35e2257e9d77da2e0b86ee34b217a652cc96b53eb77749cae073fc172bc6738f9b5653f8d23035122995e2b09381d56e2cb7527778872be94870c20008d) (y := 0x74f4a96b686944fc12afe9381b7f70fd5a06695b110e6f915c6764270e2c9e1b10) (z := 0x74f4a96b686944fc12afe9381b7f70fd5a06695b110e6f915c6764270e2c9e1b107bf8a9109063df798c7d7754398d80202b12d166980f1a7862564677a9d51538b7b35e2257e9d77da2e0b86ee34b217a652cc96b53eb77749cae073fc172bc6738f9b5653f8d23035122995e2b09381d56e2cb7527778872be94870c20008d) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_20 : frameBytes tProof transferClaims 20 = some tFrame_20 := by
  refine frameBytes_of_parts tProof transferClaims tBody_20 20 540 [2] (by decide) tPieces_20 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 20 = 1820 by decide]
    have h1 : slice tProof 1820 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_right_eq _ _ 1820 5 924 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 924 5 412 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 412 5 156 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 156 5 28 (by decide) (by decide)).trans (slice_packed 128 0x2c6c9602159ab41d1a53a252f9afa86dbf36402ceb43ef56f29efa19eea01b1d1868641218fba10e4dedc73186759d6093c43d38dd17452a660a8b64893ce66e46584d1945185076ed82e84305ca5d597dfb2d52849abe30cffb7d7a5496050000021c027a5d70cf2e5c455d3b529781370c61d85d05bc8a239b61907d0a90b1 28 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_20; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_20; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x2126581d6296bcef007180624f7954026ce5f5ee4e54f1c9627565d057901a4f252c6c9602159ab41d1a53a252f9afa86dbf36402ceb43ef56f29efa19eea01b1d1868641218fba10e4dedc73186759d6093c43d38dd17452a660a8b64893ce66e46584d1945185076ed82e84305ca5d597dfb2d52849abe30cffb7d7a549605 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x3c0101b818585e307284a71b7a5bda0565da661719f4c2774e6160bd578a42f17d1aea2f5d91003a0940acff20344b3c0bf3bb7645078e4c28d844704ff6d8e25c85b7015fd3a3d555b8499f121dfbb96b35cebe3295cad435b058015c3fb40e6574486f2cbf2d893d126e4353bac076743f3196176febbb62feb5cc51d2870a (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x5e4f403c7c8faad3110f9eb055ebb7796849737608eb73a717b61a080f6d2e1e6ae775ff1e5ad2d265b85be37d36d78b64f041080eee1e827cef9a5a0a077aaa0c5322c0721071be59e758cf67eca89a6b86f5d165b3ef19020d1c6349a001a4532e65fc28098cf07138739904010933591faf7754ab299902fbad7d7e54886a (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x74f4a96b686944fc12afe9381b7f70fd5a06695b110e6f915c6764270e2c9e1b107bf8a9109063df798c7d7754398d80202b12d166980f1a7862564677a9d51538b7b35e2257e9d77da2e0b86ee34b217a652cc96b53eb77749cae073fc172bc6738f9b5653f8d23035122995e2b09381d56e2cb7527778872be94870c20008d (by decide)) (wordsOK_packed 7 0x404099a652bee43909fd1d7a5c8b75db6a6d0efe62a5dcf86fe5c3a2 (by decide))))))
theorem tFrame_len_20 : (tFrame_20).length = 547 := by
  unfold tFrame_20 tBody_20
  simp [le32, D1Inst.T.Sized.size]
theorem tFrame_sig_20 :
    (tFrame_20)[0]?.getD 0 = 0 ∧ (tFrame_20)[1]?.getD 0 = 180 ∧
    (tFrame_20)[2]?.getD 0 = 2 ∧ (tFrame_20)[3]?.getD 0 = 28 ∧
    (tFrame_20)[56]?.getD 0 = 117 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_20 tBody_20
  have hpre : ([0, 180] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x2126581d6296bcef007180624f7954026ce5f5ee4e54f1c9627565d057901a4f252c6c9602159ab41d1a53a252f9afa86dbf36402ceb43ef56f29efa19eea01b1d1868641218fba10e4dedc73186759d6093c43d38dd17452a660a8b64893ce66e46584d1945185076ed82e84305ca5d597dfb2d52849abe30cffb7d7a549605 49]; decide

def tBody_21 : Bytes := ((D1Inst.T.packed 128 0xd84792804fbff55252b03bb6ce950674e1f0df559b53aa72b892e381094ff1a3b604f4c1277541c7063f472473935f30c3b873c4c61538a679df935113ed0620a69074a3e688fb552e14c240f053b1700c833e66485a5bf4e9e806f7663d58b5011de1e07e97f5530d39d0d2a903ca93b1747763269654127babfd379c5c14c).data ++ ((D1Inst.T.packed 128 0x1be666dd6efb0e590a51ebe46ac97e8c387cd37d6edd85763533a31457df683e20427ac05246bdd47917fbec3cd70e8301cd55c927db49621c639209565b5d935c92dcc8791321b9627723b4780c98c36188ceff525fc126734ea3222c188b1a795b93ce04e9a9bb124847a53ae829212fa4ce2a3326adb00f2fa61a1688798a).data ++ ((D1Inst.T.packed 128 0x13caa9dc56d85bb962cf297c04336e923debfac271893bfe2f7799ea11020a0064a749141d335ef4361549514f4a453b1dc24eff625ae5cb05472a3102858f90589cd191250574153624ad7824e69476236ea9814b1bb51d1c8ee64f6e6b39106f9bb03d0f479435598424fa4a51288c0f2d15880e67858e78a4690d2fc743f3).data ++ ((D1Inst.T.packed 128 0x2d33308746c0829b4d8f76a1664a8fdf60d42b0c0c3634fc6879961d7a83e3d569182b6d50eb7f52031a1b91733297b9113b7fa42c8ceacc0ebf88f47da6118801d06aa034a468f742c4860325cc68c060552f6625cc13e2039a1c4a7866703f7348916f2954916f52ee043736435d7c0f35388a03c875b34a7a7037693dcf60).data ++ (D1Inst.T.packed 28 0x45d035765775a9db55655e29168f18a96ef9d831149df8c70e5df828).data))))
def tFrame_21 : Bytes := [0, 181] ++ ([2] ++ le32 540) ++ tBody_21
theorem tPieces_21 : Sequential.pieces tProof transferClaims 21 540 = tBody_21 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 21 540 = slice x 2370 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_21
  refine (((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_right_eq _ _ 2370 540 450 (by decide) (by decide)).trans ((slice_cat_left _ _ 450 540 (by decide)).trans ((slice_cat_split_eq _ _ 450 540 62 478 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 450 62 194 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 194 62 66 (by decide) (by decide)).trans (slice_packed 128 0x74a3e688fb552e14c240f053b1700c833e66485a5bf4e9e806f7663d58b5011de1e07e97f5530d39d0d2a903ca93b1747763269654127babfd379c5c14c0000021c02404099a652bee43909fd1d7a5c8b75db6a6d0efe62a5dcf86fe5c3a274f4a96b686944fc12afe9381b7f70fd5a06695b110e6f915c6764270e2c9e1b10 66 62 0x74a3e688fb552e14c240f053b1700c833e66485a5bf4e9e806f7663d58b5011de1e07e97f5530d39d0d2a903ca93b1747763269654127babfd379c5c14c (by decide) rfl))) ((slice_cat_split_eq _ _ 0 478 256 222 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xdcc8791321b9627723b4780c98c36188ceff525fc126734ea3222c188b1a795b93ce04e9a9bb124847a53ae829212fa4ce2a3326adb00f2fa61a1688798a0d84792804fbff55252b03bb6ce950674e1f0df559b53aa72b892e381094ff1a3b604f4c1277541c7063f472473935f30c3b873c4c61538a679df935113ed0620a69 0 128 0xdcc8791321b9627723b4780c98c36188ceff525fc126734ea3222c188b1a795b93ce04e9a9bb124847a53ae829212fa4ce2a3326adb00f2fa61a1688798a0d84792804fbff55252b03bb6ce950674e1f0df559b53aa72b892e381094ff1a3b604f4c1277541c7063f472473935f30c3b873c4c61538a679df935113ed0620a69 (by decide) rfl) (slice_packed 128 0xd191250574153624ad7824e69476236ea9814b1bb51d1c8ee64f6e6b39106f9bb03d0f479435598424fa4a51288c0f2d15880e67858e78a4690d2fc743f31be666dd6efb0e590a51ebe46ac97e8c387cd37d6edd85763533a31457df683e20427ac05246bdd47917fbec3cd70e8301cd55c927db49621c639209565b5d935c92 0 128 0xd191250574153624ad7824e69476236ea9814b1bb51d1c8ee64f6e6b39106f9bb03d0f479435598424fa4a51288c0f2d15880e67858e78a4690d2fc743f31be666dd6efb0e590a51ebe46ac97e8c387cd37d6edd85763533a31457df683e20427ac05246bdd47917fbec3cd70e8301cd55c927db49621c639209565b5d935c92 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 222 128 94 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x6aa034a468f742c4860325cc68c060552f6625cc13e2039a1c4a7866703f7348916f2954916f52ee043736435d7c0f35388a03c875b34a7a7037693dcf6013caa9dc56d85bb962cf297c04336e923debfac271893bfe2f7799ea11020a0064a749141d335ef4361549514f4a453b1dc24eff625ae5cb05472a3102858f90589c 0 128 0x6aa034a468f742c4860325cc68c060552f6625cc13e2039a1c4a7866703f7348916f2954916f52ee043736435d7c0f35388a03c875b34a7a7037693dcf6013caa9dc56d85bb962cf297c04336e923debfac271893bfe2f7799ea11020a0064a749141d335ef4361549514f4a453b1dc24eff625ae5cb05472a3102858f90589c (by decide) rfl) (slice_packed 128 0x51da33fbc66548940305bb8ea032e791c11f7bfb244b466ef77cdb7470000021c0245d035765775a9db55655e29168f18a96ef9d831149df8c70e5df8282d33308746c0829b4d8f76a1664a8fdf60d42b0c0c3634fc6879961d7a83e3d569182b6d50eb7f52031a1b91733297b9113b7fa42c8ceacc0ebf88f47da6118801d0 0 94 0x45d035765775a9db55655e29168f18a96ef9d831149df8c70e5df8282d33308746c0829b4d8f76a1664a8fdf60d42b0c0c3634fc6879961d7a83e3d569182b6d50eb7f52031a1b91733297b9113b7fa42c8ceacc0ebf88f47da6118801d0 (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 66) (n := 62) (k := 128) (x := 0xdcc8791321b9627723b4780c98c36188ceff525fc126734ea3222c188b1a795b93ce04e9a9bb124847a53ae829212fa4ce2a3326adb00f2fa61a1688798a0d84792804fbff55252b03bb6ce950674e1f0df559b53aa72b892e381094ff1a3b604f4c1277541c7063f472473935f30c3b873c4c61538a679df935113ed0620a69) (lo := 0xd84792804fbff55252b03bb6ce950674e1f0df559b53aa72b892e381094ff1a3b604f4c1277541c7063f472473935f30c3b873c4c61538a679df935113ed0620a69) (hi := 0xdcc8791321b9627723b4780c98c36188ceff525fc126734ea3222c188b1a795b93ce04e9a9bb124847a53ae829212fa4ce2a3326adb00f2fa61a1688798a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0x74a3e688fb552e14c240f053b1700c833e66485a5bf4e9e806f7663d58b5011de1e07e97f5530d39d0d2a903ca93b1747763269654127babfd379c5c14c) (y := 0xd84792804fbff55252b03bb6ce950674e1f0df559b53aa72b892e381094ff1a3b604f4c1277541c7063f472473935f30c3b873c4c61538a679df935113ed0620a69) (z := 0xd84792804fbff55252b03bb6ce950674e1f0df559b53aa72b892e381094ff1a3b604f4c1277541c7063f472473935f30c3b873c4c61538a679df935113ed0620a69074a3e688fb552e14c240f053b1700c833e66485a5bf4e9e806f7663d58b5011de1e07e97f5530d39d0d2a903ca93b1747763269654127babfd379c5c14c) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 66) (n := 62) (k := 128) (x := 0xd191250574153624ad7824e69476236ea9814b1bb51d1c8ee64f6e6b39106f9bb03d0f479435598424fa4a51288c0f2d15880e67858e78a4690d2fc743f31be666dd6efb0e590a51ebe46ac97e8c387cd37d6edd85763533a31457df683e20427ac05246bdd47917fbec3cd70e8301cd55c927db49621c639209565b5d935c92) (lo := 0x1be666dd6efb0e590a51ebe46ac97e8c387cd37d6edd85763533a31457df683e20427ac05246bdd47917fbec3cd70e8301cd55c927db49621c639209565b5d935c92) (hi := 0xd191250574153624ad7824e69476236ea9814b1bb51d1c8ee64f6e6b39106f9bb03d0f479435598424fa4a51288c0f2d15880e67858e78a4690d2fc743f3) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0xdcc8791321b9627723b4780c98c36188ceff525fc126734ea3222c188b1a795b93ce04e9a9bb124847a53ae829212fa4ce2a3326adb00f2fa61a1688798a) (y := 0x1be666dd6efb0e590a51ebe46ac97e8c387cd37d6edd85763533a31457df683e20427ac05246bdd47917fbec3cd70e8301cd55c927db49621c639209565b5d935c92) (z := 0x1be666dd6efb0e590a51ebe46ac97e8c387cd37d6edd85763533a31457df683e20427ac05246bdd47917fbec3cd70e8301cd55c927db49621c639209565b5d935c92dcc8791321b9627723b4780c98c36188ceff525fc126734ea3222c188b1a795b93ce04e9a9bb124847a53ae829212fa4ce2a3326adb00f2fa61a1688798a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 66) (n := 62) (k := 128) (x := 0x6aa034a468f742c4860325cc68c060552f6625cc13e2039a1c4a7866703f7348916f2954916f52ee043736435d7c0f35388a03c875b34a7a7037693dcf6013caa9dc56d85bb962cf297c04336e923debfac271893bfe2f7799ea11020a0064a749141d335ef4361549514f4a453b1dc24eff625ae5cb05472a3102858f90589c) (lo := 0x13caa9dc56d85bb962cf297c04336e923debfac271893bfe2f7799ea11020a0064a749141d335ef4361549514f4a453b1dc24eff625ae5cb05472a3102858f90589c) (hi := 0x6aa034a468f742c4860325cc68c060552f6625cc13e2039a1c4a7866703f7348916f2954916f52ee043736435d7c0f35388a03c875b34a7a7037693dcf60) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0xd191250574153624ad7824e69476236ea9814b1bb51d1c8ee64f6e6b39106f9bb03d0f479435598424fa4a51288c0f2d15880e67858e78a4690d2fc743f3) (y := 0x13caa9dc56d85bb962cf297c04336e923debfac271893bfe2f7799ea11020a0064a749141d335ef4361549514f4a453b1dc24eff625ae5cb05472a3102858f90589c) (z := 0x13caa9dc56d85bb962cf297c04336e923debfac271893bfe2f7799ea11020a0064a749141d335ef4361549514f4a453b1dc24eff625ae5cb05472a3102858f90589cd191250574153624ad7824e69476236ea9814b1bb51d1c8ee64f6e6b39106f9bb03d0f479435598424fa4a51288c0f2d15880e67858e78a4690d2fc743f3) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 66) (n := 28) (k := 94) (x := 0x45d035765775a9db55655e29168f18a96ef9d831149df8c70e5df8282d33308746c0829b4d8f76a1664a8fdf60d42b0c0c3634fc6879961d7a83e3d569182b6d50eb7f52031a1b91733297b9113b7fa42c8ceacc0ebf88f47da6118801d0) (lo := 0x2d33308746c0829b4d8f76a1664a8fdf60d42b0c0c3634fc6879961d7a83e3d569182b6d50eb7f52031a1b91733297b9113b7fa42c8ceacc0ebf88f47da6118801d0) (hi := 0x45d035765775a9db55655e29168f18a96ef9d831149df8c70e5df828) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0x6aa034a468f742c4860325cc68c060552f6625cc13e2039a1c4a7866703f7348916f2954916f52ee043736435d7c0f35388a03c875b34a7a7037693dcf60) (y := 0x2d33308746c0829b4d8f76a1664a8fdf60d42b0c0c3634fc6879961d7a83e3d569182b6d50eb7f52031a1b91733297b9113b7fa42c8ceacc0ebf88f47da6118801d0) (z := 0x2d33308746c0829b4d8f76a1664a8fdf60d42b0c0c3634fc6879961d7a83e3d569182b6d50eb7f52031a1b91733297b9113b7fa42c8ceacc0ebf88f47da6118801d06aa034a468f742c4860325cc68c060552f6625cc13e2039a1c4a7866703f7348916f2954916f52ee043736435d7c0f35388a03c875b34a7a7037693dcf60) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_21 : frameBytes tProof transferClaims 21 = some tFrame_21 := by
  refine frameBytes_of_parts tProof transferClaims tBody_21 21 540 [2] (by decide) tPieces_21 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 21 = 2365 by decide]
    have h1 : slice tProof 2365 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_right_eq _ _ 2365 5 445 (by decide) (by decide)).trans ((slice_cat_left _ _ 445 5 (by decide)).trans ((slice_cat_left _ _ 445 5 (by decide)).trans ((slice_cat_right_eq _ _ 445 5 189 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 189 5 61 (by decide) (by decide)).trans (slice_packed 128 0x74a3e688fb552e14c240f053b1700c833e66485a5bf4e9e806f7663d58b5011de1e07e97f5530d39d0d2a903ca93b1747763269654127babfd379c5c14c0000021c02404099a652bee43909fd1d7a5c8b75db6a6d0efe62a5dcf86fe5c3a274f4a96b686944fc12afe9381b7f70fd5a06695b110e6f915c6764270e2c9e1b10 61 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_21; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_21; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0xd84792804fbff55252b03bb6ce950674e1f0df559b53aa72b892e381094ff1a3b604f4c1277541c7063f472473935f30c3b873c4c61538a679df935113ed0620a69074a3e688fb552e14c240f053b1700c833e66485a5bf4e9e806f7663d58b5011de1e07e97f5530d39d0d2a903ca93b1747763269654127babfd379c5c14c (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x1be666dd6efb0e590a51ebe46ac97e8c387cd37d6edd85763533a31457df683e20427ac05246bdd47917fbec3cd70e8301cd55c927db49621c639209565b5d935c92dcc8791321b9627723b4780c98c36188ceff525fc126734ea3222c188b1a795b93ce04e9a9bb124847a53ae829212fa4ce2a3326adb00f2fa61a1688798a (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x13caa9dc56d85bb962cf297c04336e923debfac271893bfe2f7799ea11020a0064a749141d335ef4361549514f4a453b1dc24eff625ae5cb05472a3102858f90589cd191250574153624ad7824e69476236ea9814b1bb51d1c8ee64f6e6b39106f9bb03d0f479435598424fa4a51288c0f2d15880e67858e78a4690d2fc743f3 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x2d33308746c0829b4d8f76a1664a8fdf60d42b0c0c3634fc6879961d7a83e3d569182b6d50eb7f52031a1b91733297b9113b7fa42c8ceacc0ebf88f47da6118801d06aa034a468f742c4860325cc68c060552f6625cc13e2039a1c4a7866703f7348916f2954916f52ee043736435d7c0f35388a03c875b34a7a7037693dcf60 (by decide)) (wordsOK_packed 7 0x45d035765775a9db55655e29168f18a96ef9d831149df8c70e5df828 (by decide))))))
theorem tFrame_len_21 : (tFrame_21).length = 547 := by
  unfold tFrame_21 tBody_21
  simp [le32, D1Inst.T.Sized.size]
theorem tFrame_sig_21 :
    (tFrame_21)[0]?.getD 0 = 0 ∧ (tFrame_21)[1]?.getD 0 = 181 ∧
    (tFrame_21)[2]?.getD 0 = 2 ∧ (tFrame_21)[3]?.getD 0 = 28 ∧
    (tFrame_21)[56]?.getD 0 = 59 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_21 tBody_21
  have hpre : ([0, 181] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0xd84792804fbff55252b03bb6ce950674e1f0df559b53aa72b892e381094ff1a3b604f4c1277541c7063f472473935f30c3b873c4c61538a679df935113ed0620a69074a3e688fb552e14c240f053b1700c833e66485a5bf4e9e806f7663d58b5011de1e07e97f5530d39d0d2a903ca93b1747763269654127babfd379c5c14c 49]; decide

def tBody_22 : Bytes := ((D1Inst.T.packed 128 0x5ceeb064569264fa5b486467370ad5c623f10a90413af28f1722744a447240cb58400cf751568e7773758da97decfc15030d988751154e7b1b2ae6fd758dcd856d0f650a62b547224c538c7324b924117bbd78c72e5c1f5e6fc944b62ba27eb40ac79e051da33fbc66548940305bb8ea032e791c11f7bfb244b466ef77cdb747).data ++ ((D1Inst.T.packed 128 0x12e70f64544ed1031722a1973d5a5f3e2f6cc38f69ce1ece50fdba16478628473ccf89ae067161356ba60ff04240810f0a5a9437406563981739298b4ac70b29754ce05f779e28601e0f9fcb0edeb074020b456f5680c178591f232c0b5f556c2818d78c5cf3a5c2701d32e9369765440215fdce62294281656d85741dffe8f8).data ++ ((D1Inst.T.packed 128 0x64cd1b8311e0ac920056754079a9a472d2391b67cb7c79b48859d826d804eff561cd0d73b2e583b6d1374100ca5e3f641297b202bc1a73c12075715502d44e5531dbdac1e14381e1a97d2e7321b68a82c8773b1494206ea6df472e7645bb724374e02d96d57b13333982d3e134b44421142d1513ec7a3854b1208463d1d6149).data ++ ((D1Inst.T.packed 128 0x2af69945060c8c605c4018c55332a94a3dad1cd30ec7efb879c2a874094670b001b7db564b39933669cf6ec15fe6bea5594d90323098cde50181fe9603dd86240913a04b05cbe3ff5a0223037d3d886b638392c7458d43186b0075cb4459501b0258eddb46af165d4696c19d4e3440073dc377c530e763956221dd8640cd97ea).data ++ (D1Inst.T.packed 28 0x45c31f73fcb680f4e6317d14f1a395159f23df63ebe5b1743ba8635).data))))
def tFrame_22 : Bytes := [0, 182] ++ ([2] ++ le32 540) ++ tBody_22
theorem tPieces_22 : Sequential.pieces tProof transferClaims 22 540 = tBody_22 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 22 540 = slice x 2915 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_22
  refine (((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_right_eq _ _ 2915 540 995 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 995 540 29 511 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 995 29 483 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 483 29 227 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 227 29 99 (by decide) (by decide)).trans (slice_packed 128 0x51da33fbc66548940305bb8ea032e791c11f7bfb244b466ef77cdb7470000021c0245d035765775a9db55655e29168f18a96ef9d831149df8c70e5df8282d33308746c0829b4d8f76a1664a8fdf60d42b0c0c3634fc6879961d7a83e3d569182b6d50eb7f52031a1b91733297b9113b7fa42c8ceacc0ebf88f47da6118801d0 99 29 0x51da33fbc66548940305bb8ea032e791c11f7bfb244b466ef77cdb747 (by decide) rfl)))) ((slice_cat_left _ _ 0 511 (by decide)).trans ((slice_cat_split_eq _ _ 0 511 256 255 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x8c5cf3a5c2701d32e9369765440215fdce62294281656d85741dffe8f85ceeb064569264fa5b486467370ad5c623f10a90413af28f1722744a447240cb58400cf751568e7773758da97decfc15030d988751154e7b1b2ae6fd758dcd856d0f650a62b547224c538c7324b924117bbd78c72e5c1f5e6fc944b62ba27eb40ac79e 0 128 0x8c5cf3a5c2701d32e9369765440215fdce62294281656d85741dffe8f85ceeb064569264fa5b486467370ad5c623f10a90413af28f1722744a447240cb58400cf751568e7773758da97decfc15030d988751154e7b1b2ae6fd758dcd856d0f650a62b547224c538c7324b924117bbd78c72e5c1f5e6fc944b62ba27eb40ac79e (by decide) rfl) (slice_packed 128 0xd96d57b13333982d3e134b44421142d1513ec7a3854b1208463d1d614912e70f64544ed1031722a1973d5a5f3e2f6cc38f69ce1ece50fdba16478628473ccf89ae067161356ba60ff04240810f0a5a9437406563981739298b4ac70b29754ce05f779e28601e0f9fcb0edeb074020b456f5680c178591f232c0b5f556c2818d7 0 128 0xd96d57b13333982d3e134b44421142d1513ec7a3854b1208463d1d614912e70f64544ed1031722a1973d5a5f3e2f6cc38f69ce1ece50fdba16478628473ccf89ae067161356ba60ff04240810f0a5a9437406563981739298b4ac70b29754ce05f779e28601e0f9fcb0edeb074020b456f5680c178591f232c0b5f556c2818d7 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 255 128 127 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xdb46af165d4696c19d4e3440073dc377c530e763956221dd8640cd97ea064cd1b8311e0ac920056754079a9a472d2391b67cb7c79b48859d826d804eff561cd0d73b2e583b6d1374100ca5e3f641297b202bc1a73c12075715502d44e5531dbdac1e14381e1a97d2e7321b68a82c8773b1494206ea6df472e7645bb724374e02 0 128 0xdb46af165d4696c19d4e3440073dc377c530e763956221dd8640cd97ea064cd1b8311e0ac920056754079a9a472d2391b67cb7c79b48859d826d804eff561cd0d73b2e583b6d1374100ca5e3f641297b202bc1a73c12075715502d44e5531dbdac1e14381e1a97d2e7321b68a82c8773b1494206ea6df472e7645bb724374e02 (by decide) rfl) (slice_packed 128 0x2045c31f73fcb680f4e6317d14f1a395159f23df63ebe5b1743ba86352af69945060c8c605c4018c55332a94a3dad1cd30ec7efb879c2a874094670b001b7db564b39933669cf6ec15fe6bea5594d90323098cde50181fe9603dd86240913a04b05cbe3ff5a0223037d3d886b638392c7458d43186b0075cb4459501b0258ed 0 127 0x45c31f73fcb680f4e6317d14f1a395159f23df63ebe5b1743ba86352af69945060c8c605c4018c55332a94a3dad1cd30ec7efb879c2a874094670b001b7db564b39933669cf6ec15fe6bea5594d90323098cde50181fe9603dd86240913a04b05cbe3ff5a0223037d3d886b638392c7458d43186b0075cb4459501b0258ed (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 99) (n := 29) (k := 128) (x := 0x8c5cf3a5c2701d32e9369765440215fdce62294281656d85741dffe8f85ceeb064569264fa5b486467370ad5c623f10a90413af28f1722744a447240cb58400cf751568e7773758da97decfc15030d988751154e7b1b2ae6fd758dcd856d0f650a62b547224c538c7324b924117bbd78c72e5c1f5e6fc944b62ba27eb40ac79e) (lo := 0x5ceeb064569264fa5b486467370ad5c623f10a90413af28f1722744a447240cb58400cf751568e7773758da97decfc15030d988751154e7b1b2ae6fd758dcd856d0f650a62b547224c538c7324b924117bbd78c72e5c1f5e6fc944b62ba27eb40ac79e) (hi := 0x8c5cf3a5c2701d32e9369765440215fdce62294281656d85741dffe8f8) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0x51da33fbc66548940305bb8ea032e791c11f7bfb244b466ef77cdb747) (y := 0x5ceeb064569264fa5b486467370ad5c623f10a90413af28f1722744a447240cb58400cf751568e7773758da97decfc15030d988751154e7b1b2ae6fd758dcd856d0f650a62b547224c538c7324b924117bbd78c72e5c1f5e6fc944b62ba27eb40ac79e) (z := 0x5ceeb064569264fa5b486467370ad5c623f10a90413af28f1722744a447240cb58400cf751568e7773758da97decfc15030d988751154e7b1b2ae6fd758dcd856d0f650a62b547224c538c7324b924117bbd78c72e5c1f5e6fc944b62ba27eb40ac79e051da33fbc66548940305bb8ea032e791c11f7bfb244b466ef77cdb747) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 99) (n := 29) (k := 128) (x := 0xd96d57b13333982d3e134b44421142d1513ec7a3854b1208463d1d614912e70f64544ed1031722a1973d5a5f3e2f6cc38f69ce1ece50fdba16478628473ccf89ae067161356ba60ff04240810f0a5a9437406563981739298b4ac70b29754ce05f779e28601e0f9fcb0edeb074020b456f5680c178591f232c0b5f556c2818d7) (lo := 0x12e70f64544ed1031722a1973d5a5f3e2f6cc38f69ce1ece50fdba16478628473ccf89ae067161356ba60ff04240810f0a5a9437406563981739298b4ac70b29754ce05f779e28601e0f9fcb0edeb074020b456f5680c178591f232c0b5f556c2818d7) (hi := 0xd96d57b13333982d3e134b44421142d1513ec7a3854b1208463d1d6149) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0x8c5cf3a5c2701d32e9369765440215fdce62294281656d85741dffe8f8) (y := 0x12e70f64544ed1031722a1973d5a5f3e2f6cc38f69ce1ece50fdba16478628473ccf89ae067161356ba60ff04240810f0a5a9437406563981739298b4ac70b29754ce05f779e28601e0f9fcb0edeb074020b456f5680c178591f232c0b5f556c2818d7) (z := 0x12e70f64544ed1031722a1973d5a5f3e2f6cc38f69ce1ece50fdba16478628473ccf89ae067161356ba60ff04240810f0a5a9437406563981739298b4ac70b29754ce05f779e28601e0f9fcb0edeb074020b456f5680c178591f232c0b5f556c2818d78c5cf3a5c2701d32e9369765440215fdce62294281656d85741dffe8f8) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 99) (n := 29) (k := 128) (x := 0xdb46af165d4696c19d4e3440073dc377c530e763956221dd8640cd97ea064cd1b8311e0ac920056754079a9a472d2391b67cb7c79b48859d826d804eff561cd0d73b2e583b6d1374100ca5e3f641297b202bc1a73c12075715502d44e5531dbdac1e14381e1a97d2e7321b68a82c8773b1494206ea6df472e7645bb724374e02) (lo := 0x64cd1b8311e0ac920056754079a9a472d2391b67cb7c79b48859d826d804eff561cd0d73b2e583b6d1374100ca5e3f641297b202bc1a73c12075715502d44e5531dbdac1e14381e1a97d2e7321b68a82c8773b1494206ea6df472e7645bb724374e02) (hi := 0xdb46af165d4696c19d4e3440073dc377c530e763956221dd8640cd97ea) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0xd96d57b13333982d3e134b44421142d1513ec7a3854b1208463d1d6149) (y := 0x64cd1b8311e0ac920056754079a9a472d2391b67cb7c79b48859d826d804eff561cd0d73b2e583b6d1374100ca5e3f641297b202bc1a73c12075715502d44e5531dbdac1e14381e1a97d2e7321b68a82c8773b1494206ea6df472e7645bb724374e02) (z := 0x64cd1b8311e0ac920056754079a9a472d2391b67cb7c79b48859d826d804eff561cd0d73b2e583b6d1374100ca5e3f641297b202bc1a73c12075715502d44e5531dbdac1e14381e1a97d2e7321b68a82c8773b1494206ea6df472e7645bb724374e02d96d57b13333982d3e134b44421142d1513ec7a3854b1208463d1d6149) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 99) (n := 28) (k := 127) (x := 0x45c31f73fcb680f4e6317d14f1a395159f23df63ebe5b1743ba86352af69945060c8c605c4018c55332a94a3dad1cd30ec7efb879c2a874094670b001b7db564b39933669cf6ec15fe6bea5594d90323098cde50181fe9603dd86240913a04b05cbe3ff5a0223037d3d886b638392c7458d43186b0075cb4459501b0258ed) (lo := 0x2af69945060c8c605c4018c55332a94a3dad1cd30ec7efb879c2a874094670b001b7db564b39933669cf6ec15fe6bea5594d90323098cde50181fe9603dd86240913a04b05cbe3ff5a0223037d3d886b638392c7458d43186b0075cb4459501b0258ed) (hi := 0x45c31f73fcb680f4e6317d14f1a395159f23df63ebe5b1743ba8635) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0xdb46af165d4696c19d4e3440073dc377c530e763956221dd8640cd97ea) (y := 0x2af69945060c8c605c4018c55332a94a3dad1cd30ec7efb879c2a874094670b001b7db564b39933669cf6ec15fe6bea5594d90323098cde50181fe9603dd86240913a04b05cbe3ff5a0223037d3d886b638392c7458d43186b0075cb4459501b0258ed) (z := 0x2af69945060c8c605c4018c55332a94a3dad1cd30ec7efb879c2a874094670b001b7db564b39933669cf6ec15fe6bea5594d90323098cde50181fe9603dd86240913a04b05cbe3ff5a0223037d3d886b638392c7458d43186b0075cb4459501b0258eddb46af165d4696c19d4e3440073dc377c530e763956221dd8640cd97ea) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_22 : frameBytes tProof transferClaims 22 = some tFrame_22 := by
  refine frameBytes_of_parts tProof transferClaims tBody_22 22 540 [2] (by decide) tPieces_22 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 22 = 2910 by decide]
    have h1 : slice tProof 2910 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_right_eq _ _ 2910 5 990 (by decide) (by decide)).trans ((slice_cat_left _ _ 990 5 (by decide)).trans ((slice_cat_right_eq _ _ 990 5 478 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 478 5 222 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 222 5 94 (by decide) (by decide)).trans (slice_packed 128 0x51da33fbc66548940305bb8ea032e791c11f7bfb244b466ef77cdb7470000021c0245d035765775a9db55655e29168f18a96ef9d831149df8c70e5df8282d33308746c0829b4d8f76a1664a8fdf60d42b0c0c3634fc6879961d7a83e3d569182b6d50eb7f52031a1b91733297b9113b7fa42c8ceacc0ebf88f47da6118801d0 94 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_22; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_22; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x5ceeb064569264fa5b486467370ad5c623f10a90413af28f1722744a447240cb58400cf751568e7773758da97decfc15030d988751154e7b1b2ae6fd758dcd856d0f650a62b547224c538c7324b924117bbd78c72e5c1f5e6fc944b62ba27eb40ac79e051da33fbc66548940305bb8ea032e791c11f7bfb244b466ef77cdb747 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x12e70f64544ed1031722a1973d5a5f3e2f6cc38f69ce1ece50fdba16478628473ccf89ae067161356ba60ff04240810f0a5a9437406563981739298b4ac70b29754ce05f779e28601e0f9fcb0edeb074020b456f5680c178591f232c0b5f556c2818d78c5cf3a5c2701d32e9369765440215fdce62294281656d85741dffe8f8 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x64cd1b8311e0ac920056754079a9a472d2391b67cb7c79b48859d826d804eff561cd0d73b2e583b6d1374100ca5e3f641297b202bc1a73c12075715502d44e5531dbdac1e14381e1a97d2e7321b68a82c8773b1494206ea6df472e7645bb724374e02d96d57b13333982d3e134b44421142d1513ec7a3854b1208463d1d6149 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x2af69945060c8c605c4018c55332a94a3dad1cd30ec7efb879c2a874094670b001b7db564b39933669cf6ec15fe6bea5594d90323098cde50181fe9603dd86240913a04b05cbe3ff5a0223037d3d886b638392c7458d43186b0075cb4459501b0258eddb46af165d4696c19d4e3440073dc377c530e763956221dd8640cd97ea (by decide)) (wordsOK_packed 7 0x45c31f73fcb680f4e6317d14f1a395159f23df63ebe5b1743ba8635 (by decide))))))
theorem tFrame_len_22 : (tFrame_22).length = 547 := by
  unfold tFrame_22 tBody_22
  simp [le32, D1Inst.T.Sized.size]
theorem tFrame_sig_22 :
    (tFrame_22)[0]?.getD 0 = 0 ∧ (tFrame_22)[1]?.getD 0 = 182 ∧
    (tFrame_22)[2]?.getD 0 = 2 ∧ (tFrame_22)[3]?.getD 0 = 28 ∧
    (tFrame_22)[56]?.getD 0 = 36 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_22 tBody_22
  have hpre : ([0, 182] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x5ceeb064569264fa5b486467370ad5c623f10a90413af28f1722744a447240cb58400cf751568e7773758da97decfc15030d988751154e7b1b2ae6fd758dcd856d0f650a62b547224c538c7324b924117bbd78c72e5c1f5e6fc944b62ba27eb40ac79e051da33fbc66548940305bb8ea032e791c11f7bfb244b466ef77cdb747 49]; decide

def tBody_23 : Bytes := ((D1Inst.T.packed 128 0x78379aad7dce4abe5ca1bd276966dbbf29ed4f50375476be355e4996683f3a3943c01c243770acc651f5891a0864d12320ee6eee272e21145cec0b3e67f3fb72645b701c717afffb1fbc229f70773a7720aa9ff452cde1275059cc8f5b415d8d2624889a00a295654d0b05f862c1aa097b548e6744cdbe1371f32a9c62186f8c).data ++ ((D1Inst.T.packed 128 0x5aa0e9b9201b262e08e5a08b28237f65418f7f4e651c721348927bb9748c4a37018deeca6639f4187d18c99a27886b4d695f08317ba1181f52cf768f19882135425336336441f25f4a6b745f5f63ccec2b8602813feba2261eb55b9875c2e70b0b341c576e7773f70893ed6141b06fcf5986dfda3c387f010c683a5d50380ae3).data ++ ((D1Inst.T.packed 128 0x2ab1a7ac1eed972e75213f9a1359cc9d590b5ba83d610c4e4561687d116ee84e24ae2139520e238340fedbb25edd90a549a706cd0629bcf11c92b5321b392658749573754ca97c0000f9afba019d71d85710a4410ff9841c215de1092074fc792048b9363264ff3c1e6983ee79d77e4b3d73ce4505a8377e41e56f353d258acc).data ++ ((D1Inst.T.packed 128 0x5afa63c507918af149062fbd18e33c6e2af201c9114294eb59bc3ae31c58fcc16a6427f22f710d3011e429f66fe2e6f87d5b30270eeb075534fbab664b63a6df334ec65363369417379e3bd314d2aab20078a0a934a251003d6496c81206a1c871c711f0104902e84a400d2b4b30fb540a5a583261c4bbc62e7c03636a15f1f5).data ++ (D1Inst.T.packed 28 0x25d30a4e7bc91b173acd68ae02e677dc02cf538005aa4f09175941b5).data))))
def tFrame_23 : Bytes := [0, 183] ++ ([2] ++ le32 540) ++ tBody_23
theorem tPieces_23 : Sequential.pieces tProof transferClaims 23 540 = tBody_23 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 23 540 = slice x 3460 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_23
  refine (((slice_cat_left _ _ 3460 540 (by decide)).trans ((slice_cat_left _ _ 3460 540 (by decide)).trans ((slice_cat_left _ _ 3460 540 (by decide)).trans ((slice_cat_split_eq _ _ 3460 540 508 32 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 3460 508 1540 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 1540 508 516 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 516 508 4 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 4 508 252 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 4 252 124 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x7dce4abe5ca1bd276966dbbf29ed4f50375476be355e4996683f3a3943c01c243770acc651f5891a0864d12320ee6eee272e21145cec0b3e67f3fb72645b701c717afffb1fbc229f70773a7720aa9ff452cde1275059cc8f5b415d8d2624889a00a295654d0b05f862c1aa097b548e6744cdbe1371f32a9c62186f8c0000021c 4 124 0x7dce4abe5ca1bd276966dbbf29ed4f50375476be355e4996683f3a3943c01c243770acc651f5891a0864d12320ee6eee272e21145cec0b3e67f3fb72645b701c717afffb1fbc229f70773a7720aa9ff452cde1275059cc8f5b415d8d2624889a00a295654d0b05f862c1aa097b548e6744cdbe1371f32a9c62186f8c (by decide) rfl) (slice_packed 128 0x201b262e08e5a08b28237f65418f7f4e651c721348927bb9748c4a37018deeca6639f4187d18c99a27886b4d695f08317ba1181f52cf768f19882135425336336441f25f4a6b745f5f63ccec2b8602813feba2261eb55b9875c2e70b0b341c576e7773f70893ed6141b06fcf5986dfda3c387f010c683a5d50380ae378379aad 0 128 0x201b262e08e5a08b28237f65418f7f4e651c721348927bb9748c4a37018deeca6639f4187d18c99a27886b4d695f08317ba1181f52cf768f19882135425336336441f25f4a6b745f5f63ccec2b8602813feba2261eb55b9875c2e70b0b341c576e7773f70893ed6141b06fcf5986dfda3c387f010c683a5d50380ae378379aad (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x1eed972e75213f9a1359cc9d590b5ba83d610c4e4561687d116ee84e24ae2139520e238340fedbb25edd90a549a706cd0629bcf11c92b5321b392658749573754ca97c0000f9afba019d71d85710a4410ff9841c215de1092074fc792048b9363264ff3c1e6983ee79d77e4b3d73ce4505a8377e41e56f353d258acc5aa0e9b9 0 128 0x1eed972e75213f9a1359cc9d590b5ba83d610c4e4561687d116ee84e24ae2139520e238340fedbb25edd90a549a706cd0629bcf11c92b5321b392658749573754ca97c0000f9afba019d71d85710a4410ff9841c215de1092074fc792048b9363264ff3c1e6983ee79d77e4b3d73ce4505a8377e41e56f353d258acc5aa0e9b9 (by decide) rfl) (slice_packed 128 0x7918af149062fbd18e33c6e2af201c9114294eb59bc3ae31c58fcc16a6427f22f710d3011e429f66fe2e6f87d5b30270eeb075534fbab664b63a6df334ec65363369417379e3bd314d2aab20078a0a934a251003d6496c81206a1c871c711f0104902e84a400d2b4b30fb540a5a583261c4bbc62e7c03636a15f1f52ab1a7ac 0 128 0x7918af149062fbd18e33c6e2af201c9114294eb59bc3ae31c58fcc16a6427f22f710d3011e429f66fe2e6f87d5b30270eeb075534fbab664b63a6df334ec65363369417379e3bd314d2aab20078a0a934a251003d6496c81206a1c871c711f0104902e84a400d2b4b30fb540a5a583261c4bbc62e7c03636a15f1f52ab1a7ac (by decide) rfl)))))))) ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans (slice_packed 128 0x6de62c6fec33c95be56a6534db7c2823e8e2b4314661122a9fe5f75fc293587e15e08c16b69b9b59b0c96253956fc05298452a01b605287f4a15a43d97cf55176119733629278737e06e6e63d2d2734aa727f9793ebc0560597fe60000021c0225d30a4e7bc91b173acd68ae02e677dc02cf538005aa4f09175941b55afa63c5 0 32 0x25d30a4e7bc91b173acd68ae02e677dc02cf538005aa4f09175941b55afa63c5 (by decide) rfl)))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 4) (n := 124) (k := 128) (x := 0x201b262e08e5a08b28237f65418f7f4e651c721348927bb9748c4a37018deeca6639f4187d18c99a27886b4d695f08317ba1181f52cf768f19882135425336336441f25f4a6b745f5f63ccec2b8602813feba2261eb55b9875c2e70b0b341c576e7773f70893ed6141b06fcf5986dfda3c387f010c683a5d50380ae378379aad) (lo := 0x78379aad) (hi := 0x201b262e08e5a08b28237f65418f7f4e651c721348927bb9748c4a37018deeca6639f4187d18c99a27886b4d695f08317ba1181f52cf768f19882135425336336441f25f4a6b745f5f63ccec2b8602813feba2261eb55b9875c2e70b0b341c576e7773f70893ed6141b06fcf5986dfda3c387f010c683a5d50380ae3) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x7dce4abe5ca1bd276966dbbf29ed4f50375476be355e4996683f3a3943c01c243770acc651f5891a0864d12320ee6eee272e21145cec0b3e67f3fb72645b701c717afffb1fbc229f70773a7720aa9ff452cde1275059cc8f5b415d8d2624889a00a295654d0b05f862c1aa097b548e6744cdbe1371f32a9c62186f8c) (y := 0x78379aad) (z := 0x78379aad7dce4abe5ca1bd276966dbbf29ed4f50375476be355e4996683f3a3943c01c243770acc651f5891a0864d12320ee6eee272e21145cec0b3e67f3fb72645b701c717afffb1fbc229f70773a7720aa9ff452cde1275059cc8f5b415d8d2624889a00a295654d0b05f862c1aa097b548e6744cdbe1371f32a9c62186f8c) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 4) (n := 124) (k := 128) (x := 0x1eed972e75213f9a1359cc9d590b5ba83d610c4e4561687d116ee84e24ae2139520e238340fedbb25edd90a549a706cd0629bcf11c92b5321b392658749573754ca97c0000f9afba019d71d85710a4410ff9841c215de1092074fc792048b9363264ff3c1e6983ee79d77e4b3d73ce4505a8377e41e56f353d258acc5aa0e9b9) (lo := 0x5aa0e9b9) (hi := 0x1eed972e75213f9a1359cc9d590b5ba83d610c4e4561687d116ee84e24ae2139520e238340fedbb25edd90a549a706cd0629bcf11c92b5321b392658749573754ca97c0000f9afba019d71d85710a4410ff9841c215de1092074fc792048b9363264ff3c1e6983ee79d77e4b3d73ce4505a8377e41e56f353d258acc) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x201b262e08e5a08b28237f65418f7f4e651c721348927bb9748c4a37018deeca6639f4187d18c99a27886b4d695f08317ba1181f52cf768f19882135425336336441f25f4a6b745f5f63ccec2b8602813feba2261eb55b9875c2e70b0b341c576e7773f70893ed6141b06fcf5986dfda3c387f010c683a5d50380ae3) (y := 0x5aa0e9b9) (z := 0x5aa0e9b9201b262e08e5a08b28237f65418f7f4e651c721348927bb9748c4a37018deeca6639f4187d18c99a27886b4d695f08317ba1181f52cf768f19882135425336336441f25f4a6b745f5f63ccec2b8602813feba2261eb55b9875c2e70b0b341c576e7773f70893ed6141b06fcf5986dfda3c387f010c683a5d50380ae3) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 4) (n := 124) (k := 128) (x := 0x7918af149062fbd18e33c6e2af201c9114294eb59bc3ae31c58fcc16a6427f22f710d3011e429f66fe2e6f87d5b30270eeb075534fbab664b63a6df334ec65363369417379e3bd314d2aab20078a0a934a251003d6496c81206a1c871c711f0104902e84a400d2b4b30fb540a5a583261c4bbc62e7c03636a15f1f52ab1a7ac) (lo := 0x2ab1a7ac) (hi := 0x7918af149062fbd18e33c6e2af201c9114294eb59bc3ae31c58fcc16a6427f22f710d3011e429f66fe2e6f87d5b30270eeb075534fbab664b63a6df334ec65363369417379e3bd314d2aab20078a0a934a251003d6496c81206a1c871c711f0104902e84a400d2b4b30fb540a5a583261c4bbc62e7c03636a15f1f5) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x1eed972e75213f9a1359cc9d590b5ba83d610c4e4561687d116ee84e24ae2139520e238340fedbb25edd90a549a706cd0629bcf11c92b5321b392658749573754ca97c0000f9afba019d71d85710a4410ff9841c215de1092074fc792048b9363264ff3c1e6983ee79d77e4b3d73ce4505a8377e41e56f353d258acc) (y := 0x2ab1a7ac) (z := 0x2ab1a7ac1eed972e75213f9a1359cc9d590b5ba83d610c4e4561687d116ee84e24ae2139520e238340fedbb25edd90a549a706cd0629bcf11c92b5321b392658749573754ca97c0000f9afba019d71d85710a4410ff9841c215de1092074fc792048b9363264ff3c1e6983ee79d77e4b3d73ce4505a8377e41e56f353d258acc) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 4) (n := 28) (k := 32) (x := 0x25d30a4e7bc91b173acd68ae02e677dc02cf538005aa4f09175941b55afa63c5) (lo := 0x5afa63c5) (hi := 0x25d30a4e7bc91b173acd68ae02e677dc02cf538005aa4f09175941b5) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x7918af149062fbd18e33c6e2af201c9114294eb59bc3ae31c58fcc16a6427f22f710d3011e429f66fe2e6f87d5b30270eeb075534fbab664b63a6df334ec65363369417379e3bd314d2aab20078a0a934a251003d6496c81206a1c871c711f0104902e84a400d2b4b30fb540a5a583261c4bbc62e7c03636a15f1f5) (y := 0x5afa63c5) (z := 0x5afa63c507918af149062fbd18e33c6e2af201c9114294eb59bc3ae31c58fcc16a6427f22f710d3011e429f66fe2e6f87d5b30270eeb075534fbab664b63a6df334ec65363369417379e3bd314d2aab20078a0a934a251003d6496c81206a1c871c711f0104902e84a400d2b4b30fb540a5a583261c4bbc62e7c03636a15f1f5) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_23 : frameBytes tProof transferClaims 23 = some tFrame_23 := by
  refine frameBytes_of_parts tProof transferClaims tBody_23 23 540 [2] (by decide) tPieces_23 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 23 = 3455 by decide]
    have h1 : slice tProof 3455 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_right_eq _ _ 3455 5 1535 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 1535 5 511 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 511 5 1 4 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 511 1 255 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 255 1 127 (by decide) (by decide)).trans (slice_packed 128 0x2045c31f73fcb680f4e6317d14f1a395159f23df63ebe5b1743ba86352af69945060c8c605c4018c55332a94a3dad1cd30ec7efb879c2a874094670b001b7db564b39933669cf6ec15fe6bea5594d90323098cde50181fe9603dd86240913a04b05cbe3ff5a0223037d3d886b638392c7458d43186b0075cb4459501b0258ed 127 1 0x2 (by decide) rfl))) ((slice_cat_left _ _ 0 4 (by decide)).trans ((slice_cat_left _ _ 0 4 (by decide)).trans (slice_packed 128 0x7dce4abe5ca1bd276966dbbf29ed4f50375476be355e4996683f3a3943c01c243770acc651f5891a0864d12320ee6eee272e21145cec0b3e67f3fb72645b701c717afffb1fbc229f70773a7720aa9ff452cde1275059cc8f5b415d8d2624889a00a295654d0b05f862c1aa097b548e6744cdbe1371f32a9c62186f8c0000021c 0 4 0x21c (by decide) rfl)))))))))))).trans ?_
      refine (packed_append_k (m := 1) (n := 4) (k := 5) (x := 0x2) (y := 0x21c) (z := 0x21c02) rfl rfl).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_23; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_23; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x78379aad7dce4abe5ca1bd276966dbbf29ed4f50375476be355e4996683f3a3943c01c243770acc651f5891a0864d12320ee6eee272e21145cec0b3e67f3fb72645b701c717afffb1fbc229f70773a7720aa9ff452cde1275059cc8f5b415d8d2624889a00a295654d0b05f862c1aa097b548e6744cdbe1371f32a9c62186f8c (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x5aa0e9b9201b262e08e5a08b28237f65418f7f4e651c721348927bb9748c4a37018deeca6639f4187d18c99a27886b4d695f08317ba1181f52cf768f19882135425336336441f25f4a6b745f5f63ccec2b8602813feba2261eb55b9875c2e70b0b341c576e7773f70893ed6141b06fcf5986dfda3c387f010c683a5d50380ae3 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x2ab1a7ac1eed972e75213f9a1359cc9d590b5ba83d610c4e4561687d116ee84e24ae2139520e238340fedbb25edd90a549a706cd0629bcf11c92b5321b392658749573754ca97c0000f9afba019d71d85710a4410ff9841c215de1092074fc792048b9363264ff3c1e6983ee79d77e4b3d73ce4505a8377e41e56f353d258acc (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x5afa63c507918af149062fbd18e33c6e2af201c9114294eb59bc3ae31c58fcc16a6427f22f710d3011e429f66fe2e6f87d5b30270eeb075534fbab664b63a6df334ec65363369417379e3bd314d2aab20078a0a934a251003d6496c81206a1c871c711f0104902e84a400d2b4b30fb540a5a583261c4bbc62e7c03636a15f1f5 (by decide)) (wordsOK_packed 7 0x25d30a4e7bc91b173acd68ae02e677dc02cf538005aa4f09175941b5 (by decide))))))
theorem tFrame_len_23 : (tFrame_23).length = 547 := by
  unfold tFrame_23 tBody_23
  simp [le32, D1Inst.T.Sized.size]
theorem tFrame_sig_23 :
    (tFrame_23)[0]?.getD 0 = 0 ∧ (tFrame_23)[1]?.getD 0 = 183 ∧
    (tFrame_23)[2]?.getD 0 = 2 ∧ (tFrame_23)[3]?.getD 0 = 28 ∧
    (tFrame_23)[56]?.getD 0 = 58 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_23 tBody_23
  have hpre : ([0, 183] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x78379aad7dce4abe5ca1bd276966dbbf29ed4f50375476be355e4996683f3a3943c01c243770acc651f5891a0864d12320ee6eee272e21145cec0b3e67f3fb72645b701c717afffb1fbc229f70773a7720aa9ff452cde1275059cc8f5b415d8d2624889a00a295654d0b05f862c1aa097b548e6744cdbe1371f32a9c62186f8c 49]; decide

def tBody_24 : Bytes := ((D1Inst.T.packed 128 0x340ca227271b4104250bdb774984d63644045bd84c0bb5c60786abdb0498e0217fb5887a7b6de62c6fec33c95be56a6534db7c2823e8e2b4314661122a9fe5f75fc293587e15e08c16b69b9b59b0c96253956fc05298452a01b605287f4a15a43d97cf55176119733629278737e06e6e63d2d2734aa727f9793ebc0560597fe6).data ++ ((D1Inst.T.packed 128 0x649eea8e4c3a91793d9d972a4da1ea41453823063c2a7be24112843a16b812f52cf49dcf142a20e6148584a2173992635da1f71c4c65aba61d0ad6ef2168d0fe159d631867581421314325a55337a9344900440072e476244a59695218d4e5bd2952bf8b6a5dd07a58fc5b2b0e897e14093d613263762c25487746456c4616d3).data ++ ((D1Inst.T.packed 128 0x7af5cbd454669eca70b42d9a7f0a406a20e0137071f20dd63427f4e55e38fc7a64afa71070abc9dd1971723f1748f123438838176ad8f80e2b235b6307c42760417d2e5f5d982ee577380a067aa11b1225b84be9673f324d4cccbbed56b12dcf4186fb2a6cd65223238672da7eb8b0ce7f0964dc4d35d44936af2e8713745286).data ++ ((D1Inst.T.packed 128 0x29418c85fdef9e51f754de963f00cb7398aa98a34849ecc5f8db5710904bd6d664ceaeb0399478f2385fc905c4c33bd5f78e501496b31bf4acdba2e306d58ec07ce2a074582ace16aee05892fd79d4e6fe0fca34a772fb577bcc5177ae0529c783694365aa2919515a42dad1b1cbef636b6f96e7bd4f3124e180bdf249ea85a).data ++ (D1Inst.T.packed 28 0x28de04ef7949b15877589dc863d20e002acabff9290079b83f4f0e5a).data))))
def tFrame_24 : Bytes := [0, 184] ++ ([2] ++ le32 540) ++ tBody_24
theorem tPieces_24 : Sequential.pieces tProof transferClaims 24 540 = tBody_24 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 24 540 = slice x 4005 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_24
  refine (((slice_cat_left _ _ 4005 540 (by decide)).trans ((slice_cat_left _ _ 4005 540 (by decide)).trans ((slice_cat_left _ _ 4005 540 (by decide)).trans ((slice_cat_right_eq _ _ 4005 540 37 (by decide) (by decide)).trans ((slice_cat_left _ _ 37 540 (by decide)).trans ((slice_cat_left _ _ 37 540 (by decide)).trans ((slice_cat_split_eq _ _ 37 540 475 65 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 37 475 219 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 37 219 91 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x6de62c6fec33c95be56a6534db7c2823e8e2b4314661122a9fe5f75fc293587e15e08c16b69b9b59b0c96253956fc05298452a01b605287f4a15a43d97cf55176119733629278737e06e6e63d2d2734aa727f9793ebc0560597fe60000021c0225d30a4e7bc91b173acd68ae02e677dc02cf538005aa4f09175941b55afa63c5 37 91 0x6de62c6fec33c95be56a6534db7c2823e8e2b4314661122a9fe5f75fc293587e15e08c16b69b9b59b0c96253956fc05298452a01b605287f4a15a43d97cf55176119733629278737e06e6e63d2d2734aa727f9793ebc0560597fe6 (by decide) rfl) (slice_packed 128 0x2a20e6148584a2173992635da1f71c4c65aba61d0ad6ef2168d0fe159d631867581421314325a55337a9344900440072e476244a59695218d4e5bd2952bf8b6a5dd07a58fc5b2b0e897e14093d613263762c25487746456c4616d3340ca227271b4104250bdb774984d63644045bd84c0bb5c60786abdb0498e0217fb5887a7b 0 128 0x2a20e6148584a2173992635da1f71c4c65aba61d0ad6ef2168d0fe159d631867581421314325a55337a9344900440072e476244a59695218d4e5bd2952bf8b6a5dd07a58fc5b2b0e897e14093d613263762c25487746456c4616d3340ca227271b4104250bdb774984d63644045bd84c0bb5c60786abdb0498e0217fb5887a7b (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xabc9dd1971723f1748f123438838176ad8f80e2b235b6307c42760417d2e5f5d982ee577380a067aa11b1225b84be9673f324d4cccbbed56b12dcf4186fb2a6cd65223238672da7eb8b0ce7f0964dc4d35d44936af2e8713745286649eea8e4c3a91793d9d972a4da1ea41453823063c2a7be24112843a16b812f52cf49dcf14 0 128 0xabc9dd1971723f1748f123438838176ad8f80e2b235b6307c42760417d2e5f5d982ee577380a067aa11b1225b84be9673f324d4cccbbed56b12dcf4186fb2a6cd65223238672da7eb8b0ce7f0964dc4d35d44936af2e8713745286649eea8e4c3a91793d9d972a4da1ea41453823063c2a7be24112843a16b812f52cf49dcf14 (by decide) rfl) (slice_packed 128 0x99478f2385fc905c4c33bd5f78e501496b31bf4acdba2e306d58ec07ce2a074582ace16aee05892fd79d4e6fe0fca34a772fb577bcc5177ae0529c783694365aa2919515a42dad1b1cbef636b6f96e7bd4f3124e180bdf249ea85a7af5cbd454669eca70b42d9a7f0a406a20e0137071f20dd63427f4e55e38fc7a64afa71070 0 128 0x99478f2385fc905c4c33bd5f78e501496b31bf4acdba2e306d58ec07ce2a074582ace16aee05892fd79d4e6fe0fca34a772fb577bcc5177ae0529c783694365aa2919515a42dad1b1cbef636b6f96e7bd4f3124e180bdf249ea85a7af5cbd454669eca70b42d9a7f0a406a20e0137071f20dd63427f4e55e38fc7a64afa71070 (by decide) rfl))))) ((slice_cat_left _ _ 0 65 (by decide)).trans ((slice_cat_left _ _ 0 65 (by decide)).trans (slice_packed 128 0xae532d5eab307a4fef1a6c26e6d73a3dc1764ac92a647472ea4d191315630520046f29a159422b9b29eb5aeac4d93b1887a678fbfbba4027fbb30000021c0228de04ef7949b15877589dc863d20e002acabff9290079b83f4f0e5a029418c85fdef9e51f754de963f00cb7398aa98a34849ecc5f8db5710904bd6d664ceaeb03 0 65 0x28de04ef7949b15877589dc863d20e002acabff9290079b83f4f0e5a029418c85fdef9e51f754de963f00cb7398aa98a34849ecc5f8db5710904bd6d664ceaeb03 (by decide) rfl)))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 37) (n := 91) (k := 128) (x := 0x2a20e6148584a2173992635da1f71c4c65aba61d0ad6ef2168d0fe159d631867581421314325a55337a9344900440072e476244a59695218d4e5bd2952bf8b6a5dd07a58fc5b2b0e897e14093d613263762c25487746456c4616d3340ca227271b4104250bdb774984d63644045bd84c0bb5c60786abdb0498e0217fb5887a7b) (lo := 0x340ca227271b4104250bdb774984d63644045bd84c0bb5c60786abdb0498e0217fb5887a7b) (hi := 0x2a20e6148584a2173992635da1f71c4c65aba61d0ad6ef2168d0fe159d631867581421314325a55337a9344900440072e476244a59695218d4e5bd2952bf8b6a5dd07a58fc5b2b0e897e14093d613263762c25487746456c4616d3) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0x6de62c6fec33c95be56a6534db7c2823e8e2b4314661122a9fe5f75fc293587e15e08c16b69b9b59b0c96253956fc05298452a01b605287f4a15a43d97cf55176119733629278737e06e6e63d2d2734aa727f9793ebc0560597fe6) (y := 0x340ca227271b4104250bdb774984d63644045bd84c0bb5c60786abdb0498e0217fb5887a7b) (z := 0x340ca227271b4104250bdb774984d63644045bd84c0bb5c60786abdb0498e0217fb5887a7b6de62c6fec33c95be56a6534db7c2823e8e2b4314661122a9fe5f75fc293587e15e08c16b69b9b59b0c96253956fc05298452a01b605287f4a15a43d97cf55176119733629278737e06e6e63d2d2734aa727f9793ebc0560597fe6) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 37) (n := 91) (k := 128) (x := 0xabc9dd1971723f1748f123438838176ad8f80e2b235b6307c42760417d2e5f5d982ee577380a067aa11b1225b84be9673f324d4cccbbed56b12dcf4186fb2a6cd65223238672da7eb8b0ce7f0964dc4d35d44936af2e8713745286649eea8e4c3a91793d9d972a4da1ea41453823063c2a7be24112843a16b812f52cf49dcf14) (lo := 0x649eea8e4c3a91793d9d972a4da1ea41453823063c2a7be24112843a16b812f52cf49dcf14) (hi := 0xabc9dd1971723f1748f123438838176ad8f80e2b235b6307c42760417d2e5f5d982ee577380a067aa11b1225b84be9673f324d4cccbbed56b12dcf4186fb2a6cd65223238672da7eb8b0ce7f0964dc4d35d44936af2e8713745286) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0x2a20e6148584a2173992635da1f71c4c65aba61d0ad6ef2168d0fe159d631867581421314325a55337a9344900440072e476244a59695218d4e5bd2952bf8b6a5dd07a58fc5b2b0e897e14093d613263762c25487746456c4616d3) (y := 0x649eea8e4c3a91793d9d972a4da1ea41453823063c2a7be24112843a16b812f52cf49dcf14) (z := 0x649eea8e4c3a91793d9d972a4da1ea41453823063c2a7be24112843a16b812f52cf49dcf142a20e6148584a2173992635da1f71c4c65aba61d0ad6ef2168d0fe159d631867581421314325a55337a9344900440072e476244a59695218d4e5bd2952bf8b6a5dd07a58fc5b2b0e897e14093d613263762c25487746456c4616d3) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 37) (n := 91) (k := 128) (x := 0x99478f2385fc905c4c33bd5f78e501496b31bf4acdba2e306d58ec07ce2a074582ace16aee05892fd79d4e6fe0fca34a772fb577bcc5177ae0529c783694365aa2919515a42dad1b1cbef636b6f96e7bd4f3124e180bdf249ea85a7af5cbd454669eca70b42d9a7f0a406a20e0137071f20dd63427f4e55e38fc7a64afa71070) (lo := 0x7af5cbd454669eca70b42d9a7f0a406a20e0137071f20dd63427f4e55e38fc7a64afa71070) (hi := 0x99478f2385fc905c4c33bd5f78e501496b31bf4acdba2e306d58ec07ce2a074582ace16aee05892fd79d4e6fe0fca34a772fb577bcc5177ae0529c783694365aa2919515a42dad1b1cbef636b6f96e7bd4f3124e180bdf249ea85a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0xabc9dd1971723f1748f123438838176ad8f80e2b235b6307c42760417d2e5f5d982ee577380a067aa11b1225b84be9673f324d4cccbbed56b12dcf4186fb2a6cd65223238672da7eb8b0ce7f0964dc4d35d44936af2e8713745286) (y := 0x7af5cbd454669eca70b42d9a7f0a406a20e0137071f20dd63427f4e55e38fc7a64afa71070) (z := 0x7af5cbd454669eca70b42d9a7f0a406a20e0137071f20dd63427f4e55e38fc7a64afa71070abc9dd1971723f1748f123438838176ad8f80e2b235b6307c42760417d2e5f5d982ee577380a067aa11b1225b84be9673f324d4cccbbed56b12dcf4186fb2a6cd65223238672da7eb8b0ce7f0964dc4d35d44936af2e8713745286) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 37) (n := 28) (k := 65) (x := 0x28de04ef7949b15877589dc863d20e002acabff9290079b83f4f0e5a029418c85fdef9e51f754de963f00cb7398aa98a34849ecc5f8db5710904bd6d664ceaeb03) (lo := 0x29418c85fdef9e51f754de963f00cb7398aa98a34849ecc5f8db5710904bd6d664ceaeb03) (hi := 0x28de04ef7949b15877589dc863d20e002acabff9290079b83f4f0e5a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0x99478f2385fc905c4c33bd5f78e501496b31bf4acdba2e306d58ec07ce2a074582ace16aee05892fd79d4e6fe0fca34a772fb577bcc5177ae0529c783694365aa2919515a42dad1b1cbef636b6f96e7bd4f3124e180bdf249ea85a) (y := 0x29418c85fdef9e51f754de963f00cb7398aa98a34849ecc5f8db5710904bd6d664ceaeb03) (z := 0x29418c85fdef9e51f754de963f00cb7398aa98a34849ecc5f8db5710904bd6d664ceaeb0399478f2385fc905c4c33bd5f78e501496b31bf4acdba2e306d58ec07ce2a074582ace16aee05892fd79d4e6fe0fca34a772fb577bcc5177ae0529c783694365aa2919515a42dad1b1cbef636b6f96e7bd4f3124e180bdf249ea85a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_24 : frameBytes tProof transferClaims 24 = some tFrame_24 := by
  refine frameBytes_of_parts tProof transferClaims tBody_24 24 540 [2] (by decide) tPieces_24 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 24 = 4000 by decide]
    have h1 : slice tProof 4000 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 4000 5 (by decide)).trans ((slice_cat_left _ _ 4000 5 (by decide)).trans ((slice_cat_left _ _ 4000 5 (by decide)).trans ((slice_cat_right_eq _ _ 4000 5 32 (by decide) (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans (slice_packed 128 0x6de62c6fec33c95be56a6534db7c2823e8e2b4314661122a9fe5f75fc293587e15e08c16b69b9b59b0c96253956fc05298452a01b605287f4a15a43d97cf55176119733629278737e06e6e63d2d2734aa727f9793ebc0560597fe60000021c0225d30a4e7bc91b173acd68ae02e677dc02cf538005aa4f09175941b55afa63c5 32 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_24; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_24; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x340ca227271b4104250bdb774984d63644045bd84c0bb5c60786abdb0498e0217fb5887a7b6de62c6fec33c95be56a6534db7c2823e8e2b4314661122a9fe5f75fc293587e15e08c16b69b9b59b0c96253956fc05298452a01b605287f4a15a43d97cf55176119733629278737e06e6e63d2d2734aa727f9793ebc0560597fe6 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x649eea8e4c3a91793d9d972a4da1ea41453823063c2a7be24112843a16b812f52cf49dcf142a20e6148584a2173992635da1f71c4c65aba61d0ad6ef2168d0fe159d631867581421314325a55337a9344900440072e476244a59695218d4e5bd2952bf8b6a5dd07a58fc5b2b0e897e14093d613263762c25487746456c4616d3 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x7af5cbd454669eca70b42d9a7f0a406a20e0137071f20dd63427f4e55e38fc7a64afa71070abc9dd1971723f1748f123438838176ad8f80e2b235b6307c42760417d2e5f5d982ee577380a067aa11b1225b84be9673f324d4cccbbed56b12dcf4186fb2a6cd65223238672da7eb8b0ce7f0964dc4d35d44936af2e8713745286 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x29418c85fdef9e51f754de963f00cb7398aa98a34849ecc5f8db5710904bd6d664ceaeb0399478f2385fc905c4c33bd5f78e501496b31bf4acdba2e306d58ec07ce2a074582ace16aee05892fd79d4e6fe0fca34a772fb577bcc5177ae0529c783694365aa2919515a42dad1b1cbef636b6f96e7bd4f3124e180bdf249ea85a (by decide)) (wordsOK_packed 7 0x28de04ef7949b15877589dc863d20e002acabff9290079b83f4f0e5a (by decide))))))
theorem tFrame_len_24 : (tFrame_24).length = 547 := by
  unfold tFrame_24 tBody_24
  simp [le32, D1Inst.T.Sized.size]
theorem tFrame_sig_24 :
    (tFrame_24)[0]?.getD 0 = 0 ∧ (tFrame_24)[1]?.getD 0 = 184 ∧
    (tFrame_24)[2]?.getD 0 = 2 ∧ (tFrame_24)[3]?.getD 0 = 28 ∧
    (tFrame_24)[56]?.getD 0 = 201 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_24 tBody_24
  have hpre : ([0, 184] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x340ca227271b4104250bdb774984d63644045bd84c0bb5c60786abdb0498e0217fb5887a7b6de62c6fec33c95be56a6534db7c2823e8e2b4314661122a9fe5f75fc293587e15e08c16b69b9b59b0c96253956fc05298452a01b605287f4a15a43d97cf55176119733629278737e06e6e63d2d2734aa727f9793ebc0560597fe6 49]; decide

def tBody_25 : Bytes := ((D1Inst.T.packed 128 0x5e6f18314b17e15a28f4b28939f5eaec25cfbcac188a3b163cbe0d3661c2a98d5c3178e572e4c1a27bf0be803403f23a158a28810d4c3f20169db6c94a23b5a073fce31a107eae532d5eab307a4fef1a6c26e6d73a3dc1764ac92a647472ea4d191315630520046f29a159422b9b29eb5aeac4d93b1887a678fbfbba4027fbb3).data ++ ((D1Inst.T.packed 128 0x4cb2f158418ed12b7db935ed79a01bd6318ea526463275581a9914ef556735e7175b5ab07df941f01017a10202a078b6329875772529a30b3f379ea2655e51d426697dfc0a34cbe8177c0d53002b965e56373c1230d2bd95105bc23a37f512377a18f15b2915cdc0707593e16eac00e6248ee9ca5c1f44ac112bb2ef337c1326).data ++ ((D1Inst.T.packed 128 0x1300c84436165f270088cdde2b0936315a4af76e3b4e7d6b0b627e9544dc7429166db5c93cd219f513535e32664a245b7bd3d54755fafa3a53359bbc3451001b0384d3b211636ab0261287cc1522e6b250fa288f4742f79e528844437b6ee72931a903c13b2b96e151975a572eeef035569dcfcc79cfc94b5b3cfe722c00cb6b).data ++ ((D1Inst.T.packed 128 0x1403c776617ab617097d6a431ae9e83b3f886e3610dc9cc307d40fca08ae63ba242a4d1d2cc595f027867d9831fe25a36f25941d5dde5acc2807ca350265d3c709df7f2435861b4865e59ad13641c44b7afef37a20df5e4d4505adcd51053fbc6f64e1bd575649093349b5422e8676eb2e3d44720f51bb99588756ff4fcac7ce).data ++ (D1Inst.T.packed 28 0x5e7e7bef689a86bb7b721b11234bb559354df4596cbf4b95246f6d1c).data))))
def tFrame_25 : Bytes := [0, 185] ++ ([2] ++ le32 540) ++ tBody_25
theorem tPieces_25 : Sequential.pieces tProof transferClaims 25 540 = tBody_25 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 25 540 = slice x 4550 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_25
  refine (((slice_cat_left _ _ 4550 540 (by decide)).trans ((slice_cat_left _ _ 4550 540 (by decide)).trans ((slice_cat_left _ _ 4550 540 (by decide)).trans ((slice_cat_right_eq _ _ 4550 540 582 (by decide) (by decide)).trans ((slice_cat_left _ _ 582 540 (by decide)).trans ((slice_cat_split_eq _ _ 582 540 442 98 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 582 442 70 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 70 442 186 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 70 186 58 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xae532d5eab307a4fef1a6c26e6d73a3dc1764ac92a647472ea4d191315630520046f29a159422b9b29eb5aeac4d93b1887a678fbfbba4027fbb30000021c0228de04ef7949b15877589dc863d20e002acabff9290079b83f4f0e5a029418c85fdef9e51f754de963f00cb7398aa98a34849ecc5f8db5710904bd6d664ceaeb03 70 58 0xae532d5eab307a4fef1a6c26e6d73a3dc1764ac92a647472ea4d191315630520046f29a159422b9b29eb5aeac4d93b1887a678fbfbba4027fbb3 (by decide) rfl) (slice_packed 128 0xcbe8177c0d53002b965e56373c1230d2bd95105bc23a37f512377a18f15b2915cdc0707593e16eac00e6248ee9ca5c1f44ac112bb2ef337c13265e6f18314b17e15a28f4b28939f5eaec25cfbcac188a3b163cbe0d3661c2a98d5c3178e572e4c1a27bf0be803403f23a158a28810d4c3f20169db6c94a23b5a073fce31a107e 0 128 0xcbe8177c0d53002b965e56373c1230d2bd95105bc23a37f512377a18f15b2915cdc0707593e16eac00e6248ee9ca5c1f44ac112bb2ef337c13265e6f18314b17e15a28f4b28939f5eaec25cfbcac188a3b163cbe0d3661c2a98d5c3178e572e4c1a27bf0be803403f23a158a28810d4c3f20169db6c94a23b5a073fce31a107e (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x6ab0261287cc1522e6b250fa288f4742f79e528844437b6ee72931a903c13b2b96e151975a572eeef035569dcfcc79cfc94b5b3cfe722c00cb6b4cb2f158418ed12b7db935ed79a01bd6318ea526463275581a9914ef556735e7175b5ab07df941f01017a10202a078b6329875772529a30b3f379ea2655e51d426697dfc0a34 0 128 0x6ab0261287cc1522e6b250fa288f4742f79e528844437b6ee72931a903c13b2b96e151975a572eeef035569dcfcc79cfc94b5b3cfe722c00cb6b4cb2f158418ed12b7db935ed79a01bd6318ea526463275581a9914ef556735e7175b5ab07df941f01017a10202a078b6329875772529a30b3f379ea2655e51d426697dfc0a34 (by decide) rfl) (slice_packed 128 0x1b4865e59ad13641c44b7afef37a20df5e4d4505adcd51053fbc6f64e1bd575649093349b5422e8676eb2e3d44720f51bb99588756ff4fcac7ce1300c84436165f270088cdde2b0936315a4af76e3b4e7d6b0b627e9544dc7429166db5c93cd219f513535e32664a245b7bd3d54755fafa3a53359bbc3451001b0384d3b21163 0 128 0x1b4865e59ad13641c44b7afef37a20df5e4d4505adcd51053fbc6f64e1bd575649093349b5422e8676eb2e3d44720f51bb99588756ff4fcac7ce1300c84436165f270088cdde2b0936315a4af76e3b4e7d6b0b627e9544dc7429166db5c93cd219f513535e32664a245b7bd3d54755fafa3a53359bbc3451001b0384d3b21163 (by decide) rfl)))))) ((slice_cat_left _ _ 0 98 (by decide)).trans ((slice_cat_left _ _ 0 98 (by decide)).trans ((slice_cat_left _ _ 0 98 (by decide)).trans (slice_packed 128 0x7f4d8e00fa73049edb7061834a37a5ba025e0150f2715fa6b80000021c025e7e7bef689a86bb7b721b11234bb559354df4596cbf4b95246f6d1c1403c776617ab617097d6a431ae9e83b3f886e3610dc9cc307d40fca08ae63ba242a4d1d2cc595f027867d9831fe25a36f25941d5dde5acc2807ca350265d3c709df7f243586 0 98 0x5e7e7bef689a86bb7b721b11234bb559354df4596cbf4b95246f6d1c1403c776617ab617097d6a431ae9e83b3f886e3610dc9cc307d40fca08ae63ba242a4d1d2cc595f027867d9831fe25a36f25941d5dde5acc2807ca350265d3c709df7f243586 (by decide) rfl)))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 70) (n := 58) (k := 128) (x := 0xcbe8177c0d53002b965e56373c1230d2bd95105bc23a37f512377a18f15b2915cdc0707593e16eac00e6248ee9ca5c1f44ac112bb2ef337c13265e6f18314b17e15a28f4b28939f5eaec25cfbcac188a3b163cbe0d3661c2a98d5c3178e572e4c1a27bf0be803403f23a158a28810d4c3f20169db6c94a23b5a073fce31a107e) (lo := 0x5e6f18314b17e15a28f4b28939f5eaec25cfbcac188a3b163cbe0d3661c2a98d5c3178e572e4c1a27bf0be803403f23a158a28810d4c3f20169db6c94a23b5a073fce31a107e) (hi := 0xcbe8177c0d53002b965e56373c1230d2bd95105bc23a37f512377a18f15b2915cdc0707593e16eac00e6248ee9ca5c1f44ac112bb2ef337c1326) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0xae532d5eab307a4fef1a6c26e6d73a3dc1764ac92a647472ea4d191315630520046f29a159422b9b29eb5aeac4d93b1887a678fbfbba4027fbb3) (y := 0x5e6f18314b17e15a28f4b28939f5eaec25cfbcac188a3b163cbe0d3661c2a98d5c3178e572e4c1a27bf0be803403f23a158a28810d4c3f20169db6c94a23b5a073fce31a107e) (z := 0x5e6f18314b17e15a28f4b28939f5eaec25cfbcac188a3b163cbe0d3661c2a98d5c3178e572e4c1a27bf0be803403f23a158a28810d4c3f20169db6c94a23b5a073fce31a107eae532d5eab307a4fef1a6c26e6d73a3dc1764ac92a647472ea4d191315630520046f29a159422b9b29eb5aeac4d93b1887a678fbfbba4027fbb3) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 70) (n := 58) (k := 128) (x := 0x6ab0261287cc1522e6b250fa288f4742f79e528844437b6ee72931a903c13b2b96e151975a572eeef035569dcfcc79cfc94b5b3cfe722c00cb6b4cb2f158418ed12b7db935ed79a01bd6318ea526463275581a9914ef556735e7175b5ab07df941f01017a10202a078b6329875772529a30b3f379ea2655e51d426697dfc0a34) (lo := 0x4cb2f158418ed12b7db935ed79a01bd6318ea526463275581a9914ef556735e7175b5ab07df941f01017a10202a078b6329875772529a30b3f379ea2655e51d426697dfc0a34) (hi := 0x6ab0261287cc1522e6b250fa288f4742f79e528844437b6ee72931a903c13b2b96e151975a572eeef035569dcfcc79cfc94b5b3cfe722c00cb6b) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0xcbe8177c0d53002b965e56373c1230d2bd95105bc23a37f512377a18f15b2915cdc0707593e16eac00e6248ee9ca5c1f44ac112bb2ef337c1326) (y := 0x4cb2f158418ed12b7db935ed79a01bd6318ea526463275581a9914ef556735e7175b5ab07df941f01017a10202a078b6329875772529a30b3f379ea2655e51d426697dfc0a34) (z := 0x4cb2f158418ed12b7db935ed79a01bd6318ea526463275581a9914ef556735e7175b5ab07df941f01017a10202a078b6329875772529a30b3f379ea2655e51d426697dfc0a34cbe8177c0d53002b965e56373c1230d2bd95105bc23a37f512377a18f15b2915cdc0707593e16eac00e6248ee9ca5c1f44ac112bb2ef337c1326) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 70) (n := 58) (k := 128) (x := 0x1b4865e59ad13641c44b7afef37a20df5e4d4505adcd51053fbc6f64e1bd575649093349b5422e8676eb2e3d44720f51bb99588756ff4fcac7ce1300c84436165f270088cdde2b0936315a4af76e3b4e7d6b0b627e9544dc7429166db5c93cd219f513535e32664a245b7bd3d54755fafa3a53359bbc3451001b0384d3b21163) (lo := 0x1300c84436165f270088cdde2b0936315a4af76e3b4e7d6b0b627e9544dc7429166db5c93cd219f513535e32664a245b7bd3d54755fafa3a53359bbc3451001b0384d3b21163) (hi := 0x1b4865e59ad13641c44b7afef37a20df5e4d4505adcd51053fbc6f64e1bd575649093349b5422e8676eb2e3d44720f51bb99588756ff4fcac7ce) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0x6ab0261287cc1522e6b250fa288f4742f79e528844437b6ee72931a903c13b2b96e151975a572eeef035569dcfcc79cfc94b5b3cfe722c00cb6b) (y := 0x1300c84436165f270088cdde2b0936315a4af76e3b4e7d6b0b627e9544dc7429166db5c93cd219f513535e32664a245b7bd3d54755fafa3a53359bbc3451001b0384d3b21163) (z := 0x1300c84436165f270088cdde2b0936315a4af76e3b4e7d6b0b627e9544dc7429166db5c93cd219f513535e32664a245b7bd3d54755fafa3a53359bbc3451001b0384d3b211636ab0261287cc1522e6b250fa288f4742f79e528844437b6ee72931a903c13b2b96e151975a572eeef035569dcfcc79cfc94b5b3cfe722c00cb6b) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 70) (n := 28) (k := 98) (x := 0x5e7e7bef689a86bb7b721b11234bb559354df4596cbf4b95246f6d1c1403c776617ab617097d6a431ae9e83b3f886e3610dc9cc307d40fca08ae63ba242a4d1d2cc595f027867d9831fe25a36f25941d5dde5acc2807ca350265d3c709df7f243586) (lo := 0x1403c776617ab617097d6a431ae9e83b3f886e3610dc9cc307d40fca08ae63ba242a4d1d2cc595f027867d9831fe25a36f25941d5dde5acc2807ca350265d3c709df7f243586) (hi := 0x5e7e7bef689a86bb7b721b11234bb559354df4596cbf4b95246f6d1c) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0x1b4865e59ad13641c44b7afef37a20df5e4d4505adcd51053fbc6f64e1bd575649093349b5422e8676eb2e3d44720f51bb99588756ff4fcac7ce) (y := 0x1403c776617ab617097d6a431ae9e83b3f886e3610dc9cc307d40fca08ae63ba242a4d1d2cc595f027867d9831fe25a36f25941d5dde5acc2807ca350265d3c709df7f243586) (z := 0x1403c776617ab617097d6a431ae9e83b3f886e3610dc9cc307d40fca08ae63ba242a4d1d2cc595f027867d9831fe25a36f25941d5dde5acc2807ca350265d3c709df7f2435861b4865e59ad13641c44b7afef37a20df5e4d4505adcd51053fbc6f64e1bd575649093349b5422e8676eb2e3d44720f51bb99588756ff4fcac7ce) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_25 : frameBytes tProof transferClaims 25 = some tFrame_25 := by
  refine frameBytes_of_parts tProof transferClaims tBody_25 25 540 [2] (by decide) tPieces_25 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 25 = 4545 by decide]
    have h1 : slice tProof 4545 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 4545 5 (by decide)).trans ((slice_cat_left _ _ 4545 5 (by decide)).trans ((slice_cat_left _ _ 4545 5 (by decide)).trans ((slice_cat_right_eq _ _ 4545 5 577 (by decide) (by decide)).trans ((slice_cat_left _ _ 577 5 (by decide)).trans ((slice_cat_left _ _ 577 5 (by decide)).trans ((slice_cat_right_eq _ _ 577 5 65 (by decide) (by decide)).trans ((slice_cat_left _ _ 65 5 (by decide)).trans ((slice_cat_left _ _ 65 5 (by decide)).trans (slice_packed 128 0xae532d5eab307a4fef1a6c26e6d73a3dc1764ac92a647472ea4d191315630520046f29a159422b9b29eb5aeac4d93b1887a678fbfbba4027fbb30000021c0228de04ef7949b15877589dc863d20e002acabff9290079b83f4f0e5a029418c85fdef9e51f754de963f00cb7398aa98a34849ecc5f8db5710904bd6d664ceaeb03 65 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_25; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_25; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x5e6f18314b17e15a28f4b28939f5eaec25cfbcac188a3b163cbe0d3661c2a98d5c3178e572e4c1a27bf0be803403f23a158a28810d4c3f20169db6c94a23b5a073fce31a107eae532d5eab307a4fef1a6c26e6d73a3dc1764ac92a647472ea4d191315630520046f29a159422b9b29eb5aeac4d93b1887a678fbfbba4027fbb3 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x4cb2f158418ed12b7db935ed79a01bd6318ea526463275581a9914ef556735e7175b5ab07df941f01017a10202a078b6329875772529a30b3f379ea2655e51d426697dfc0a34cbe8177c0d53002b965e56373c1230d2bd95105bc23a37f512377a18f15b2915cdc0707593e16eac00e6248ee9ca5c1f44ac112bb2ef337c1326 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x1300c84436165f270088cdde2b0936315a4af76e3b4e7d6b0b627e9544dc7429166db5c93cd219f513535e32664a245b7bd3d54755fafa3a53359bbc3451001b0384d3b211636ab0261287cc1522e6b250fa288f4742f79e528844437b6ee72931a903c13b2b96e151975a572eeef035569dcfcc79cfc94b5b3cfe722c00cb6b (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x1403c776617ab617097d6a431ae9e83b3f886e3610dc9cc307d40fca08ae63ba242a4d1d2cc595f027867d9831fe25a36f25941d5dde5acc2807ca350265d3c709df7f2435861b4865e59ad13641c44b7afef37a20df5e4d4505adcd51053fbc6f64e1bd575649093349b5422e8676eb2e3d44720f51bb99588756ff4fcac7ce (by decide)) (wordsOK_packed 7 0x5e7e7bef689a86bb7b721b11234bb559354df4596cbf4b95246f6d1c (by decide))))))
theorem tFrame_len_25 : (tFrame_25).length = 547 := by
  unfold tFrame_25 tBody_25
  simp [le32, D1Inst.T.Sized.size]
theorem tFrame_sig_25 :
    (tFrame_25)[0]?.getD 0 = 0 ∧ (tFrame_25)[1]?.getD 0 = 185 ∧
    (tFrame_25)[2]?.getD 0 = 2 ∧ (tFrame_25)[3]?.getD 0 = 28 ∧
    (tFrame_25)[56]?.getD 0 = 239 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_25 tBody_25
  have hpre : ([0, 185] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x5e6f18314b17e15a28f4b28939f5eaec25cfbcac188a3b163cbe0d3661c2a98d5c3178e572e4c1a27bf0be803403f23a158a28810d4c3f20169db6c94a23b5a073fce31a107eae532d5eab307a4fef1a6c26e6d73a3dc1764ac92a647472ea4d191315630520046f29a159422b9b29eb5aeac4d93b1887a678fbfbba4027fbb3 49]; decide

def tBody_26 : Bytes := ((D1Inst.T.packed 128 0x203c05bd44210ee2615f15044bae61015b7b862832a62de920b00f4c04cd88bc5d4b428e646350851a7c2e2d49b3d8f1777a37495f5c8c352d3d018905bb04d4578bb0862bce366f0ad08b501d83a6511b3eacb91c8e585936d1ed742d60f6e17d76b98a7616be7f4d8e00fa73049edb7061834a37a5ba025e0150f2715fa6b8).data ++ ((D1Inst.T.packed 128 0x400dd91b1e5dbff82f572d4a75018fea4a04b1224e6526b1029066c448b9f34968a575d87fd7e3a159045318713032ee45d7e5e07704a30a3cb2e00b27b8d85f0f036c1f0992e88d7e230c5c53b80db6768276126dbf51d7584f69a0677461df78407adf0d8009c70b7648d069650e54683057f559fd49e96f5961de629171da).data ++ ((D1Inst.T.packed 128 0x21e4dbe84df780587264d5bf60845c335ea5dc621fad8ba110f7926d3e0558c04f3b7227629eedd12b479f5245eed3c714f2bec5653a8ec063ee8e1a52c4ce6e7709ca36229e72165087c84b742a91f27102305b2b0091ac18e42ea14885b29d52e1993d644839d64ba948ef4517f7b84c4526635ba5dbd26ba4aa211f2b4026).data ++ ((D1Inst.T.packed 128 0x7ca208c54748b85d1a0629007f6ff1b704ff8faf5ca7a57c78c57201318b161d4223855e61a2da5f4f8d96a00eac636d6face6792ef163963e41f8981e67f87d17d84eb15315c70016fa76540b8b7a3451be4a7d21e5ad74326615f93c5bd67a05b916f67e9fa51d3c86c7942cc089ea16ede34d5ecf4ab463a8a9d00f9e08d8).data ++ (D1Inst.T.packed 28 0x102600d551f4072e396b69387f176f5a0db7fc161177fecb3eae79a3).data))))
def tFrame_26 : Bytes := [0, 186] ++ ([2] ++ le32 540) ++ tBody_26
theorem tPieces_26 : Sequential.pieces tProof transferClaims 26 540 = tBody_26 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 26 540 = slice x 5095 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_26
  refine (((slice_cat_left _ _ 5095 540 (by decide)).trans ((slice_cat_left _ _ 5095 540 (by decide)).trans ((slice_cat_left _ _ 5095 540 (by decide)).trans ((slice_cat_right_eq _ _ 5095 540 1127 (by decide) (by decide)).trans ((slice_cat_left _ _ 1127 540 (by decide)).trans ((slice_cat_right_eq _ _ 1127 540 103 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 103 540 409 131 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 103 409 153 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 103 153 25 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x7f4d8e00fa73049edb7061834a37a5ba025e0150f2715fa6b80000021c025e7e7bef689a86bb7b721b11234bb559354df4596cbf4b95246f6d1c1403c776617ab617097d6a431ae9e83b3f886e3610dc9cc307d40fca08ae63ba242a4d1d2cc595f027867d9831fe25a36f25941d5dde5acc2807ca350265d3c709df7f243586 103 25 0x7f4d8e00fa73049edb7061834a37a5ba025e0150f2715fa6b8 (by decide) rfl) (slice_packed 128 0xc70b7648d069650e54683057f559fd49e96f5961de629171da203c05bd44210ee2615f15044bae61015b7b862832a62de920b00f4c04cd88bc5d4b428e646350851a7c2e2d49b3d8f1777a37495f5c8c352d3d018905bb04d4578bb0862bce366f0ad08b501d83a6511b3eacb91c8e585936d1ed742d60f6e17d76b98a7616be 0 128 0xc70b7648d069650e54683057f559fd49e96f5961de629171da203c05bd44210ee2615f15044bae61015b7b862832a62de920b00f4c04cd88bc5d4b428e646350851a7c2e2d49b3d8f1777a37495f5c8c352d3d018905bb04d4578bb0862bce366f0ad08b501d83a6511b3eacb91c8e585936d1ed742d60f6e17d76b98a7616be (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xd64ba948ef4517f7b84c4526635ba5dbd26ba4aa211f2b4026400dd91b1e5dbff82f572d4a75018fea4a04b1224e6526b1029066c448b9f34968a575d87fd7e3a159045318713032ee45d7e5e07704a30a3cb2e00b27b8d85f0f036c1f0992e88d7e230c5c53b80db6768276126dbf51d7584f69a0677461df78407adf0d8009 0 128 0xd64ba948ef4517f7b84c4526635ba5dbd26ba4aa211f2b4026400dd91b1e5dbff82f572d4a75018fea4a04b1224e6526b1029066c448b9f34968a575d87fd7e3a159045318713032ee45d7e5e07704a30a3cb2e00b27b8d85f0f036c1f0992e88d7e230c5c53b80db6768276126dbf51d7584f69a0677461df78407adf0d8009 (by decide) rfl) (slice_packed 128 0x1d3c86c7942cc089ea16ede34d5ecf4ab463a8a9d00f9e08d821e4dbe84df780587264d5bf60845c335ea5dc621fad8ba110f7926d3e0558c04f3b7227629eedd12b479f5245eed3c714f2bec5653a8ec063ee8e1a52c4ce6e7709ca36229e72165087c84b742a91f27102305b2b0091ac18e42ea14885b29d52e1993d644839 0 128 0x1d3c86c7942cc089ea16ede34d5ecf4ab463a8a9d00f9e08d821e4dbe84df780587264d5bf60845c335ea5dc621fad8ba110f7926d3e0558c04f3b7227629eedd12b479f5245eed3c714f2bec5653a8ec063ee8e1a52c4ce6e7709ca36229e72165087c84b742a91f27102305b2b0091ac18e42ea14885b29d52e1993d644839 (by decide) rfl))))) ((slice_cat_left _ _ 0 131 (by decide)).trans ((slice_cat_split_eq _ _ 0 131 128 3 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xd551f4072e396b69387f176f5a0db7fc161177fecb3eae79a37ca208c54748b85d1a0629007f6ff1b704ff8faf5ca7a57c78c57201318b161d4223855e61a2da5f4f8d96a00eac636d6face6792ef163963e41f8981e67f87d17d84eb15315c70016fa76540b8b7a3451be4a7d21e5ad74326615f93c5bd67a05b916f67e9fa5 0 128 0xd551f4072e396b69387f176f5a0db7fc161177fecb3eae79a37ca208c54748b85d1a0629007f6ff1b704ff8faf5ca7a57c78c57201318b161d4223855e61a2da5f4f8d96a00eac636d6face6792ef163963e41f8981e67f87d17d84eb15315c70016fa76540b8b7a3451be4a7d21e5ad74326615f93c5bd67a05b916f67e9fa5 (by decide) rfl) (slice_packed 128 0x4c4ca2617ae2e8b57fd46e1d1c65dd7114a5290f39e44c3338589b206014a88b6e357be20a9dbd7a71c49b505df400e93c84d1e80a57a9b13ea982a5447091a714f28d6f30bd54aa5342647e38f1d9f4340966333cf6311c5eef84b03bdddc2228e7047c0bc91fff573701b62c4c984a2f6135c523fbbc550000096003102600 0 3 0x102600 (by decide) rfl))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0xc70b7648d069650e54683057f559fd49e96f5961de629171da203c05bd44210ee2615f15044bae61015b7b862832a62de920b00f4c04cd88bc5d4b428e646350851a7c2e2d49b3d8f1777a37495f5c8c352d3d018905bb04d4578bb0862bce366f0ad08b501d83a6511b3eacb91c8e585936d1ed742d60f6e17d76b98a7616be) (lo := 0x203c05bd44210ee2615f15044bae61015b7b862832a62de920b00f4c04cd88bc5d4b428e646350851a7c2e2d49b3d8f1777a37495f5c8c352d3d018905bb04d4578bb0862bce366f0ad08b501d83a6511b3eacb91c8e585936d1ed742d60f6e17d76b98a7616be) (hi := 0xc70b7648d069650e54683057f559fd49e96f5961de629171da) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0x7f4d8e00fa73049edb7061834a37a5ba025e0150f2715fa6b8) (y := 0x203c05bd44210ee2615f15044bae61015b7b862832a62de920b00f4c04cd88bc5d4b428e646350851a7c2e2d49b3d8f1777a37495f5c8c352d3d018905bb04d4578bb0862bce366f0ad08b501d83a6511b3eacb91c8e585936d1ed742d60f6e17d76b98a7616be) (z := 0x203c05bd44210ee2615f15044bae61015b7b862832a62de920b00f4c04cd88bc5d4b428e646350851a7c2e2d49b3d8f1777a37495f5c8c352d3d018905bb04d4578bb0862bce366f0ad08b501d83a6511b3eacb91c8e585936d1ed742d60f6e17d76b98a7616be7f4d8e00fa73049edb7061834a37a5ba025e0150f2715fa6b8) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0xd64ba948ef4517f7b84c4526635ba5dbd26ba4aa211f2b4026400dd91b1e5dbff82f572d4a75018fea4a04b1224e6526b1029066c448b9f34968a575d87fd7e3a159045318713032ee45d7e5e07704a30a3cb2e00b27b8d85f0f036c1f0992e88d7e230c5c53b80db6768276126dbf51d7584f69a0677461df78407adf0d8009) (lo := 0x400dd91b1e5dbff82f572d4a75018fea4a04b1224e6526b1029066c448b9f34968a575d87fd7e3a159045318713032ee45d7e5e07704a30a3cb2e00b27b8d85f0f036c1f0992e88d7e230c5c53b80db6768276126dbf51d7584f69a0677461df78407adf0d8009) (hi := 0xd64ba948ef4517f7b84c4526635ba5dbd26ba4aa211f2b4026) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0xc70b7648d069650e54683057f559fd49e96f5961de629171da) (y := 0x400dd91b1e5dbff82f572d4a75018fea4a04b1224e6526b1029066c448b9f34968a575d87fd7e3a159045318713032ee45d7e5e07704a30a3cb2e00b27b8d85f0f036c1f0992e88d7e230c5c53b80db6768276126dbf51d7584f69a0677461df78407adf0d8009) (z := 0x400dd91b1e5dbff82f572d4a75018fea4a04b1224e6526b1029066c448b9f34968a575d87fd7e3a159045318713032ee45d7e5e07704a30a3cb2e00b27b8d85f0f036c1f0992e88d7e230c5c53b80db6768276126dbf51d7584f69a0677461df78407adf0d8009c70b7648d069650e54683057f559fd49e96f5961de629171da) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0x1d3c86c7942cc089ea16ede34d5ecf4ab463a8a9d00f9e08d821e4dbe84df780587264d5bf60845c335ea5dc621fad8ba110f7926d3e0558c04f3b7227629eedd12b479f5245eed3c714f2bec5653a8ec063ee8e1a52c4ce6e7709ca36229e72165087c84b742a91f27102305b2b0091ac18e42ea14885b29d52e1993d644839) (lo := 0x21e4dbe84df780587264d5bf60845c335ea5dc621fad8ba110f7926d3e0558c04f3b7227629eedd12b479f5245eed3c714f2bec5653a8ec063ee8e1a52c4ce6e7709ca36229e72165087c84b742a91f27102305b2b0091ac18e42ea14885b29d52e1993d644839) (hi := 0x1d3c86c7942cc089ea16ede34d5ecf4ab463a8a9d00f9e08d8) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0xd64ba948ef4517f7b84c4526635ba5dbd26ba4aa211f2b4026) (y := 0x21e4dbe84df780587264d5bf60845c335ea5dc621fad8ba110f7926d3e0558c04f3b7227629eedd12b479f5245eed3c714f2bec5653a8ec063ee8e1a52c4ce6e7709ca36229e72165087c84b742a91f27102305b2b0091ac18e42ea14885b29d52e1993d644839) (z := 0x21e4dbe84df780587264d5bf60845c335ea5dc621fad8ba110f7926d3e0558c04f3b7227629eedd12b479f5245eed3c714f2bec5653a8ec063ee8e1a52c4ce6e7709ca36229e72165087c84b742a91f27102305b2b0091ac18e42ea14885b29d52e1993d644839d64ba948ef4517f7b84c4526635ba5dbd26ba4aa211f2b4026) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0xd551f4072e396b69387f176f5a0db7fc161177fecb3eae79a37ca208c54748b85d1a0629007f6ff1b704ff8faf5ca7a57c78c57201318b161d4223855e61a2da5f4f8d96a00eac636d6face6792ef163963e41f8981e67f87d17d84eb15315c70016fa76540b8b7a3451be4a7d21e5ad74326615f93c5bd67a05b916f67e9fa5) (lo := 0x7ca208c54748b85d1a0629007f6ff1b704ff8faf5ca7a57c78c57201318b161d4223855e61a2da5f4f8d96a00eac636d6face6792ef163963e41f8981e67f87d17d84eb15315c70016fa76540b8b7a3451be4a7d21e5ad74326615f93c5bd67a05b916f67e9fa5) (hi := 0xd551f4072e396b69387f176f5a0db7fc161177fecb3eae79a3) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0x1d3c86c7942cc089ea16ede34d5ecf4ab463a8a9d00f9e08d8) (y := 0x7ca208c54748b85d1a0629007f6ff1b704ff8faf5ca7a57c78c57201318b161d4223855e61a2da5f4f8d96a00eac636d6face6792ef163963e41f8981e67f87d17d84eb15315c70016fa76540b8b7a3451be4a7d21e5ad74326615f93c5bd67a05b916f67e9fa5) (z := 0x7ca208c54748b85d1a0629007f6ff1b704ff8faf5ca7a57c78c57201318b161d4223855e61a2da5f4f8d96a00eac636d6face6792ef163963e41f8981e67f87d17d84eb15315c70016fa76540b8b7a3451be4a7d21e5ad74326615f93c5bd67a05b916f67e9fa51d3c86c7942cc089ea16ede34d5ecf4ab463a8a9d00f9e08d8) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_k (m := 25) (n := 3) (k := 28) (x := 0xd551f4072e396b69387f176f5a0db7fc161177fecb3eae79a3) (y := 0x102600) (z := 0x102600d551f4072e396b69387f176f5a0db7fc161177fecb3eae79a3) rfl rfl).trans ?_
  rfl
theorem tFrameBytes_26 : frameBytes tProof transferClaims 26 = some tFrame_26 := by
  refine frameBytes_of_parts tProof transferClaims tBody_26 26 540 [2] (by decide) tPieces_26 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 26 = 5090 by decide]
    have h1 : slice tProof 5090 5 = (D1Inst.T.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 5090 5 (by decide)).trans ((slice_cat_left _ _ 5090 5 (by decide)).trans ((slice_cat_left _ _ 5090 5 (by decide)).trans ((slice_cat_right_eq _ _ 5090 5 1122 (by decide) (by decide)).trans ((slice_cat_left _ _ 1122 5 (by decide)).trans ((slice_cat_right_eq _ _ 1122 5 98 (by decide) (by decide)).trans ((slice_cat_left _ _ 98 5 (by decide)).trans ((slice_cat_left _ _ 98 5 (by decide)).trans ((slice_cat_left _ _ 98 5 (by decide)).trans (slice_packed 128 0x7f4d8e00fa73049edb7061834a37a5ba025e0150f2715fa6b80000021c025e7e7bef689a86bb7b721b11234bb559354df4596cbf4b95246f6d1c1403c776617ab617097d6a431ae9e83b3f886e3610dc9cc307d40fca08ae63ba242a4d1d2cc595f027867d9831fe25a36f25941d5dde5acc2807ca350265d3c709df7f243586 98 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (D1Inst.T.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_26; simp only [List.length_append, D1Inst.T.Sized.size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_26; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x203c05bd44210ee2615f15044bae61015b7b862832a62de920b00f4c04cd88bc5d4b428e646350851a7c2e2d49b3d8f1777a37495f5c8c352d3d018905bb04d4578bb0862bce366f0ad08b501d83a6511b3eacb91c8e585936d1ed742d60f6e17d76b98a7616be7f4d8e00fa73049edb7061834a37a5ba025e0150f2715fa6b8 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x400dd91b1e5dbff82f572d4a75018fea4a04b1224e6526b1029066c448b9f34968a575d87fd7e3a159045318713032ee45d7e5e07704a30a3cb2e00b27b8d85f0f036c1f0992e88d7e230c5c53b80db6768276126dbf51d7584f69a0677461df78407adf0d8009c70b7648d069650e54683057f559fd49e96f5961de629171da (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x21e4dbe84df780587264d5bf60845c335ea5dc621fad8ba110f7926d3e0558c04f3b7227629eedd12b479f5245eed3c714f2bec5653a8ec063ee8e1a52c4ce6e7709ca36229e72165087c84b742a91f27102305b2b0091ac18e42ea14885b29d52e1993d644839d64ba948ef4517f7b84c4526635ba5dbd26ba4aa211f2b4026 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x7ca208c54748b85d1a0629007f6ff1b704ff8faf5ca7a57c78c57201318b161d4223855e61a2da5f4f8d96a00eac636d6face6792ef163963e41f8981e67f87d17d84eb15315c70016fa76540b8b7a3451be4a7d21e5ad74326615f93c5bd67a05b916f67e9fa51d3c86c7942cc089ea16ede34d5ecf4ab463a8a9d00f9e08d8 (by decide)) (wordsOK_packed 7 0x102600d551f4072e396b69387f176f5a0db7fc161177fecb3eae79a3 (by decide))))))
theorem tFrame_len_26 : (tFrame_26).length = 547 := by
  unfold tFrame_26 tBody_26
  simp [le32, D1Inst.T.Sized.size]
theorem tFrame_sig_26 :
    (tFrame_26)[0]?.getD 0 = 0 ∧ (tFrame_26)[1]?.getD 0 = 186 ∧
    (tFrame_26)[2]?.getD 0 = 2 ∧ (tFrame_26)[3]?.getD 0 = 28 ∧
    (tFrame_26)[56]?.getD 0 = 166 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_26 tBody_26
  have hpre : ([0, 186] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [D1Inst.T.Sized.size]; decide)]
  rw [packed_getElem? 128 0x203c05bd44210ee2615f15044bae61015b7b862832a62de920b00f4c04cd88bc5d4b428e646350851a7c2e2d49b3d8f1777a37495f5c8c352d3d018905bb04d4578bb0862bce366f0ad08b501d83a6511b3eacb91c8e585936d1ed742d60f6e17d76b98a7616be7f4d8e00fa73049edb7061834a37a5ba025e0150f2715fa6b8 49]; decide

#print axioms tFrameBytes_26
end V2Model.D1Replay
