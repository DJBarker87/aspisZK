import b3replay.TProof

/-!
# T frame bodies, `frameBytes`, lengths, and `keySig` accessors (rows 0..26)
-/

namespace V2Model.B3Replay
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
    have h1 : slice tProof 48 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans ((slice_cat_left _ _ 48 5 (by decide)).trans (slice_packed 128 0xc9e6fcec46bb1a0284b6a0400d808ba4815d1baf58741da5fc7688628937c08e00000020010000000000000000000000000000000000000000950516cbc3e4c0ad74185097567be96a398173d5b732a8d1ff6b579de4d2466100000000000000023546355349505341 48 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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
    have h1 : slice tProof 53 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans ((slice_cat_left _ _ 53 5 (by decide)).trans (slice_packed 128 0xc9e6fcec46bb1a0284b6a0400d808ba4815d1baf58741da5fc7688628937c08e00000020010000000000000000000000000000000000000000950516cbc3e4c0ad74185097567be96a398173d5b732a8d1ff6b579de4d2466100000000000000023546355349505341 53 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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
    have h1 : slice tProof 58 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans ((slice_cat_left _ _ 58 5 (by decide)).trans (slice_packed 128 0xc9e6fcec46bb1a0284b6a0400d808ba4815d1baf58741da5fc7688628937c08e00000020010000000000000000000000000000000000000000950516cbc3e4c0ad74185097567be96a398173d5b732a8d1ff6b579de4d2466100000000000000023546355349505341 58 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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
    have h1 : slice tProof 63 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans ((slice_cat_left _ _ 63 5 (by decide)).trans (slice_packed 128 0xc9e6fcec46bb1a0284b6a0400d808ba4815d1baf58741da5fc7688628937c08e00000020010000000000000000000000000000000000000000950516cbc3e4c0ad74185097567be96a398173d5b732a8d1ff6b579de4d2466100000000000000023546355349505341 63 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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

def tBody_4 : Bytes := (Blob.packed 32 0xc9e6fcec46bb1a0284b6a0400d808ba4815d1baf58741da5fc7688628937c08e).data
def tFrame_4 : Bytes := [0, 164] ++ ([1] ++ le32 32) ++ tBody_4
theorem tPieces_4 : Sequential.pieces tProof transferClaims 4 32 = tBody_4 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 4 32 = slice x 73 32 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_4
  refine (((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans ((slice_cat_left _ _ 73 32 (by decide)).trans (slice_packed 128 0xc9e6fcec46bb1a0284b6a0400d808ba4815d1baf58741da5fc7688628937c08e00000020010000000000000000000000000000000000000000950516cbc3e4c0ad74185097567be96a398173d5b732a8d1ff6b579de4d2466100000000000000023546355349505341 73 32 0xc9e6fcec46bb1a0284b6a0400d808ba4815d1baf58741da5fc7688628937c08e (by decide) rfl)))))))))).trans ?_
  rfl
theorem tFrameBytes_4 : frameBytes tProof transferClaims 4 = some tFrame_4 := by
  refine frameBytes_of_parts tProof transferClaims tBody_4 4 32 [1] (by decide) tPieces_4 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 4 = 68 by decide]
    have h1 : slice tProof 68 5 = (Blob.packed 5 0x2001).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans ((slice_cat_left _ _ 68 5 (by decide)).trans (slice_packed 128 0xc9e6fcec46bb1a0284b6a0400d808ba4815d1baf58741da5fc7688628937c08e00000020010000000000000000000000000000000000000000950516cbc3e4c0ad74185097567be96a398173d5b732a8d1ff6b579de4d2466100000000000000023546355349505341 68 5 0x2001 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([1] ++ le32 32) = (Blob.packed 5 0x2001).data :=
      eq_packed_of_check _ 5 0x2001 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_4; exact Blob.Sized_size _
  · intro h; exact absurd rfl h
theorem tFrame_len_4 : (tFrame_4).length = 39 := by
  unfold tFrame_4 tBody_4
  simp [le32, Blob.Sized_size]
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
    have h1 : slice tProof 105 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans ((slice_cat_left _ _ 105 5 (by decide)).trans (slice_packed 128 0xc9e6fcec46bb1a0284b6a0400d808ba4815d1baf58741da5fc7688628937c08e00000020010000000000000000000000000000000000000000950516cbc3e4c0ad74185097567be96a398173d5b732a8d1ff6b579de4d2466100000000000000023546355349505341 105 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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
    have h1 : slice tProof 110 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans ((slice_cat_left _ _ 110 5 (by decide)).trans (slice_packed 128 0xc9e6fcec46bb1a0284b6a0400d808ba4815d1baf58741da5fc7688628937c08e00000020010000000000000000000000000000000000000000950516cbc3e4c0ad74185097567be96a398173d5b732a8d1ff6b579de4d2466100000000000000023546355349505341 110 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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
    have h1 : slice tProof 115 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans ((slice_cat_left _ _ 115 5 (by decide)).trans (slice_packed 128 0xc9e6fcec46bb1a0284b6a0400d808ba4815d1baf58741da5fc7688628937c08e00000020010000000000000000000000000000000000000000950516cbc3e4c0ad74185097567be96a398173d5b732a8d1ff6b579de4d2466100000000000000023546355349505341 115 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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
    have h1 : slice tProof 120 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans ((slice_cat_left _ _ 120 5 (by decide)).trans (slice_packed 128 0xc9e6fcec46bb1a0284b6a0400d808ba4815d1baf58741da5fc7688628937c08e00000020010000000000000000000000000000000000000000950516cbc3e4c0ad74185097567be96a398173d5b732a8d1ff6b579de4d2466100000000000000023546355349505341 120 5 0x0 (by decide) rfl)))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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
    have h1 : slice tProof 125 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_left _ _ 125 5 (by decide)).trans ((slice_cat_split_eq _ _ 125 5 3 2 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xc9e6fcec46bb1a0284b6a0400d808ba4815d1baf58741da5fc7688628937c08e00000020010000000000000000000000000000000000000000950516cbc3e4c0ad74185097567be96a398173d5b732a8d1ff6b579de4d2466100000000000000023546355349505341 125 3 0x0 (by decide) rfl) ((slice_cat_left _ _ 0 2 (by decide)).trans (slice_packed 128 0x29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac20000021c026976a321590b1edc189cc7e45c57c4ec3cbf8dec00000014020000000000000000000000000000000000000000000000000000000000000000 0 2 0x0 (by decide) rfl)))))))))))).trans ?_
      refine (packed_append_k (m := 3) (n := 2) (k := 5) (x := 0x0) (y := 0x0) (z := 0x0) rfl rfl).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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
    have h1 : slice tProof 130 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_left _ _ 130 5 (by decide)).trans ((slice_cat_right_eq _ _ 130 5 2 (by decide) (by decide)).trans ((slice_cat_left _ _ 2 5 (by decide)).trans (slice_packed 128 0x29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac20000021c026976a321590b1edc189cc7e45c57c4ec3cbf8dec00000014020000000000000000000000000000000000000000000000000000000000000000 2 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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
    have h1 : slice tProof 135 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_left _ _ 135 5 (by decide)).trans ((slice_cat_right_eq _ _ 135 5 7 (by decide) (by decide)).trans ((slice_cat_left _ _ 7 5 (by decide)).trans (slice_packed 128 0x29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac20000021c026976a321590b1edc189cc7e45c57c4ec3cbf8dec00000014020000000000000000000000000000000000000000000000000000000000000000 7 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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
    have h1 : slice tProof 140 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_left _ _ 140 5 (by decide)).trans ((slice_cat_right_eq _ _ 140 5 12 (by decide) (by decide)).trans ((slice_cat_left _ _ 12 5 (by decide)).trans (slice_packed 128 0x29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac20000021c026976a321590b1edc189cc7e45c57c4ec3cbf8dec00000014020000000000000000000000000000000000000000000000000000000000000000 12 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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
    have h1 : slice tProof 145 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_left _ _ 145 5 (by decide)).trans ((slice_cat_right_eq _ _ 145 5 17 (by decide) (by decide)).trans ((slice_cat_left _ _ 17 5 (by decide)).trans (slice_packed 128 0x29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac20000021c026976a321590b1edc189cc7e45c57c4ec3cbf8dec00000014020000000000000000000000000000000000000000000000000000000000000000 17 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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
    have h1 : slice tProof 150 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_left _ _ 150 5 (by decide)).trans ((slice_cat_right_eq _ _ 150 5 22 (by decide) (by decide)).trans ((slice_cat_left _ _ 22 5 (by decide)).trans (slice_packed 128 0x29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac20000021c026976a321590b1edc189cc7e45c57c4ec3cbf8dec00000014020000000000000000000000000000000000000000000000000000000000000000 22 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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
    have h1 : slice tProof 155 5 = (Blob.packed 5 0x0).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_left _ _ 155 5 (by decide)).trans ((slice_cat_right_eq _ _ 155 5 27 (by decide) (by decide)).trans ((slice_cat_left _ _ 27 5 (by decide)).trans (slice_packed 128 0x29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac20000021c026976a321590b1edc189cc7e45c57c4ec3cbf8dec00000014020000000000000000000000000000000000000000000000000000000000000000 27 5 0x0 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([0] ++ le32 0) = (Blob.packed 5 0x0).data :=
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

def tBody_16 : Bytes := (Blob.packed 20 0x6976a321590b1edc189cc7e45c57c4ec3cbf8dec).data
def tFrame_16 : Bytes := [0, 176] ++ ([2] ++ le32 20) ++ tBody_16
theorem tPieces_16 : Sequential.pieces tProof transferClaims 16 20 = tBody_16 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 16 20 = slice x 165 20 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_16
  refine (((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_left _ _ 165 20 (by decide)).trans ((slice_cat_right_eq _ _ 165 20 37 (by decide) (by decide)).trans ((slice_cat_left _ _ 37 20 (by decide)).trans (slice_packed 128 0x29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac20000021c026976a321590b1edc189cc7e45c57c4ec3cbf8dec00000014020000000000000000000000000000000000000000000000000000000000000000 37 20 0x6976a321590b1edc189cc7e45c57c4ec3cbf8dec (by decide) rfl))))))))))).trans ?_
  rfl
theorem tFrameBytes_16 : frameBytes tProof transferClaims 16 = some tFrame_16 := by
  refine frameBytes_of_parts tProof transferClaims tBody_16 16 20 [2] (by decide) tPieces_16 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 16 = 160 by decide]
    have h1 : slice tProof 160 5 = (Blob.packed 5 0x1402).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_left _ _ 160 5 (by decide)).trans ((slice_cat_right_eq _ _ 160 5 32 (by decide) (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans (slice_packed 128 0x29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac20000021c026976a321590b1edc189cc7e45c57c4ec3cbf8dec00000014020000000000000000000000000000000000000000000000000000000000000000 32 5 0x1402 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 20) = (Blob.packed 5 0x1402).data :=
      eq_packed_of_check _ 5 0x1402 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_16; exact Blob.Sized_size _
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_16; exact (wordsOK_packed 5 0x6976a321590b1edc189cc7e45c57c4ec3cbf8dec (by decide))
theorem tFrame_len_16 : (tFrame_16).length = 27 := by
  unfold tFrame_16 tBody_16
  simp [le32, Blob.Sized_size]
theorem tFrame_sig_16 :
    (tFrame_16)[0]?.getD 0 = 0 ∧ (tFrame_16)[1]?.getD 0 = 176 ∧
    (tFrame_16)[2]?.getD 0 = 2 ∧ (tFrame_16)[3]?.getD 0 = 20 ∧
    (tFrame_16)[56]?.getD 0 = 0 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  rw [List.getElem?_eq_none (by rw [tFrame_len_16]; decide)]; rfl

def tBody_17 : Bytes := ((Blob.packed 128 0x6ae169d9455bc72558ac75e01e5f2ab12a6a5b2118a15c9e71d178823dd68f0e667675b25756c6e40c58e81a2d9381db0e8146564723de51354e238a441c29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac2).data ++ ((Blob.packed 128 0xabfc479330f4ae4586fe0aa7f5a4c4975c6b5c91e3294c822ca38af02a843740afb30bb4b31a9455ee59feb327de2c76a1e401d03fca23d6f36b9105b1878be1372f77a49c8b62241d3ee4e7722d957630088932d1eb92f6c6f3a9a066c341a000d126912927c891e91dca1732bdee1631b7bee26797aa2751e4497711037cf).data ++ ((Blob.packed 128 0x2e1c9aae55efc7126029f5b8247602523d5dfd224e8ee0227e0bdfa34e8e755d7748398d549188460d5f99cd466bc9d17a637ff069b3efbc12562dd42a60af53533698b4130c035674f9b3e06c27cb3c548d286b79f8cecf59ead0ab0fee59c94f3cb6ee3ea5729e7bb27e21021275d151e69fad3b9e56267fb72b5653716a52).data ++ ((Blob.packed 128 0xab5a8ec366d24167ef3e21c148c022359c2d3b258613a661a3da1482e83f7e8677927fb55b32a0e42154e2f11b54f88685bef70286a458345bcecf15c1ba92a5e14f49730a0cec066122e2207f806a01379eff96e1f5182440e61b257b01a19125f23780434c2841f327ce53f001095747ab247169a10997fcb300352b325a0).data ++ (Blob.packed 28 0x4b2f18264ed8ceb103e9348c6389138e728d583b6a5b36ca58c113ac).data))))
def tFrame_17 : Bytes := [0, 177] ++ ([2] ++ le32 540) ++ tBody_17
theorem tPieces_17 : Sequential.pieces tProof transferClaims 17 540 = tBody_17 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 17 540 = slice x 190 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_17
  refine (((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_left _ _ 190 540 (by decide)).trans ((slice_cat_split_eq _ _ 190 540 194 346 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 190 194 62 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 62 194 66 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac20000021c026976a321590b1edc189cc7e45c57c4ec3cbf8dec00000014020000000000000000000000000000000000000000000000000000000000000000 62 66 0x29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac2 (by decide) rfl) (slice_packed 128 0x78be1372f77a49c8b62241d3ee4e7722d957630088932d1eb92f6c6f3a9a066c341a000d126912927c891e91dca1732bdee1631b7bee26797aa2751e4497711037cf6ae169d9455bc72558ac75e01e5f2ab12a6a5b2118a15c9e71d178823dd68f0e667675b25756c6e40c58e81a2d9381db0e8146564723de51354e238a441c 0 128 0x78be1372f77a49c8b62241d3ee4e7722d957630088932d1eb92f6c6f3a9a066c341a000d126912927c891e91dca1732bdee1631b7bee26797aa2751e4497711037cf6ae169d9455bc72558ac75e01e5f2ab12a6a5b2118a15c9e71d178823dd68f0e667675b25756c6e40c58e81a2d9381db0e8146564723de51354e238a441c (by decide) rfl)))) ((slice_cat_split_eq _ _ 0 346 256 90 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xaf53533698b4130c035674f9b3e06c27cb3c548d286b79f8cecf59ead0ab0fee59c94f3cb6ee3ea5729e7bb27e21021275d151e69fad3b9e56267fb72b5653716a520abfc479330f4ae4586fe0aa7f5a4c4975c6b5c91e3294c822ca38af02a843740afb30bb4b31a9455ee59feb327de2c76a1e401d03fca23d6f36b9105b18 0 128 0xaf53533698b4130c035674f9b3e06c27cb3c548d286b79f8cecf59ead0ab0fee59c94f3cb6ee3ea5729e7bb27e21021275d151e69fad3b9e56267fb72b5653716a520abfc479330f4ae4586fe0aa7f5a4c4975c6b5c91e3294c822ca38af02a843740afb30bb4b31a9455ee59feb327de2c76a1e401d03fca23d6f36b9105b18 (by decide) rfl) (slice_packed 128 0xa92a5e14f49730a0cec066122e2207f806a01379eff96e1f5182440e61b257b01a19125f23780434c2841f327ce53f001095747ab247169a10997fcb300352b325a02e1c9aae55efc7126029f5b8247602523d5dfd224e8ee0227e0bdfa34e8e755d7748398d549188460d5f99cd466bc9d17a637ff069b3efbc12562dd42a60 0 128 0xa92a5e14f49730a0cec066122e2207f806a01379eff96e1f5182440e61b257b01a19125f23780434c2841f327ce53f001095747ab247169a10997fcb300352b325a02e1c9aae55efc7126029f5b8247602523d5dfd224e8ee0227e0bdfa34e8e755d7748398d549188460d5f99cd466bc9d17a637ff069b3efbc12562dd42a60 (by decide) rfl))) ((slice_cat_left _ _ 0 90 (by decide)).trans (slice_packed 128 0xb40fe5d082189824d1774be00a42f711556901c6972e7a5c24073842e85864ed1e0000021c024b2f18264ed8ceb103e9348c6389138e728d583b6a5b36ca58c113ac0ab5a8ec366d24167ef3e21c148c022359c2d3b258613a661a3da1482e83f7e8677927fb55b32a0e42154e2f11b54f88685bef70286a458345bcecf15c1b 0 90 0x4b2f18264ed8ceb103e9348c6389138e728d583b6a5b36ca58c113ac0ab5a8ec366d24167ef3e21c148c022359c2d3b258613a661a3da1482e83f7e8677927fb55b32a0e42154e2f11b54f88685bef70286a458345bcecf15c1b (by decide) rfl))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 62) (n := 66) (k := 128) (x := 0x78be1372f77a49c8b62241d3ee4e7722d957630088932d1eb92f6c6f3a9a066c341a000d126912927c891e91dca1732bdee1631b7bee26797aa2751e4497711037cf6ae169d9455bc72558ac75e01e5f2ab12a6a5b2118a15c9e71d178823dd68f0e667675b25756c6e40c58e81a2d9381db0e8146564723de51354e238a441c) (lo := 0x6ae169d9455bc72558ac75e01e5f2ab12a6a5b2118a15c9e71d178823dd68f0e667675b25756c6e40c58e81a2d9381db0e8146564723de51354e238a441c) (hi := 0x78be1372f77a49c8b62241d3ee4e7722d957630088932d1eb92f6c6f3a9a066c341a000d126912927c891e91dca1732bdee1631b7bee26797aa2751e4497711037cf) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0x29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac2) (y := 0x6ae169d9455bc72558ac75e01e5f2ab12a6a5b2118a15c9e71d178823dd68f0e667675b25756c6e40c58e81a2d9381db0e8146564723de51354e238a441c) (z := 0x6ae169d9455bc72558ac75e01e5f2ab12a6a5b2118a15c9e71d178823dd68f0e667675b25756c6e40c58e81a2d9381db0e8146564723de51354e238a441c29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac2) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 62) (n := 66) (k := 128) (x := 0xaf53533698b4130c035674f9b3e06c27cb3c548d286b79f8cecf59ead0ab0fee59c94f3cb6ee3ea5729e7bb27e21021275d151e69fad3b9e56267fb72b5653716a520abfc479330f4ae4586fe0aa7f5a4c4975c6b5c91e3294c822ca38af02a843740afb30bb4b31a9455ee59feb327de2c76a1e401d03fca23d6f36b9105b18) (lo := 0xabfc479330f4ae4586fe0aa7f5a4c4975c6b5c91e3294c822ca38af02a843740afb30bb4b31a9455ee59feb327de2c76a1e401d03fca23d6f36b9105b18) (hi := 0xaf53533698b4130c035674f9b3e06c27cb3c548d286b79f8cecf59ead0ab0fee59c94f3cb6ee3ea5729e7bb27e21021275d151e69fad3b9e56267fb72b5653716a52) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0x78be1372f77a49c8b62241d3ee4e7722d957630088932d1eb92f6c6f3a9a066c341a000d126912927c891e91dca1732bdee1631b7bee26797aa2751e4497711037cf) (y := 0xabfc479330f4ae4586fe0aa7f5a4c4975c6b5c91e3294c822ca38af02a843740afb30bb4b31a9455ee59feb327de2c76a1e401d03fca23d6f36b9105b18) (z := 0xabfc479330f4ae4586fe0aa7f5a4c4975c6b5c91e3294c822ca38af02a843740afb30bb4b31a9455ee59feb327de2c76a1e401d03fca23d6f36b9105b1878be1372f77a49c8b62241d3ee4e7722d957630088932d1eb92f6c6f3a9a066c341a000d126912927c891e91dca1732bdee1631b7bee26797aa2751e4497711037cf) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 62) (n := 66) (k := 128) (x := 0xa92a5e14f49730a0cec066122e2207f806a01379eff96e1f5182440e61b257b01a19125f23780434c2841f327ce53f001095747ab247169a10997fcb300352b325a02e1c9aae55efc7126029f5b8247602523d5dfd224e8ee0227e0bdfa34e8e755d7748398d549188460d5f99cd466bc9d17a637ff069b3efbc12562dd42a60) (lo := 0x2e1c9aae55efc7126029f5b8247602523d5dfd224e8ee0227e0bdfa34e8e755d7748398d549188460d5f99cd466bc9d17a637ff069b3efbc12562dd42a60) (hi := 0xa92a5e14f49730a0cec066122e2207f806a01379eff96e1f5182440e61b257b01a19125f23780434c2841f327ce53f001095747ab247169a10997fcb300352b325a0) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0xaf53533698b4130c035674f9b3e06c27cb3c548d286b79f8cecf59ead0ab0fee59c94f3cb6ee3ea5729e7bb27e21021275d151e69fad3b9e56267fb72b5653716a52) (y := 0x2e1c9aae55efc7126029f5b8247602523d5dfd224e8ee0227e0bdfa34e8e755d7748398d549188460d5f99cd466bc9d17a637ff069b3efbc12562dd42a60) (z := 0x2e1c9aae55efc7126029f5b8247602523d5dfd224e8ee0227e0bdfa34e8e755d7748398d549188460d5f99cd466bc9d17a637ff069b3efbc12562dd42a60af53533698b4130c035674f9b3e06c27cb3c548d286b79f8cecf59ead0ab0fee59c94f3cb6ee3ea5729e7bb27e21021275d151e69fad3b9e56267fb72b5653716a52) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 62) (n := 28) (k := 90) (x := 0x4b2f18264ed8ceb103e9348c6389138e728d583b6a5b36ca58c113ac0ab5a8ec366d24167ef3e21c148c022359c2d3b258613a661a3da1482e83f7e8677927fb55b32a0e42154e2f11b54f88685bef70286a458345bcecf15c1b) (lo := 0xab5a8ec366d24167ef3e21c148c022359c2d3b258613a661a3da1482e83f7e8677927fb55b32a0e42154e2f11b54f88685bef70286a458345bcecf15c1b) (hi := 0x4b2f18264ed8ceb103e9348c6389138e728d583b6a5b36ca58c113ac) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 66) (n := 62) (k := 128) (x := 0xa92a5e14f49730a0cec066122e2207f806a01379eff96e1f5182440e61b257b01a19125f23780434c2841f327ce53f001095747ab247169a10997fcb300352b325a0) (y := 0xab5a8ec366d24167ef3e21c148c022359c2d3b258613a661a3da1482e83f7e8677927fb55b32a0e42154e2f11b54f88685bef70286a458345bcecf15c1b) (z := 0xab5a8ec366d24167ef3e21c148c022359c2d3b258613a661a3da1482e83f7e8677927fb55b32a0e42154e2f11b54f88685bef70286a458345bcecf15c1ba92a5e14f49730a0cec066122e2207f806a01379eff96e1f5182440e61b257b01a19125f23780434c2841f327ce53f001095747ab247169a10997fcb300352b325a0) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_17 : frameBytes tProof transferClaims 17 = some tFrame_17 := by
  refine frameBytes_of_parts tProof transferClaims tBody_17 17 540 [2] (by decide) tPieces_17 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 17 = 185 by decide]
    have h1 : slice tProof 185 5 = (Blob.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_left _ _ 185 5 (by decide)).trans ((slice_cat_right_eq _ _ 185 5 57 (by decide) (by decide)).trans ((slice_cat_left _ _ 57 5 (by decide)).trans (slice_packed 128 0x29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac20000021c026976a321590b1edc189cc7e45c57c4ec3cbf8dec00000014020000000000000000000000000000000000000000000000000000000000000000 57 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_17; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_17; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x6ae169d9455bc72558ac75e01e5f2ab12a6a5b2118a15c9e71d178823dd68f0e667675b25756c6e40c58e81a2d9381db0e8146564723de51354e238a441c29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac2 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0xabfc479330f4ae4586fe0aa7f5a4c4975c6b5c91e3294c822ca38af02a843740afb30bb4b31a9455ee59feb327de2c76a1e401d03fca23d6f36b9105b1878be1372f77a49c8b62241d3ee4e7722d957630088932d1eb92f6c6f3a9a066c341a000d126912927c891e91dca1732bdee1631b7bee26797aa2751e4497711037cf (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x2e1c9aae55efc7126029f5b8247602523d5dfd224e8ee0227e0bdfa34e8e755d7748398d549188460d5f99cd466bc9d17a637ff069b3efbc12562dd42a60af53533698b4130c035674f9b3e06c27cb3c548d286b79f8cecf59ead0ab0fee59c94f3cb6ee3ea5729e7bb27e21021275d151e69fad3b9e56267fb72b5653716a52 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0xab5a8ec366d24167ef3e21c148c022359c2d3b258613a661a3da1482e83f7e8677927fb55b32a0e42154e2f11b54f88685bef70286a458345bcecf15c1ba92a5e14f49730a0cec066122e2207f806a01379eff96e1f5182440e61b257b01a19125f23780434c2841f327ce53f001095747ab247169a10997fcb300352b325a0 (by decide)) (wordsOK_packed 7 0x4b2f18264ed8ceb103e9348c6389138e728d583b6a5b36ca58c113ac (by decide))))))
theorem tFrame_len_17 : (tFrame_17).length = 547 := by
  unfold tFrame_17 tBody_17
  simp [le32, Blob.Sized_size]
theorem tFrame_sig_17 :
    (tFrame_17)[0]?.getD 0 = 0 ∧ (tFrame_17)[1]?.getD 0 = 177 ∧
    (tFrame_17)[2]?.getD 0 = 2 ∧ (tFrame_17)[3]?.getD 0 = 28 ∧
    (tFrame_17)[56]?.getD 0 = 230 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_17 tBody_17
  have hpre : ([0, 177] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x6ae169d9455bc72558ac75e01e5f2ab12a6a5b2118a15c9e71d178823dd68f0e667675b25756c6e40c58e81a2d9381db0e8146564723de51354e238a441c29904a63f1c06caf91e971bd43d339d5e6a674eab9eb17ae64452a34e2ac13614eaf7f15238d668c5ae171bd188b0e0b21220301ee36609a4ed02fedaced4e424ac2 49]; decide

def tBody_18 : Bytes := ((Blob.packed 128 0x503039f915f8124e00314c123fbd397f117d944e232901d470c0d2422bda7d7978ad6cbc0abebff34583a9a243a49cec3ec2a2d276dd868a08cf387c1a415cdf4596bd7325ea4b4e1d2c29da0e56257a197223b627c44a4030b09be66b0d61b40fe5d082189824d1774be00a42f711556901c6972e7a5c24073842e85864ed1e).data ++ ((Blob.packed 128 0x72c4db2b35f104512dec51c83291e9f0110c994f0a7c958125a4251440fe3cda6159bbed02ab08b710d0a256249051754d5affc402939418485737ff028be00f432a1dda4ebe7d1613cbc4613620b1da52d825bb00a37a8728bfd4db1424bd4b0ef9986770cd03af1678c6a43277dced13ef18da2a4799ce647a552c44508790).data ++ ((Blob.packed 128 0x217c34f257b808770f268908731d853416db199d0c034cfa5511f077752b76942c64eb1822eefcea344dac685b5b571d09a48e4418447be707c4ab227fe5f3f060d92a9f3ff7d9b629b787a3191fc697156d64c2678297b7524426682f59db6273dbf1a42102a4bf46e4729c47143b4b08eb246d6fca2d526122a822388e5194).data ++ ((Blob.packed 128 0x59504faa34efaf5d3857b8886179a9507c854cbd64800aed26635c6b17abdabd3a661bbe0867d9be036c4eff6c9e918c7ec9e15f5490696c090f31330549b0e5487671eb5ce10970094678fb3d96e2212c5c632140c681b351cd57ea11062363678ce22840eff15041286804214067834ab26a2771dd97e96377a10b0f9fdefd).data ++ (Blob.packed 28 0x4f77731d52d5f6f5459d305f0342429003e58edf1d326e3b1a67c8af).data))))
def tFrame_18 : Bytes := [0, 178] ++ ([2] ++ le32 540) ++ tBody_18
theorem tPieces_18 : Sequential.pieces tProof transferClaims 18 540 = tBody_18 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 18 540 = slice x 735 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_18
  refine (((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_left _ _ 735 540 (by decide)).trans ((slice_cat_split_eq _ _ 735 540 161 379 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 735 161 351 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 351 161 95 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 95 161 33 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xb40fe5d082189824d1774be00a42f711556901c6972e7a5c24073842e85864ed1e0000021c024b2f18264ed8ceb103e9348c6389138e728d583b6a5b36ca58c113ac0ab5a8ec366d24167ef3e21c148c022359c2d3b258613a661a3da1482e83f7e8677927fb55b32a0e42154e2f11b54f88685bef70286a458345bcecf15c1b 95 33 0xb40fe5d082189824d1774be00a42f711556901c6972e7a5c24073842e85864ed1e (by decide) rfl) (slice_packed 128 0x4b0ef9986770cd03af1678c6a43277dced13ef18da2a4799ce647a552c44508790503039f915f8124e00314c123fbd397f117d944e232901d470c0d2422bda7d7978ad6cbc0abebff34583a9a243a49cec3ec2a2d276dd868a08cf387c1a415cdf4596bd7325ea4b4e1d2c29da0e56257a197223b627c44a4030b09be66b0d61 0 128 0x4b0ef9986770cd03af1678c6a43277dced13ef18da2a4799ce647a552c44508790503039f915f8124e00314c123fbd397f117d944e232901d470c0d2422bda7d7978ad6cbc0abebff34583a9a243a49cec3ec2a2d276dd868a08cf387c1a415cdf4596bd7325ea4b4e1d2c29da0e56257a197223b627c44a4030b09be66b0d61 (by decide) rfl))))) ((slice_cat_left _ _ 0 379 (by decide)).trans ((slice_cat_split_eq _ _ 0 379 256 123 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x6273dbf1a42102a4bf46e4729c47143b4b08eb246d6fca2d526122a822388e519472c4db2b35f104512dec51c83291e9f0110c994f0a7c958125a4251440fe3cda6159bbed02ab08b710d0a256249051754d5affc402939418485737ff028be00f432a1dda4ebe7d1613cbc4613620b1da52d825bb00a37a8728bfd4db1424bd 0 128 0x6273dbf1a42102a4bf46e4729c47143b4b08eb246d6fca2d526122a822388e519472c4db2b35f104512dec51c83291e9f0110c994f0a7c958125a4251440fe3cda6159bbed02ab08b710d0a256249051754d5affc402939418485737ff028be00f432a1dda4ebe7d1613cbc4613620b1da52d825bb00a37a8728bfd4db1424bd (by decide) rfl) (slice_packed 128 0x63678ce22840eff15041286804214067834ab26a2771dd97e96377a10b0f9fdefd217c34f257b808770f268908731d853416db199d0c034cfa5511f077752b76942c64eb1822eefcea344dac685b5b571d09a48e4418447be707c4ab227fe5f3f060d92a9f3ff7d9b629b787a3191fc697156d64c2678297b7524426682f59db 0 128 0x63678ce22840eff15041286804214067834ab26a2771dd97e96377a10b0f9fdefd217c34f257b808770f268908731d853416db199d0c034cfa5511f077752b76942c64eb1822eefcea344dac685b5b571d09a48e4418447be707c4ab227fe5f3f060d92a9f3ff7d9b629b787a3191fc697156d64c2678297b7524426682f59db (by decide) rfl))) ((slice_cat_left _ _ 0 123 (by decide)).trans (slice_packed 128 0x21c024f77731d52d5f6f5459d305f0342429003e58edf1d326e3b1a67c8af59504faa34efaf5d3857b8886179a9507c854cbd64800aed26635c6b17abdabd3a661bbe0867d9be036c4eff6c9e918c7ec9e15f5490696c090f31330549b0e5487671eb5ce10970094678fb3d96e2212c5c632140c681b351cd57ea110623 0 123 0x4f77731d52d5f6f5459d305f0342429003e58edf1d326e3b1a67c8af59504faa34efaf5d3857b8886179a9507c854cbd64800aed26635c6b17abdabd3a661bbe0867d9be036c4eff6c9e918c7ec9e15f5490696c090f31330549b0e5487671eb5ce10970094678fb3d96e2212c5c632140c681b351cd57ea110623 (by decide) rfl))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 95) (n := 33) (k := 128) (x := 0x4b0ef9986770cd03af1678c6a43277dced13ef18da2a4799ce647a552c44508790503039f915f8124e00314c123fbd397f117d944e232901d470c0d2422bda7d7978ad6cbc0abebff34583a9a243a49cec3ec2a2d276dd868a08cf387c1a415cdf4596bd7325ea4b4e1d2c29da0e56257a197223b627c44a4030b09be66b0d61) (lo := 0x503039f915f8124e00314c123fbd397f117d944e232901d470c0d2422bda7d7978ad6cbc0abebff34583a9a243a49cec3ec2a2d276dd868a08cf387c1a415cdf4596bd7325ea4b4e1d2c29da0e56257a197223b627c44a4030b09be66b0d61) (hi := 0x4b0ef9986770cd03af1678c6a43277dced13ef18da2a4799ce647a552c44508790) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0xb40fe5d082189824d1774be00a42f711556901c6972e7a5c24073842e85864ed1e) (y := 0x503039f915f8124e00314c123fbd397f117d944e232901d470c0d2422bda7d7978ad6cbc0abebff34583a9a243a49cec3ec2a2d276dd868a08cf387c1a415cdf4596bd7325ea4b4e1d2c29da0e56257a197223b627c44a4030b09be66b0d61) (z := 0x503039f915f8124e00314c123fbd397f117d944e232901d470c0d2422bda7d7978ad6cbc0abebff34583a9a243a49cec3ec2a2d276dd868a08cf387c1a415cdf4596bd7325ea4b4e1d2c29da0e56257a197223b627c44a4030b09be66b0d61b40fe5d082189824d1774be00a42f711556901c6972e7a5c24073842e85864ed1e) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 95) (n := 33) (k := 128) (x := 0x6273dbf1a42102a4bf46e4729c47143b4b08eb246d6fca2d526122a822388e519472c4db2b35f104512dec51c83291e9f0110c994f0a7c958125a4251440fe3cda6159bbed02ab08b710d0a256249051754d5affc402939418485737ff028be00f432a1dda4ebe7d1613cbc4613620b1da52d825bb00a37a8728bfd4db1424bd) (lo := 0x72c4db2b35f104512dec51c83291e9f0110c994f0a7c958125a4251440fe3cda6159bbed02ab08b710d0a256249051754d5affc402939418485737ff028be00f432a1dda4ebe7d1613cbc4613620b1da52d825bb00a37a8728bfd4db1424bd) (hi := 0x6273dbf1a42102a4bf46e4729c47143b4b08eb246d6fca2d526122a822388e5194) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0x4b0ef9986770cd03af1678c6a43277dced13ef18da2a4799ce647a552c44508790) (y := 0x72c4db2b35f104512dec51c83291e9f0110c994f0a7c958125a4251440fe3cda6159bbed02ab08b710d0a256249051754d5affc402939418485737ff028be00f432a1dda4ebe7d1613cbc4613620b1da52d825bb00a37a8728bfd4db1424bd) (z := 0x72c4db2b35f104512dec51c83291e9f0110c994f0a7c958125a4251440fe3cda6159bbed02ab08b710d0a256249051754d5affc402939418485737ff028be00f432a1dda4ebe7d1613cbc4613620b1da52d825bb00a37a8728bfd4db1424bd4b0ef9986770cd03af1678c6a43277dced13ef18da2a4799ce647a552c44508790) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 95) (n := 33) (k := 128) (x := 0x63678ce22840eff15041286804214067834ab26a2771dd97e96377a10b0f9fdefd217c34f257b808770f268908731d853416db199d0c034cfa5511f077752b76942c64eb1822eefcea344dac685b5b571d09a48e4418447be707c4ab227fe5f3f060d92a9f3ff7d9b629b787a3191fc697156d64c2678297b7524426682f59db) (lo := 0x217c34f257b808770f268908731d853416db199d0c034cfa5511f077752b76942c64eb1822eefcea344dac685b5b571d09a48e4418447be707c4ab227fe5f3f060d92a9f3ff7d9b629b787a3191fc697156d64c2678297b7524426682f59db) (hi := 0x63678ce22840eff15041286804214067834ab26a2771dd97e96377a10b0f9fdefd) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0x6273dbf1a42102a4bf46e4729c47143b4b08eb246d6fca2d526122a822388e5194) (y := 0x217c34f257b808770f268908731d853416db199d0c034cfa5511f077752b76942c64eb1822eefcea344dac685b5b571d09a48e4418447be707c4ab227fe5f3f060d92a9f3ff7d9b629b787a3191fc697156d64c2678297b7524426682f59db) (z := 0x217c34f257b808770f268908731d853416db199d0c034cfa5511f077752b76942c64eb1822eefcea344dac685b5b571d09a48e4418447be707c4ab227fe5f3f060d92a9f3ff7d9b629b787a3191fc697156d64c2678297b7524426682f59db6273dbf1a42102a4bf46e4729c47143b4b08eb246d6fca2d526122a822388e5194) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 95) (n := 28) (k := 123) (x := 0x4f77731d52d5f6f5459d305f0342429003e58edf1d326e3b1a67c8af59504faa34efaf5d3857b8886179a9507c854cbd64800aed26635c6b17abdabd3a661bbe0867d9be036c4eff6c9e918c7ec9e15f5490696c090f31330549b0e5487671eb5ce10970094678fb3d96e2212c5c632140c681b351cd57ea110623) (lo := 0x59504faa34efaf5d3857b8886179a9507c854cbd64800aed26635c6b17abdabd3a661bbe0867d9be036c4eff6c9e918c7ec9e15f5490696c090f31330549b0e5487671eb5ce10970094678fb3d96e2212c5c632140c681b351cd57ea110623) (hi := 0x4f77731d52d5f6f5459d305f0342429003e58edf1d326e3b1a67c8af) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 33) (n := 95) (k := 128) (x := 0x63678ce22840eff15041286804214067834ab26a2771dd97e96377a10b0f9fdefd) (y := 0x59504faa34efaf5d3857b8886179a9507c854cbd64800aed26635c6b17abdabd3a661bbe0867d9be036c4eff6c9e918c7ec9e15f5490696c090f31330549b0e5487671eb5ce10970094678fb3d96e2212c5c632140c681b351cd57ea110623) (z := 0x59504faa34efaf5d3857b8886179a9507c854cbd64800aed26635c6b17abdabd3a661bbe0867d9be036c4eff6c9e918c7ec9e15f5490696c090f31330549b0e5487671eb5ce10970094678fb3d96e2212c5c632140c681b351cd57ea11062363678ce22840eff15041286804214067834ab26a2771dd97e96377a10b0f9fdefd) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_18 : frameBytes tProof transferClaims 18 = some tFrame_18 := by
  refine frameBytes_of_parts tProof transferClaims tBody_18 18 540 [2] (by decide) tPieces_18 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 18 = 730 by decide]
    have h1 : slice tProof 730 5 = (Blob.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_left _ _ 730 5 (by decide)).trans ((slice_cat_right_eq _ _ 730 5 346 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 346 5 90 (by decide) (by decide)).trans ((slice_cat_left _ _ 90 5 (by decide)).trans (slice_packed 128 0xb40fe5d082189824d1774be00a42f711556901c6972e7a5c24073842e85864ed1e0000021c024b2f18264ed8ceb103e9348c6389138e728d583b6a5b36ca58c113ac0ab5a8ec366d24167ef3e21c148c022359c2d3b258613a661a3da1482e83f7e8677927fb55b32a0e42154e2f11b54f88685bef70286a458345bcecf15c1b 90 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_18; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_18; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x503039f915f8124e00314c123fbd397f117d944e232901d470c0d2422bda7d7978ad6cbc0abebff34583a9a243a49cec3ec2a2d276dd868a08cf387c1a415cdf4596bd7325ea4b4e1d2c29da0e56257a197223b627c44a4030b09be66b0d61b40fe5d082189824d1774be00a42f711556901c6972e7a5c24073842e85864ed1e (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x72c4db2b35f104512dec51c83291e9f0110c994f0a7c958125a4251440fe3cda6159bbed02ab08b710d0a256249051754d5affc402939418485737ff028be00f432a1dda4ebe7d1613cbc4613620b1da52d825bb00a37a8728bfd4db1424bd4b0ef9986770cd03af1678c6a43277dced13ef18da2a4799ce647a552c44508790 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x217c34f257b808770f268908731d853416db199d0c034cfa5511f077752b76942c64eb1822eefcea344dac685b5b571d09a48e4418447be707c4ab227fe5f3f060d92a9f3ff7d9b629b787a3191fc697156d64c2678297b7524426682f59db6273dbf1a42102a4bf46e4729c47143b4b08eb246d6fca2d526122a822388e5194 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x59504faa34efaf5d3857b8886179a9507c854cbd64800aed26635c6b17abdabd3a661bbe0867d9be036c4eff6c9e918c7ec9e15f5490696c090f31330549b0e5487671eb5ce10970094678fb3d96e2212c5c632140c681b351cd57ea11062363678ce22840eff15041286804214067834ab26a2771dd97e96377a10b0f9fdefd (by decide)) (wordsOK_packed 7 0x4f77731d52d5f6f5459d305f0342429003e58edf1d326e3b1a67c8af (by decide))))))
theorem tFrame_len_18 : (tFrame_18).length = 547 := by
  unfold tFrame_18 tBody_18
  simp [le32, Blob.Sized_size]
theorem tFrame_sig_18 :
    (tFrame_18)[0]?.getD 0 = 0 ∧ (tFrame_18)[1]?.getD 0 = 178 ∧
    (tFrame_18)[2]?.getD 0 = 2 ∧ (tFrame_18)[3]?.getD 0 = 28 ∧
    (tFrame_18)[56]?.getD 0 = 37 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_18 tBody_18
  have hpre : ([0, 178] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x503039f915f8124e00314c123fbd397f117d944e232901d470c0d2422bda7d7978ad6cbc0abebff34583a9a243a49cec3ec2a2d276dd868a08cf387c1a415cdf4596bd7325ea4b4e1d2c29da0e56257a197223b627c44a4030b09be66b0d61b40fe5d082189824d1774be00a42f711556901c6972e7a5c24073842e85864ed1e 49]; decide

def tBody_19 : Bytes := ((Blob.packed 128 0x3ad47ac058fbe1584ddd720433b26c062d6ee918564f2c284a25720d0a92539314db26b754ef2546508e3e86698b3d7653e8ffed7c9226351724d0fb5cb409915a976cde0f707b1a4bef82b07c28c0ec57c7b2495a6fb74c1cd2d78b196a42a255cc40fe163181fb3508bdc93c179de201c29a655de6a59d3eb121565f3cb690).data ++ ((Blob.packed 128 0x163db2194d1a0d090b322c715de5d35822391c544119d2ff47cdf9276ef3d37011b2b41c049108ee1587e7f45a8a9973035cee83753244db100441ab2e70dbe94ed366582578225a7e220f755739ba207eed5c746a2e9b172879c8de4d80fdb103db5c420844010c0505b2a13796099a3e2b186a5a2198102bc59c5d5ba9a4c1).data ++ ((Blob.packed 128 0x34a385925c731ef117e2ac2b47ac1f2d7f371c975e43bc8408b26c5804c806ca043601d966ce1c771d3b55e03312329b5690828024d2a5222302c3e5625aa14e7b2e5d71313434be3159238d79eae53634c07ba53efeb84431e93eef06206fc464a42f334b3cddbf223685887021089818e15d6f4c4ce743241b2eed18ce2058).data ++ ((Blob.packed 128 0x2d1b3c524486bf6507beee375daf70f7631212f3010f96b767c35e56d63a6b9391fe88902f90b2d0aa035ff54d06d16239849851e19429e6cd24f8739fef18c2ad492b47c82a7e5419a27107405e83360cb508805dd88943600a2244614fb8d26d5a0c40a81e70c719c9d4e5c865f495fcac89c1106085308d691542ad46cb1).data ++ (Blob.packed 28 0x35572ab27ba48b422ce67dac271c590f09d58ac2139f0f155af45a10).data))))
def tFrame_19 : Bytes := [0, 179] ++ ([2] ++ le32 540) ++ tBody_19
theorem tPieces_19 : Sequential.pieces tProof transferClaims 19 540 = tBody_19 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 19 540 = slice x 1280 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_19
  refine (((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_left _ _ 1280 540 (by decide)).trans ((slice_cat_right_eq _ _ 1280 540 384 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 384 540 128 412 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 384 128 128 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 128 128 0 (by decide) (by decide)).trans (slice_packed 128 0x3ad47ac058fbe1584ddd720433b26c062d6ee918564f2c284a25720d0a92539314db26b754ef2546508e3e86698b3d7653e8ffed7c9226351724d0fb5cb409915a976cde0f707b1a4bef82b07c28c0ec57c7b2495a6fb74c1cd2d78b196a42a255cc40fe163181fb3508bdc93c179de201c29a655de6a59d3eb121565f3cb690 0 128 0x3ad47ac058fbe1584ddd720433b26c062d6ee918564f2c284a25720d0a92539314db26b754ef2546508e3e86698b3d7653e8ffed7c9226351724d0fb5cb409915a976cde0f707b1a4bef82b07c28c0ec57c7b2495a6fb74c1cd2d78b196a42a255cc40fe163181fb3508bdc93c179de201c29a655de6a59d3eb121565f3cb690 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 412 256 156 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x163db2194d1a0d090b322c715de5d35822391c544119d2ff47cdf9276ef3d37011b2b41c049108ee1587e7f45a8a9973035cee83753244db100441ab2e70dbe94ed366582578225a7e220f755739ba207eed5c746a2e9b172879c8de4d80fdb103db5c420844010c0505b2a13796099a3e2b186a5a2198102bc59c5d5ba9a4c1 0 128 0x163db2194d1a0d090b322c715de5d35822391c544119d2ff47cdf9276ef3d37011b2b41c049108ee1587e7f45a8a9973035cee83753244db100441ab2e70dbe94ed366582578225a7e220f755739ba207eed5c746a2e9b172879c8de4d80fdb103db5c420844010c0505b2a13796099a3e2b186a5a2198102bc59c5d5ba9a4c1 (by decide) rfl) (slice_packed 128 0x34a385925c731ef117e2ac2b47ac1f2d7f371c975e43bc8408b26c5804c806ca043601d966ce1c771d3b55e03312329b5690828024d2a5222302c3e5625aa14e7b2e5d71313434be3159238d79eae53634c07ba53efeb84431e93eef06206fc464a42f334b3cddbf223685887021089818e15d6f4c4ce743241b2eed18ce2058 0 128 0x34a385925c731ef117e2ac2b47ac1f2d7f371c975e43bc8408b26c5804c806ca043601d966ce1c771d3b55e03312329b5690828024d2a5222302c3e5625aa14e7b2e5d71313434be3159238d79eae53634c07ba53efeb84431e93eef06206fc464a42f334b3cddbf223685887021089818e15d6f4c4ce743241b2eed18ce2058 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 156 128 28 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x2d1b3c524486bf6507beee375daf70f7631212f3010f96b767c35e56d63a6b9391fe88902f90b2d0aa035ff54d06d16239849851e19429e6cd24f8739fef18c2ad492b47c82a7e5419a27107405e83360cb508805dd88943600a2244614fb8d26d5a0c40a81e70c719c9d4e5c865f495fcac89c1106085308d691542ad46cb1 0 128 0x2d1b3c524486bf6507beee375daf70f7631212f3010f96b767c35e56d63a6b9391fe88902f90b2d0aa035ff54d06d16239849851e19429e6cd24f8739fef18c2ad492b47c82a7e5419a27107405e83360cb508805dd88943600a2244614fb8d26d5a0c40a81e70c719c9d4e5c865f495fcac89c1106085308d691542ad46cb1 (by decide) rfl) (slice_packed 128 0xcff0027adcc53b1168cd1c5244df8c32187c9333db535c1cb8d45427aa94972b30520b7a9e75f14f98a25a4eb112c00f97e9f1454b557a0f733dab502aed8e4410510c6be75ddf3d3e5ac44a7d133e36e87f256af414052a01e5207dccd58f0000021c0235572ab27ba48b422ce67dac271c590f09d58ac2139f0f155af45a10 0 28 0x35572ab27ba48b422ce67dac271c590f09d58ac2139f0f155af45a10 (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  try rfl
theorem tFrameBytes_19 : frameBytes tProof transferClaims 19 = some tFrame_19 := by
  refine frameBytes_of_parts tProof transferClaims tBody_19 19 540 [2] (by decide) tPieces_19 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 19 = 1275 by decide]
    have h1 : slice tProof 1275 5 = (Blob.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_left _ _ 1275 5 (by decide)).trans ((slice_cat_right_eq _ _ 1275 5 379 (by decide) (by decide)).trans ((slice_cat_left _ _ 379 5 (by decide)).trans ((slice_cat_right_eq _ _ 379 5 123 (by decide) (by decide)).trans ((slice_cat_left _ _ 123 5 (by decide)).trans (slice_packed 128 0x21c024f77731d52d5f6f5459d305f0342429003e58edf1d326e3b1a67c8af59504faa34efaf5d3857b8886179a9507c854cbd64800aed26635c6b17abdabd3a661bbe0867d9be036c4eff6c9e918c7ec9e15f5490696c090f31330549b0e5487671eb5ce10970094678fb3d96e2212c5c632140c681b351cd57ea110623 123 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_19; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_19; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x3ad47ac058fbe1584ddd720433b26c062d6ee918564f2c284a25720d0a92539314db26b754ef2546508e3e86698b3d7653e8ffed7c9226351724d0fb5cb409915a976cde0f707b1a4bef82b07c28c0ec57c7b2495a6fb74c1cd2d78b196a42a255cc40fe163181fb3508bdc93c179de201c29a655de6a59d3eb121565f3cb690 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x163db2194d1a0d090b322c715de5d35822391c544119d2ff47cdf9276ef3d37011b2b41c049108ee1587e7f45a8a9973035cee83753244db100441ab2e70dbe94ed366582578225a7e220f755739ba207eed5c746a2e9b172879c8de4d80fdb103db5c420844010c0505b2a13796099a3e2b186a5a2198102bc59c5d5ba9a4c1 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x34a385925c731ef117e2ac2b47ac1f2d7f371c975e43bc8408b26c5804c806ca043601d966ce1c771d3b55e03312329b5690828024d2a5222302c3e5625aa14e7b2e5d71313434be3159238d79eae53634c07ba53efeb84431e93eef06206fc464a42f334b3cddbf223685887021089818e15d6f4c4ce743241b2eed18ce2058 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x2d1b3c524486bf6507beee375daf70f7631212f3010f96b767c35e56d63a6b9391fe88902f90b2d0aa035ff54d06d16239849851e19429e6cd24f8739fef18c2ad492b47c82a7e5419a27107405e83360cb508805dd88943600a2244614fb8d26d5a0c40a81e70c719c9d4e5c865f495fcac89c1106085308d691542ad46cb1 (by decide)) (wordsOK_packed 7 0x35572ab27ba48b422ce67dac271c590f09d58ac2139f0f155af45a10 (by decide))))))
theorem tFrame_len_19 : (tFrame_19).length = 547 := by
  unfold tFrame_19 tBody_19
  simp [le32, Blob.Sized_size]
theorem tFrame_sig_19 :
    (tFrame_19)[0]?.getD 0 = 0 ∧ (tFrame_19)[1]?.getD 0 = 179 ∧
    (tFrame_19)[2]?.getD 0 = 2 ∧ (tFrame_19)[3]?.getD 0 = 28 ∧
    (tFrame_19)[56]?.getD 0 = 192 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_19 tBody_19
  have hpre : ([0, 179] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x3ad47ac058fbe1584ddd720433b26c062d6ee918564f2c284a25720d0a92539314db26b754ef2546508e3e86698b3d7653e8ffed7c9226351724d0fb5cb409915a976cde0f707b1a4bef82b07c28c0ec57c7b2495a6fb74c1cd2d78b196a42a255cc40fe163181fb3508bdc93c179de201c29a655de6a59d3eb121565f3cb690 49]; decide

def tBody_20 : Bytes := ((Blob.packed 128 0x6425ae4b73e8e8b44cfebdf63ef76313409a98622beb01235f15eee001afa4d829cff0027adcc53b1168cd1c5244df8c32187c9333db535c1cb8d45427aa94972b30520b7a9e75f14f98a25a4eb112c00f97e9f1454b557a0f733dab502aed8e4410510c6be75ddf3d3e5ac44a7d133e36e87f256af414052a01e5207dccd58f).data ++ ((Blob.packed 128 0x2c6e3d7115898b71545fdc552014169c705a47a218c338f15c64fc802d2937da0dd1cb191e60bb8635ab58d04a8ce43864318cca40d52feb6b241a801cd234481bd5e9b5247f3ed42aa5777e2737ebd429b4c42339c151234cd1e331660d899042feaabd7f640112787315da4950c6b51874c96b1630ccd65c46354717e2d137).data ++ ((Blob.packed 128 0x25f89746300c0a590bef5f337d72b5de585ab39402e8eec00c4805385dbc2f9351e62796068850d81bd4c74213c618ab6af2612c06ae3b937df8bd9131149a6314918d865f4123dc06cd087c58280df31f02ce61094ec43e2a1025fe3d35b1035fa831bc02db2a177f46f8c76f1a4e254a4be2b07af9c889609f41cd4dd73e6b).data ++ ((Blob.packed 128 0x1cfc766433d92f0b429b20e00e2e68dd3b24f142061e5a757bf388721d6caa771fd4632752ba29df59fadb5463ebee7406a2ac23592c0d3a02b189482d52a59a36a2d7e0255caf220a3d8a8835360a125a929a735516cafd0290dbfa6d37ee074deb584c1b3d305b02fe2e834143a86e712a064536ebf9523b19e5a13f84b043).data ++ (Blob.packed 28 0x3cc03b9d30f34cf24513b63d58ce715c61fa1d0e24a5c736761f7fbc).data))))
def tFrame_20 : Bytes := [0, 180] ++ ([2] ++ le32 540) ++ tBody_20
theorem tPieces_20 : Sequential.pieces tProof transferClaims 20 540 = tBody_20 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 20 540 = slice x 1825 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_20
  refine (((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_left _ _ 1825 540 (by decide)).trans ((slice_cat_split_eq _ _ 1825 540 95 445 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 1825 95 929 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 929 95 417 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 417 95 161 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 161 95 33 (by decide) (by decide)).trans (slice_packed 128 0xcff0027adcc53b1168cd1c5244df8c32187c9333db535c1cb8d45427aa94972b30520b7a9e75f14f98a25a4eb112c00f97e9f1454b557a0f733dab502aed8e4410510c6be75ddf3d3e5ac44a7d133e36e87f256af414052a01e5207dccd58f0000021c0235572ab27ba48b422ce67dac271c590f09d58ac2139f0f155af45a10 33 95 0xcff0027adcc53b1168cd1c5244df8c32187c9333db535c1cb8d45427aa94972b30520b7a9e75f14f98a25a4eb112c00f97e9f1454b557a0f733dab502aed8e4410510c6be75ddf3d3e5ac44a7d133e36e87f256af414052a01e5207dccd58f (by decide) rfl))))) ((slice_cat_left _ _ 0 445 (by decide)).trans ((slice_cat_left _ _ 0 445 (by decide)).trans ((slice_cat_split_eq _ _ 0 445 256 189 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xd1cb191e60bb8635ab58d04a8ce43864318cca40d52feb6b241a801cd234481bd5e9b5247f3ed42aa5777e2737ebd429b4c42339c151234cd1e331660d899042feaabd7f640112787315da4950c6b51874c96b1630ccd65c46354717e2d1376425ae4b73e8e8b44cfebdf63ef76313409a98622beb01235f15eee001afa4d829 0 128 0xd1cb191e60bb8635ab58d04a8ce43864318cca40d52feb6b241a801cd234481bd5e9b5247f3ed42aa5777e2737ebd429b4c42339c151234cd1e331660d899042feaabd7f640112787315da4950c6b51874c96b1630ccd65c46354717e2d1376425ae4b73e8e8b44cfebdf63ef76313409a98622beb01235f15eee001afa4d829 (by decide) rfl) (slice_packed 128 0xe62796068850d81bd4c74213c618ab6af2612c06ae3b937df8bd9131149a6314918d865f4123dc06cd087c58280df31f02ce61094ec43e2a1025fe3d35b1035fa831bc02db2a177f46f8c76f1a4e254a4be2b07af9c889609f41cd4dd73e6b2c6e3d7115898b71545fdc552014169c705a47a218c338f15c64fc802d2937da0d 0 128 0xe62796068850d81bd4c74213c618ab6af2612c06ae3b937df8bd9131149a6314918d865f4123dc06cd087c58280df31f02ce61094ec43e2a1025fe3d35b1035fa831bc02db2a177f46f8c76f1a4e254a4be2b07af9c889609f41cd4dd73e6b2c6e3d7115898b71545fdc552014169c705a47a218c338f15c64fc802d2937da0d (by decide) rfl))) ((slice_cat_split_eq _ _ 0 189 128 61 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xd4632752ba29df59fadb5463ebee7406a2ac23592c0d3a02b189482d52a59a36a2d7e0255caf220a3d8a8835360a125a929a735516cafd0290dbfa6d37ee074deb584c1b3d305b02fe2e834143a86e712a064536ebf9523b19e5a13f84b04325f89746300c0a590bef5f337d72b5de585ab39402e8eec00c4805385dbc2f9351 0 128 0xd4632752ba29df59fadb5463ebee7406a2ac23592c0d3a02b189482d52a59a36a2d7e0255caf220a3d8a8835360a125a929a735516cafd0290dbfa6d37ee074deb584c1b3d305b02fe2e834143a86e712a064536ebf9523b19e5a13f84b04325f89746300c0a590bef5f337d72b5de585ab39402e8eec00c4805385dbc2f9351 (by decide) rfl) (slice_packed 128 0xc64630d9375773d7f2f813335ee1719b048c50e359a063b80f774804ff7902c6780b61e17c8b72c109362e684e28561b172f143ceb011174fdf36deaa8a90000021c023cc03b9d30f34cf24513b63d58ce715c61fa1d0e24a5c736761f7fbc1cfc766433d92f0b429b20e00e2e68dd3b24f142061e5a757bf388721d6caa771f 0 61 0x3cc03b9d30f34cf24513b63d58ce715c61fa1d0e24a5c736761f7fbc1cfc766433d92f0b429b20e00e2e68dd3b24f142061e5a757bf388721d6caa771f (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 33) (n := 95) (k := 128) (x := 0xd1cb191e60bb8635ab58d04a8ce43864318cca40d52feb6b241a801cd234481bd5e9b5247f3ed42aa5777e2737ebd429b4c42339c151234cd1e331660d899042feaabd7f640112787315da4950c6b51874c96b1630ccd65c46354717e2d1376425ae4b73e8e8b44cfebdf63ef76313409a98622beb01235f15eee001afa4d829) (lo := 0x6425ae4b73e8e8b44cfebdf63ef76313409a98622beb01235f15eee001afa4d829) (hi := 0xd1cb191e60bb8635ab58d04a8ce43864318cca40d52feb6b241a801cd234481bd5e9b5247f3ed42aa5777e2737ebd429b4c42339c151234cd1e331660d899042feaabd7f640112787315da4950c6b51874c96b1630ccd65c46354717e2d137) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0xcff0027adcc53b1168cd1c5244df8c32187c9333db535c1cb8d45427aa94972b30520b7a9e75f14f98a25a4eb112c00f97e9f1454b557a0f733dab502aed8e4410510c6be75ddf3d3e5ac44a7d133e36e87f256af414052a01e5207dccd58f) (y := 0x6425ae4b73e8e8b44cfebdf63ef76313409a98622beb01235f15eee001afa4d829) (z := 0x6425ae4b73e8e8b44cfebdf63ef76313409a98622beb01235f15eee001afa4d829cff0027adcc53b1168cd1c5244df8c32187c9333db535c1cb8d45427aa94972b30520b7a9e75f14f98a25a4eb112c00f97e9f1454b557a0f733dab502aed8e4410510c6be75ddf3d3e5ac44a7d133e36e87f256af414052a01e5207dccd58f) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 33) (n := 95) (k := 128) (x := 0xe62796068850d81bd4c74213c618ab6af2612c06ae3b937df8bd9131149a6314918d865f4123dc06cd087c58280df31f02ce61094ec43e2a1025fe3d35b1035fa831bc02db2a177f46f8c76f1a4e254a4be2b07af9c889609f41cd4dd73e6b2c6e3d7115898b71545fdc552014169c705a47a218c338f15c64fc802d2937da0d) (lo := 0x2c6e3d7115898b71545fdc552014169c705a47a218c338f15c64fc802d2937da0d) (hi := 0xe62796068850d81bd4c74213c618ab6af2612c06ae3b937df8bd9131149a6314918d865f4123dc06cd087c58280df31f02ce61094ec43e2a1025fe3d35b1035fa831bc02db2a177f46f8c76f1a4e254a4be2b07af9c889609f41cd4dd73e6b) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0xd1cb191e60bb8635ab58d04a8ce43864318cca40d52feb6b241a801cd234481bd5e9b5247f3ed42aa5777e2737ebd429b4c42339c151234cd1e331660d899042feaabd7f640112787315da4950c6b51874c96b1630ccd65c46354717e2d137) (y := 0x2c6e3d7115898b71545fdc552014169c705a47a218c338f15c64fc802d2937da0d) (z := 0x2c6e3d7115898b71545fdc552014169c705a47a218c338f15c64fc802d2937da0dd1cb191e60bb8635ab58d04a8ce43864318cca40d52feb6b241a801cd234481bd5e9b5247f3ed42aa5777e2737ebd429b4c42339c151234cd1e331660d899042feaabd7f640112787315da4950c6b51874c96b1630ccd65c46354717e2d137) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 33) (n := 95) (k := 128) (x := 0xd4632752ba29df59fadb5463ebee7406a2ac23592c0d3a02b189482d52a59a36a2d7e0255caf220a3d8a8835360a125a929a735516cafd0290dbfa6d37ee074deb584c1b3d305b02fe2e834143a86e712a064536ebf9523b19e5a13f84b04325f89746300c0a590bef5f337d72b5de585ab39402e8eec00c4805385dbc2f9351) (lo := 0x25f89746300c0a590bef5f337d72b5de585ab39402e8eec00c4805385dbc2f9351) (hi := 0xd4632752ba29df59fadb5463ebee7406a2ac23592c0d3a02b189482d52a59a36a2d7e0255caf220a3d8a8835360a125a929a735516cafd0290dbfa6d37ee074deb584c1b3d305b02fe2e834143a86e712a064536ebf9523b19e5a13f84b043) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0xe62796068850d81bd4c74213c618ab6af2612c06ae3b937df8bd9131149a6314918d865f4123dc06cd087c58280df31f02ce61094ec43e2a1025fe3d35b1035fa831bc02db2a177f46f8c76f1a4e254a4be2b07af9c889609f41cd4dd73e6b) (y := 0x25f89746300c0a590bef5f337d72b5de585ab39402e8eec00c4805385dbc2f9351) (z := 0x25f89746300c0a590bef5f337d72b5de585ab39402e8eec00c4805385dbc2f9351e62796068850d81bd4c74213c618ab6af2612c06ae3b937df8bd9131149a6314918d865f4123dc06cd087c58280df31f02ce61094ec43e2a1025fe3d35b1035fa831bc02db2a177f46f8c76f1a4e254a4be2b07af9c889609f41cd4dd73e6b) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 33) (n := 28) (k := 61) (x := 0x3cc03b9d30f34cf24513b63d58ce715c61fa1d0e24a5c736761f7fbc1cfc766433d92f0b429b20e00e2e68dd3b24f142061e5a757bf388721d6caa771f) (lo := 0x1cfc766433d92f0b429b20e00e2e68dd3b24f142061e5a757bf388721d6caa771f) (hi := 0x3cc03b9d30f34cf24513b63d58ce715c61fa1d0e24a5c736761f7fbc) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 95) (n := 33) (k := 128) (x := 0xd4632752ba29df59fadb5463ebee7406a2ac23592c0d3a02b189482d52a59a36a2d7e0255caf220a3d8a8835360a125a929a735516cafd0290dbfa6d37ee074deb584c1b3d305b02fe2e834143a86e712a064536ebf9523b19e5a13f84b043) (y := 0x1cfc766433d92f0b429b20e00e2e68dd3b24f142061e5a757bf388721d6caa771f) (z := 0x1cfc766433d92f0b429b20e00e2e68dd3b24f142061e5a757bf388721d6caa771fd4632752ba29df59fadb5463ebee7406a2ac23592c0d3a02b189482d52a59a36a2d7e0255caf220a3d8a8835360a125a929a735516cafd0290dbfa6d37ee074deb584c1b3d305b02fe2e834143a86e712a064536ebf9523b19e5a13f84b043) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_20 : frameBytes tProof transferClaims 20 = some tFrame_20 := by
  refine frameBytes_of_parts tProof transferClaims tBody_20 20 540 [2] (by decide) tPieces_20 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 20 = 1820 by decide]
    have h1 : slice tProof 1820 5 = (Blob.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_left _ _ 1820 5 (by decide)).trans ((slice_cat_right_eq _ _ 1820 5 924 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 924 5 412 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 412 5 156 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 156 5 28 (by decide) (by decide)).trans (slice_packed 128 0xcff0027adcc53b1168cd1c5244df8c32187c9333db535c1cb8d45427aa94972b30520b7a9e75f14f98a25a4eb112c00f97e9f1454b557a0f733dab502aed8e4410510c6be75ddf3d3e5ac44a7d133e36e87f256af414052a01e5207dccd58f0000021c0235572ab27ba48b422ce67dac271c590f09d58ac2139f0f155af45a10 28 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_20; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_20; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x6425ae4b73e8e8b44cfebdf63ef76313409a98622beb01235f15eee001afa4d829cff0027adcc53b1168cd1c5244df8c32187c9333db535c1cb8d45427aa94972b30520b7a9e75f14f98a25a4eb112c00f97e9f1454b557a0f733dab502aed8e4410510c6be75ddf3d3e5ac44a7d133e36e87f256af414052a01e5207dccd58f (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x2c6e3d7115898b71545fdc552014169c705a47a218c338f15c64fc802d2937da0dd1cb191e60bb8635ab58d04a8ce43864318cca40d52feb6b241a801cd234481bd5e9b5247f3ed42aa5777e2737ebd429b4c42339c151234cd1e331660d899042feaabd7f640112787315da4950c6b51874c96b1630ccd65c46354717e2d137 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x25f89746300c0a590bef5f337d72b5de585ab39402e8eec00c4805385dbc2f9351e62796068850d81bd4c74213c618ab6af2612c06ae3b937df8bd9131149a6314918d865f4123dc06cd087c58280df31f02ce61094ec43e2a1025fe3d35b1035fa831bc02db2a177f46f8c76f1a4e254a4be2b07af9c889609f41cd4dd73e6b (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x1cfc766433d92f0b429b20e00e2e68dd3b24f142061e5a757bf388721d6caa771fd4632752ba29df59fadb5463ebee7406a2ac23592c0d3a02b189482d52a59a36a2d7e0255caf220a3d8a8835360a125a929a735516cafd0290dbfa6d37ee074deb584c1b3d305b02fe2e834143a86e712a064536ebf9523b19e5a13f84b043 (by decide)) (wordsOK_packed 7 0x3cc03b9d30f34cf24513b63d58ce715c61fa1d0e24a5c736761f7fbc (by decide))))))
theorem tFrame_len_20 : (tFrame_20).length = 547 := by
  unfold tFrame_20 tBody_20
  simp [le32, Blob.Sized_size]
theorem tFrame_sig_20 :
    (tFrame_20)[0]?.getD 0 = 0 ∧ (tFrame_20)[1]?.getD 0 = 180 ∧
    (tFrame_20)[2]?.getD 0 = 2 ∧ (tFrame_20)[3]?.getD 0 = 28 ∧
    (tFrame_20)[56]?.getD 0 = 18 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_20 tBody_20
  have hpre : ([0, 180] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x6425ae4b73e8e8b44cfebdf63ef76313409a98622beb01235f15eee001afa4d829cff0027adcc53b1168cd1c5244df8c32187c9333db535c1cb8d45427aa94972b30520b7a9e75f14f98a25a4eb112c00f97e9f1454b557a0f733dab502aed8e4410510c6be75ddf3d3e5ac44a7d133e36e87f256af414052a01e5207dccd58f 49]; decide

def tBody_21 : Bytes := ((Blob.packed 128 0x7bd6dfe44d0dfa3858dddda81595050852d4f41543244ac7352b292b4ca90b7c56974a6c604fb12d4537ae59763db0ce708eeee3290388b6095c3780737859b868bdc64630d9375773d7f2f813335ee1719b048c50e359a063b80f774804ff7902c6780b61e17c8b72c109362e684e28561b172f143ceb011174fdf36deaa8a9).data ++ ((Blob.packed 128 0x4636fb3b10c25f3433c9d60c31b415f66df8acbf39f0259d7da1e42b25c88eb721557d400cee0ff77b05e6f62deacdf909dce3aa4a1206884216fcde7655e5e34eb3e3ae358ee3d634127e0611704b324b840d9013ff347f3d589d017e9a2c56748f376d59e453f302d9d2fd3c3bb522405de4bf17fcb323607b3978302183c3).data ++ ((Blob.packed 128 0x208ddcd644602aee125bf54711b8aaec42c6346658810e92641ee0fd0865da193ae3303f1bed78c07196ff7920c1a1d15e2238eb6f86b8b81018d7f53e168e9e742e032735c2f9bc2b4e326a378c259106a724ae6bf219b9566ad6a16a06d97554cbb03c3f3f68f64ed9cd517d33eaa451d5f0377ca83451140fcb7e18ff5858).data ++ ((Blob.packed 128 0x173bfaca11a92472478a492a24762d040136ecdd7a4ee85f381eeb0f555b4c4834b3d67d6387ece1010b019f2ef4df640e51907f19cda15553e720d13a1c66fe0f785c033a30e9ed3a5ce0334158678e0874aca01355d04b35b0a98f6e301de925a4eef4274142094f29cd471111f0e97b3ef73f0608a81a29af53a27117ebb9).data ++ (Blob.packed 28 0x78f489bc7898441e7ce80b4b1989403b57910b923188bc7c0fe0c050).data))))
def tFrame_21 : Bytes := [0, 181] ++ ([2] ++ le32 540) ++ tBody_21
theorem tPieces_21 : Sequential.pieces tProof transferClaims 21 540 = tBody_21 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 21 540 = slice x 2370 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_21
  refine (((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_left _ _ 2370 540 (by decide)).trans ((slice_cat_right_eq _ _ 2370 540 450 (by decide) (by decide)).trans ((slice_cat_left _ _ 450 540 (by decide)).trans ((slice_cat_split_eq _ _ 450 540 62 478 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 450 62 194 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 194 62 66 (by decide) (by decide)).trans (slice_packed 128 0xc64630d9375773d7f2f813335ee1719b048c50e359a063b80f774804ff7902c6780b61e17c8b72c109362e684e28561b172f143ceb011174fdf36deaa8a90000021c023cc03b9d30f34cf24513b63d58ce715c61fa1d0e24a5c736761f7fbc1cfc766433d92f0b429b20e00e2e68dd3b24f142061e5a757bf388721d6caa771f 66 62 0xc64630d9375773d7f2f813335ee1719b048c50e359a063b80f774804ff7902c6780b61e17c8b72c109362e684e28561b172f143ceb011174fdf36deaa8a9 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 478 256 222 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xe3ae358ee3d634127e0611704b324b840d9013ff347f3d589d017e9a2c56748f376d59e453f302d9d2fd3c3bb522405de4bf17fcb323607b3978302183c37bd6dfe44d0dfa3858dddda81595050852d4f41543244ac7352b292b4ca90b7c56974a6c604fb12d4537ae59763db0ce708eeee3290388b6095c3780737859b868bd 0 128 0xe3ae358ee3d634127e0611704b324b840d9013ff347f3d589d017e9a2c56748f376d59e453f302d9d2fd3c3bb522405de4bf17fcb323607b3978302183c37bd6dfe44d0dfa3858dddda81595050852d4f41543244ac7352b292b4ca90b7c56974a6c604fb12d4537ae59763db0ce708eeee3290388b6095c3780737859b868bd (by decide) rfl) (slice_packed 128 0x32735c2f9bc2b4e326a378c259106a724ae6bf219b9566ad6a16a06d97554cbb03c3f3f68f64ed9cd517d33eaa451d5f0377ca83451140fcb7e18ff58584636fb3b10c25f3433c9d60c31b415f66df8acbf39f0259d7da1e42b25c88eb721557d400cee0ff77b05e6f62deacdf909dce3aa4a1206884216fcde7655e5e34eb3 0 128 0x32735c2f9bc2b4e326a378c259106a724ae6bf219b9566ad6a16a06d97554cbb03c3f3f68f64ed9cd517d33eaa451d5f0377ca83451140fcb7e18ff58584636fb3b10c25f3433c9d60c31b415f66df8acbf39f0259d7da1e42b25c88eb721557d400cee0ff77b05e6f62deacdf909dce3aa4a1206884216fcde7655e5e34eb3 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 222 128 94 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x5c033a30e9ed3a5ce0334158678e0874aca01355d04b35b0a98f6e301de925a4eef4274142094f29cd471111f0e97b3ef73f0608a81a29af53a27117ebb9208ddcd644602aee125bf54711b8aaec42c6346658810e92641ee0fd0865da193ae3303f1bed78c07196ff7920c1a1d15e2238eb6f86b8b81018d7f53e168e9e742e 0 128 0x5c033a30e9ed3a5ce0334158678e0874aca01355d04b35b0a98f6e301de925a4eef4274142094f29cd471111f0e97b3ef73f0608a81a29af53a27117ebb9208ddcd644602aee125bf54711b8aaec42c6346658810e92641ee0fd0865da193ae3303f1bed78c07196ff7920c1a1d15e2238eb6f86b8b81018d7f53e168e9e742e (by decide) rfl) (slice_packed 128 0x4d3f470b6170e6e156516992813f1cf48b5c4f625e4d2872f9211e59410000021c0278f489bc7898441e7ce80b4b1989403b57910b923188bc7c0fe0c050173bfaca11a92472478a492a24762d040136ecdd7a4ee85f381eeb0f555b4c4834b3d67d6387ece1010b019f2ef4df640e51907f19cda15553e720d13a1c66fe0f78 0 94 0x78f489bc7898441e7ce80b4b1989403b57910b923188bc7c0fe0c050173bfaca11a92472478a492a24762d040136ecdd7a4ee85f381eeb0f555b4c4834b3d67d6387ece1010b019f2ef4df640e51907f19cda15553e720d13a1c66fe0f78 (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 66) (n := 62) (k := 128) (x := 0xe3ae358ee3d634127e0611704b324b840d9013ff347f3d589d017e9a2c56748f376d59e453f302d9d2fd3c3bb522405de4bf17fcb323607b3978302183c37bd6dfe44d0dfa3858dddda81595050852d4f41543244ac7352b292b4ca90b7c56974a6c604fb12d4537ae59763db0ce708eeee3290388b6095c3780737859b868bd) (lo := 0x7bd6dfe44d0dfa3858dddda81595050852d4f41543244ac7352b292b4ca90b7c56974a6c604fb12d4537ae59763db0ce708eeee3290388b6095c3780737859b868bd) (hi := 0xe3ae358ee3d634127e0611704b324b840d9013ff347f3d589d017e9a2c56748f376d59e453f302d9d2fd3c3bb522405de4bf17fcb323607b3978302183c3) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0xc64630d9375773d7f2f813335ee1719b048c50e359a063b80f774804ff7902c6780b61e17c8b72c109362e684e28561b172f143ceb011174fdf36deaa8a9) (y := 0x7bd6dfe44d0dfa3858dddda81595050852d4f41543244ac7352b292b4ca90b7c56974a6c604fb12d4537ae59763db0ce708eeee3290388b6095c3780737859b868bd) (z := 0x7bd6dfe44d0dfa3858dddda81595050852d4f41543244ac7352b292b4ca90b7c56974a6c604fb12d4537ae59763db0ce708eeee3290388b6095c3780737859b868bdc64630d9375773d7f2f813335ee1719b048c50e359a063b80f774804ff7902c6780b61e17c8b72c109362e684e28561b172f143ceb011174fdf36deaa8a9) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 66) (n := 62) (k := 128) (x := 0x32735c2f9bc2b4e326a378c259106a724ae6bf219b9566ad6a16a06d97554cbb03c3f3f68f64ed9cd517d33eaa451d5f0377ca83451140fcb7e18ff58584636fb3b10c25f3433c9d60c31b415f66df8acbf39f0259d7da1e42b25c88eb721557d400cee0ff77b05e6f62deacdf909dce3aa4a1206884216fcde7655e5e34eb3) (lo := 0x4636fb3b10c25f3433c9d60c31b415f66df8acbf39f0259d7da1e42b25c88eb721557d400cee0ff77b05e6f62deacdf909dce3aa4a1206884216fcde7655e5e34eb3) (hi := 0x32735c2f9bc2b4e326a378c259106a724ae6bf219b9566ad6a16a06d97554cbb03c3f3f68f64ed9cd517d33eaa451d5f0377ca83451140fcb7e18ff5858) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0xe3ae358ee3d634127e0611704b324b840d9013ff347f3d589d017e9a2c56748f376d59e453f302d9d2fd3c3bb522405de4bf17fcb323607b3978302183c3) (y := 0x4636fb3b10c25f3433c9d60c31b415f66df8acbf39f0259d7da1e42b25c88eb721557d400cee0ff77b05e6f62deacdf909dce3aa4a1206884216fcde7655e5e34eb3) (z := 0x4636fb3b10c25f3433c9d60c31b415f66df8acbf39f0259d7da1e42b25c88eb721557d400cee0ff77b05e6f62deacdf909dce3aa4a1206884216fcde7655e5e34eb3e3ae358ee3d634127e0611704b324b840d9013ff347f3d589d017e9a2c56748f376d59e453f302d9d2fd3c3bb522405de4bf17fcb323607b3978302183c3) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 66) (n := 62) (k := 128) (x := 0x5c033a30e9ed3a5ce0334158678e0874aca01355d04b35b0a98f6e301de925a4eef4274142094f29cd471111f0e97b3ef73f0608a81a29af53a27117ebb9208ddcd644602aee125bf54711b8aaec42c6346658810e92641ee0fd0865da193ae3303f1bed78c07196ff7920c1a1d15e2238eb6f86b8b81018d7f53e168e9e742e) (lo := 0x208ddcd644602aee125bf54711b8aaec42c6346658810e92641ee0fd0865da193ae3303f1bed78c07196ff7920c1a1d15e2238eb6f86b8b81018d7f53e168e9e742e) (hi := 0x5c033a30e9ed3a5ce0334158678e0874aca01355d04b35b0a98f6e301de925a4eef4274142094f29cd471111f0e97b3ef73f0608a81a29af53a27117ebb9) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0x32735c2f9bc2b4e326a378c259106a724ae6bf219b9566ad6a16a06d97554cbb03c3f3f68f64ed9cd517d33eaa451d5f0377ca83451140fcb7e18ff5858) (y := 0x208ddcd644602aee125bf54711b8aaec42c6346658810e92641ee0fd0865da193ae3303f1bed78c07196ff7920c1a1d15e2238eb6f86b8b81018d7f53e168e9e742e) (z := 0x208ddcd644602aee125bf54711b8aaec42c6346658810e92641ee0fd0865da193ae3303f1bed78c07196ff7920c1a1d15e2238eb6f86b8b81018d7f53e168e9e742e032735c2f9bc2b4e326a378c259106a724ae6bf219b9566ad6a16a06d97554cbb03c3f3f68f64ed9cd517d33eaa451d5f0377ca83451140fcb7e18ff5858) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 66) (n := 28) (k := 94) (x := 0x78f489bc7898441e7ce80b4b1989403b57910b923188bc7c0fe0c050173bfaca11a92472478a492a24762d040136ecdd7a4ee85f381eeb0f555b4c4834b3d67d6387ece1010b019f2ef4df640e51907f19cda15553e720d13a1c66fe0f78) (lo := 0x173bfaca11a92472478a492a24762d040136ecdd7a4ee85f381eeb0f555b4c4834b3d67d6387ece1010b019f2ef4df640e51907f19cda15553e720d13a1c66fe0f78) (hi := 0x78f489bc7898441e7ce80b4b1989403b57910b923188bc7c0fe0c050) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 62) (n := 66) (k := 128) (x := 0x5c033a30e9ed3a5ce0334158678e0874aca01355d04b35b0a98f6e301de925a4eef4274142094f29cd471111f0e97b3ef73f0608a81a29af53a27117ebb9) (y := 0x173bfaca11a92472478a492a24762d040136ecdd7a4ee85f381eeb0f555b4c4834b3d67d6387ece1010b019f2ef4df640e51907f19cda15553e720d13a1c66fe0f78) (z := 0x173bfaca11a92472478a492a24762d040136ecdd7a4ee85f381eeb0f555b4c4834b3d67d6387ece1010b019f2ef4df640e51907f19cda15553e720d13a1c66fe0f785c033a30e9ed3a5ce0334158678e0874aca01355d04b35b0a98f6e301de925a4eef4274142094f29cd471111f0e97b3ef73f0608a81a29af53a27117ebb9) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_21 : frameBytes tProof transferClaims 21 = some tFrame_21 := by
  refine frameBytes_of_parts tProof transferClaims tBody_21 21 540 [2] (by decide) tPieces_21 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 21 = 2365 by decide]
    have h1 : slice tProof 2365 5 = (Blob.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_left _ _ 2365 5 (by decide)).trans ((slice_cat_right_eq _ _ 2365 5 445 (by decide) (by decide)).trans ((slice_cat_left _ _ 445 5 (by decide)).trans ((slice_cat_left _ _ 445 5 (by decide)).trans ((slice_cat_right_eq _ _ 445 5 189 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 189 5 61 (by decide) (by decide)).trans (slice_packed 128 0xc64630d9375773d7f2f813335ee1719b048c50e359a063b80f774804ff7902c6780b61e17c8b72c109362e684e28561b172f143ceb011174fdf36deaa8a90000021c023cc03b9d30f34cf24513b63d58ce715c61fa1d0e24a5c736761f7fbc1cfc766433d92f0b429b20e00e2e68dd3b24f142061e5a757bf388721d6caa771f 61 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_21; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_21; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x7bd6dfe44d0dfa3858dddda81595050852d4f41543244ac7352b292b4ca90b7c56974a6c604fb12d4537ae59763db0ce708eeee3290388b6095c3780737859b868bdc64630d9375773d7f2f813335ee1719b048c50e359a063b80f774804ff7902c6780b61e17c8b72c109362e684e28561b172f143ceb011174fdf36deaa8a9 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x4636fb3b10c25f3433c9d60c31b415f66df8acbf39f0259d7da1e42b25c88eb721557d400cee0ff77b05e6f62deacdf909dce3aa4a1206884216fcde7655e5e34eb3e3ae358ee3d634127e0611704b324b840d9013ff347f3d589d017e9a2c56748f376d59e453f302d9d2fd3c3bb522405de4bf17fcb323607b3978302183c3 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x208ddcd644602aee125bf54711b8aaec42c6346658810e92641ee0fd0865da193ae3303f1bed78c07196ff7920c1a1d15e2238eb6f86b8b81018d7f53e168e9e742e032735c2f9bc2b4e326a378c259106a724ae6bf219b9566ad6a16a06d97554cbb03c3f3f68f64ed9cd517d33eaa451d5f0377ca83451140fcb7e18ff5858 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x173bfaca11a92472478a492a24762d040136ecdd7a4ee85f381eeb0f555b4c4834b3d67d6387ece1010b019f2ef4df640e51907f19cda15553e720d13a1c66fe0f785c033a30e9ed3a5ce0334158678e0874aca01355d04b35b0a98f6e301de925a4eef4274142094f29cd471111f0e97b3ef73f0608a81a29af53a27117ebb9 (by decide)) (wordsOK_packed 7 0x78f489bc7898441e7ce80b4b1989403b57910b923188bc7c0fe0c050 (by decide))))))
theorem tFrame_len_21 : (tFrame_21).length = 547 := by
  unfold tFrame_21 tBody_21
  simp [le32, Blob.Sized_size]
theorem tFrame_sig_21 :
    (tFrame_21)[0]?.getD 0 = 0 ∧ (tFrame_21)[1]?.getD 0 = 181 ∧
    (tFrame_21)[2]?.getD 0 = 2 ∧ (tFrame_21)[3]?.getD 0 = 28 ∧
    (tFrame_21)[56]?.getD 0 = 94 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_21 tBody_21
  have hpre : ([0, 181] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x7bd6dfe44d0dfa3858dddda81595050852d4f41543244ac7352b292b4ca90b7c56974a6c604fb12d4537ae59763db0ce708eeee3290388b6095c3780737859b868bdc64630d9375773d7f2f813335ee1719b048c50e359a063b80f774804ff7902c6780b61e17c8b72c109362e684e28561b172f143ceb011174fdf36deaa8a9 49]; decide

def tBody_22 : Bytes := ((Blob.packed 128 0x46bf6dc20ecdb4c22b2b589414849ec352c306895aff2cb56c6d508f2f3fbed545349eb17e9279871a3ed9ca66fac2c92a5edfa85f8cc1295324e3ee7886ce4e31a9932c6e379f337653dec34727c42d7cc2c79b4845aa9f23e955147cbe94393473744d3f470b6170e6e156516992813f1cf48b5c4f625e4d2872f9211e5941).data ++ ((Blob.packed 128 0x4eb751b67ed5e42a6a57f5b7605db00a64a3ff5e59b743152fbc2c972acc718e5c23f02b2a9da31d1cd6e93d1e6bd1361ce69e577d4c4e5a0f44ba2b34d29562148d2b74735afb883f276994776cbec942eabde4160d66436e2556f445350b7a5e7760740f3526d1726ea7ce123ba8ae62ae6bc2759065111a34285237eb86b4).data ++ ((Blob.packed 128 0x1b5ffea003cda665198c10f33ac7ac9f173aa21b67fb2e4120b0e2c642c2e687658496347ccb54fa3dd1fd4c64ab47fd250f04fc3801337558d1cf8a555e997900257f3426b50fdf75ad892570ad776541041fb1576db531265e3dba5a5e595048f7fb7c1e8b89fd4b67eec908a1798e542f0d3836a0bcdc2d866ee819a5c1c2).data ++ ((Blob.packed 128 0x21f137de14319dfb632fe8be7976174a0d00214c080dec75007c14ef36c02d0a0b390b2a4cf7879f34cc2d130aa292c6754ed7b14a5b35090a85723864a21f5917aee884575fccc80ffcc436207a97a16b373d350d4be27e15b13bba598cb09173da12485e8df24c050863254a609eee19a8d6181ced18de049aaba302445873).data ++ (Blob.packed 28 0x1c91421a0e3b6a1443f87d2917ec57ac74015e38360842362ba1d775).data))))
def tFrame_22 : Bytes := [0, 182] ++ ([2] ++ le32 540) ++ tBody_22
theorem tPieces_22 : Sequential.pieces tProof transferClaims 22 540 = tBody_22 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 22 540 = slice x 2915 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_22
  refine (((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_left _ _ 2915 540 (by decide)).trans ((slice_cat_right_eq _ _ 2915 540 995 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 995 540 29 511 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 995 29 483 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 483 29 227 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 227 29 99 (by decide) (by decide)).trans (slice_packed 128 0x4d3f470b6170e6e156516992813f1cf48b5c4f625e4d2872f9211e59410000021c0278f489bc7898441e7ce80b4b1989403b57910b923188bc7c0fe0c050173bfaca11a92472478a492a24762d040136ecdd7a4ee85f381eeb0f555b4c4834b3d67d6387ece1010b019f2ef4df640e51907f19cda15553e720d13a1c66fe0f78 99 29 0x4d3f470b6170e6e156516992813f1cf48b5c4f625e4d2872f9211e5941 (by decide) rfl)))) ((slice_cat_left _ _ 0 511 (by decide)).trans ((slice_cat_split_eq _ _ 0 511 256 255 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x740f3526d1726ea7ce123ba8ae62ae6bc2759065111a34285237eb86b446bf6dc20ecdb4c22b2b589414849ec352c306895aff2cb56c6d508f2f3fbed545349eb17e9279871a3ed9ca66fac2c92a5edfa85f8cc1295324e3ee7886ce4e31a9932c6e379f337653dec34727c42d7cc2c79b4845aa9f23e955147cbe9439347374 0 128 0x740f3526d1726ea7ce123ba8ae62ae6bc2759065111a34285237eb86b446bf6dc20ecdb4c22b2b589414849ec352c306895aff2cb56c6d508f2f3fbed545349eb17e9279871a3ed9ca66fac2c92a5edfa85f8cc1295324e3ee7886ce4e31a9932c6e379f337653dec34727c42d7cc2c79b4845aa9f23e955147cbe9439347374 (by decide) rfl) (slice_packed 128 0x7c1e8b89fd4b67eec908a1798e542f0d3836a0bcdc2d866ee819a5c1c24eb751b67ed5e42a6a57f5b7605db00a64a3ff5e59b743152fbc2c972acc718e5c23f02b2a9da31d1cd6e93d1e6bd1361ce69e577d4c4e5a0f44ba2b34d29562148d2b74735afb883f276994776cbec942eabde4160d66436e2556f445350b7a5e7760 0 128 0x7c1e8b89fd4b67eec908a1798e542f0d3836a0bcdc2d866ee819a5c1c24eb751b67ed5e42a6a57f5b7605db00a64a3ff5e59b743152fbc2c972acc718e5c23f02b2a9da31d1cd6e93d1e6bd1361ce69e577d4c4e5a0f44ba2b34d29562148d2b74735afb883f276994776cbec942eabde4160d66436e2556f445350b7a5e7760 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 255 128 127 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x485e8df24c050863254a609eee19a8d6181ced18de049aaba3024458731b5ffea003cda665198c10f33ac7ac9f173aa21b67fb2e4120b0e2c642c2e687658496347ccb54fa3dd1fd4c64ab47fd250f04fc3801337558d1cf8a555e997900257f3426b50fdf75ad892570ad776541041fb1576db531265e3dba5a5e595048f7fb 0 128 0x485e8df24c050863254a609eee19a8d6181ced18de049aaba3024458731b5ffea003cda665198c10f33ac7ac9f173aa21b67fb2e4120b0e2c642c2e687658496347ccb54fa3dd1fd4c64ab47fd250f04fc3801337558d1cf8a555e997900257f3426b50fdf75ad892570ad776541041fb1576db531265e3dba5a5e595048f7fb (by decide) rfl) (slice_packed 128 0x21c91421a0e3b6a1443f87d2917ec57ac74015e38360842362ba1d77521f137de14319dfb632fe8be7976174a0d00214c080dec75007c14ef36c02d0a0b390b2a4cf7879f34cc2d130aa292c6754ed7b14a5b35090a85723864a21f5917aee884575fccc80ffcc436207a97a16b373d350d4be27e15b13bba598cb09173da12 0 127 0x1c91421a0e3b6a1443f87d2917ec57ac74015e38360842362ba1d77521f137de14319dfb632fe8be7976174a0d00214c080dec75007c14ef36c02d0a0b390b2a4cf7879f34cc2d130aa292c6754ed7b14a5b35090a85723864a21f5917aee884575fccc80ffcc436207a97a16b373d350d4be27e15b13bba598cb09173da12 (by decide) rfl)))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 99) (n := 29) (k := 128) (x := 0x740f3526d1726ea7ce123ba8ae62ae6bc2759065111a34285237eb86b446bf6dc20ecdb4c22b2b589414849ec352c306895aff2cb56c6d508f2f3fbed545349eb17e9279871a3ed9ca66fac2c92a5edfa85f8cc1295324e3ee7886ce4e31a9932c6e379f337653dec34727c42d7cc2c79b4845aa9f23e955147cbe9439347374) (lo := 0x46bf6dc20ecdb4c22b2b589414849ec352c306895aff2cb56c6d508f2f3fbed545349eb17e9279871a3ed9ca66fac2c92a5edfa85f8cc1295324e3ee7886ce4e31a9932c6e379f337653dec34727c42d7cc2c79b4845aa9f23e955147cbe9439347374) (hi := 0x740f3526d1726ea7ce123ba8ae62ae6bc2759065111a34285237eb86b4) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0x4d3f470b6170e6e156516992813f1cf48b5c4f625e4d2872f9211e5941) (y := 0x46bf6dc20ecdb4c22b2b589414849ec352c306895aff2cb56c6d508f2f3fbed545349eb17e9279871a3ed9ca66fac2c92a5edfa85f8cc1295324e3ee7886ce4e31a9932c6e379f337653dec34727c42d7cc2c79b4845aa9f23e955147cbe9439347374) (z := 0x46bf6dc20ecdb4c22b2b589414849ec352c306895aff2cb56c6d508f2f3fbed545349eb17e9279871a3ed9ca66fac2c92a5edfa85f8cc1295324e3ee7886ce4e31a9932c6e379f337653dec34727c42d7cc2c79b4845aa9f23e955147cbe94393473744d3f470b6170e6e156516992813f1cf48b5c4f625e4d2872f9211e5941) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 99) (n := 29) (k := 128) (x := 0x7c1e8b89fd4b67eec908a1798e542f0d3836a0bcdc2d866ee819a5c1c24eb751b67ed5e42a6a57f5b7605db00a64a3ff5e59b743152fbc2c972acc718e5c23f02b2a9da31d1cd6e93d1e6bd1361ce69e577d4c4e5a0f44ba2b34d29562148d2b74735afb883f276994776cbec942eabde4160d66436e2556f445350b7a5e7760) (lo := 0x4eb751b67ed5e42a6a57f5b7605db00a64a3ff5e59b743152fbc2c972acc718e5c23f02b2a9da31d1cd6e93d1e6bd1361ce69e577d4c4e5a0f44ba2b34d29562148d2b74735afb883f276994776cbec942eabde4160d66436e2556f445350b7a5e7760) (hi := 0x7c1e8b89fd4b67eec908a1798e542f0d3836a0bcdc2d866ee819a5c1c2) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0x740f3526d1726ea7ce123ba8ae62ae6bc2759065111a34285237eb86b4) (y := 0x4eb751b67ed5e42a6a57f5b7605db00a64a3ff5e59b743152fbc2c972acc718e5c23f02b2a9da31d1cd6e93d1e6bd1361ce69e577d4c4e5a0f44ba2b34d29562148d2b74735afb883f276994776cbec942eabde4160d66436e2556f445350b7a5e7760) (z := 0x4eb751b67ed5e42a6a57f5b7605db00a64a3ff5e59b743152fbc2c972acc718e5c23f02b2a9da31d1cd6e93d1e6bd1361ce69e577d4c4e5a0f44ba2b34d29562148d2b74735afb883f276994776cbec942eabde4160d66436e2556f445350b7a5e7760740f3526d1726ea7ce123ba8ae62ae6bc2759065111a34285237eb86b4) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 99) (n := 29) (k := 128) (x := 0x485e8df24c050863254a609eee19a8d6181ced18de049aaba3024458731b5ffea003cda665198c10f33ac7ac9f173aa21b67fb2e4120b0e2c642c2e687658496347ccb54fa3dd1fd4c64ab47fd250f04fc3801337558d1cf8a555e997900257f3426b50fdf75ad892570ad776541041fb1576db531265e3dba5a5e595048f7fb) (lo := 0x1b5ffea003cda665198c10f33ac7ac9f173aa21b67fb2e4120b0e2c642c2e687658496347ccb54fa3dd1fd4c64ab47fd250f04fc3801337558d1cf8a555e997900257f3426b50fdf75ad892570ad776541041fb1576db531265e3dba5a5e595048f7fb) (hi := 0x485e8df24c050863254a609eee19a8d6181ced18de049aaba302445873) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0x7c1e8b89fd4b67eec908a1798e542f0d3836a0bcdc2d866ee819a5c1c2) (y := 0x1b5ffea003cda665198c10f33ac7ac9f173aa21b67fb2e4120b0e2c642c2e687658496347ccb54fa3dd1fd4c64ab47fd250f04fc3801337558d1cf8a555e997900257f3426b50fdf75ad892570ad776541041fb1576db531265e3dba5a5e595048f7fb) (z := 0x1b5ffea003cda665198c10f33ac7ac9f173aa21b67fb2e4120b0e2c642c2e687658496347ccb54fa3dd1fd4c64ab47fd250f04fc3801337558d1cf8a555e997900257f3426b50fdf75ad892570ad776541041fb1576db531265e3dba5a5e595048f7fb7c1e8b89fd4b67eec908a1798e542f0d3836a0bcdc2d866ee819a5c1c2) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 99) (n := 28) (k := 127) (x := 0x1c91421a0e3b6a1443f87d2917ec57ac74015e38360842362ba1d77521f137de14319dfb632fe8be7976174a0d00214c080dec75007c14ef36c02d0a0b390b2a4cf7879f34cc2d130aa292c6754ed7b14a5b35090a85723864a21f5917aee884575fccc80ffcc436207a97a16b373d350d4be27e15b13bba598cb09173da12) (lo := 0x21f137de14319dfb632fe8be7976174a0d00214c080dec75007c14ef36c02d0a0b390b2a4cf7879f34cc2d130aa292c6754ed7b14a5b35090a85723864a21f5917aee884575fccc80ffcc436207a97a16b373d350d4be27e15b13bba598cb09173da12) (hi := 0x1c91421a0e3b6a1443f87d2917ec57ac74015e38360842362ba1d775) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 29) (n := 99) (k := 128) (x := 0x485e8df24c050863254a609eee19a8d6181ced18de049aaba302445873) (y := 0x21f137de14319dfb632fe8be7976174a0d00214c080dec75007c14ef36c02d0a0b390b2a4cf7879f34cc2d130aa292c6754ed7b14a5b35090a85723864a21f5917aee884575fccc80ffcc436207a97a16b373d350d4be27e15b13bba598cb09173da12) (z := 0x21f137de14319dfb632fe8be7976174a0d00214c080dec75007c14ef36c02d0a0b390b2a4cf7879f34cc2d130aa292c6754ed7b14a5b35090a85723864a21f5917aee884575fccc80ffcc436207a97a16b373d350d4be27e15b13bba598cb09173da12485e8df24c050863254a609eee19a8d6181ced18de049aaba302445873) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_22 : frameBytes tProof transferClaims 22 = some tFrame_22 := by
  refine frameBytes_of_parts tProof transferClaims tBody_22 22 540 [2] (by decide) tPieces_22 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 22 = 2910 by decide]
    have h1 : slice tProof 2910 5 = (Blob.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_left _ _ 2910 5 (by decide)).trans ((slice_cat_right_eq _ _ 2910 5 990 (by decide) (by decide)).trans ((slice_cat_left _ _ 990 5 (by decide)).trans ((slice_cat_right_eq _ _ 990 5 478 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 478 5 222 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 222 5 94 (by decide) (by decide)).trans (slice_packed 128 0x4d3f470b6170e6e156516992813f1cf48b5c4f625e4d2872f9211e59410000021c0278f489bc7898441e7ce80b4b1989403b57910b923188bc7c0fe0c050173bfaca11a92472478a492a24762d040136ecdd7a4ee85f381eeb0f555b4c4834b3d67d6387ece1010b019f2ef4df640e51907f19cda15553e720d13a1c66fe0f78 94 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_22; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_22; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x46bf6dc20ecdb4c22b2b589414849ec352c306895aff2cb56c6d508f2f3fbed545349eb17e9279871a3ed9ca66fac2c92a5edfa85f8cc1295324e3ee7886ce4e31a9932c6e379f337653dec34727c42d7cc2c79b4845aa9f23e955147cbe94393473744d3f470b6170e6e156516992813f1cf48b5c4f625e4d2872f9211e5941 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x4eb751b67ed5e42a6a57f5b7605db00a64a3ff5e59b743152fbc2c972acc718e5c23f02b2a9da31d1cd6e93d1e6bd1361ce69e577d4c4e5a0f44ba2b34d29562148d2b74735afb883f276994776cbec942eabde4160d66436e2556f445350b7a5e7760740f3526d1726ea7ce123ba8ae62ae6bc2759065111a34285237eb86b4 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x1b5ffea003cda665198c10f33ac7ac9f173aa21b67fb2e4120b0e2c642c2e687658496347ccb54fa3dd1fd4c64ab47fd250f04fc3801337558d1cf8a555e997900257f3426b50fdf75ad892570ad776541041fb1576db531265e3dba5a5e595048f7fb7c1e8b89fd4b67eec908a1798e542f0d3836a0bcdc2d866ee819a5c1c2 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x21f137de14319dfb632fe8be7976174a0d00214c080dec75007c14ef36c02d0a0b390b2a4cf7879f34cc2d130aa292c6754ed7b14a5b35090a85723864a21f5917aee884575fccc80ffcc436207a97a16b373d350d4be27e15b13bba598cb09173da12485e8df24c050863254a609eee19a8d6181ced18de049aaba302445873 (by decide)) (wordsOK_packed 7 0x1c91421a0e3b6a1443f87d2917ec57ac74015e38360842362ba1d775 (by decide))))))
theorem tFrame_len_22 : (tFrame_22).length = 547 := by
  unfold tFrame_22 tBody_22
  simp [le32, Blob.Sized_size]
theorem tFrame_sig_22 :
    (tFrame_22)[0]?.getD 0 = 0 ∧ (tFrame_22)[1]?.getD 0 = 182 ∧
    (tFrame_22)[2]?.getD 0 = 2 ∧ (tFrame_22)[3]?.getD 0 = 28 ∧
    (tFrame_22)[56]?.getD 0 = 196 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_22 tBody_22
  have hpre : ([0, 182] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x46bf6dc20ecdb4c22b2b589414849ec352c306895aff2cb56c6d508f2f3fbed545349eb17e9279871a3ed9ca66fac2c92a5edfa85f8cc1295324e3ee7886ce4e31a9932c6e379f337653dec34727c42d7cc2c79b4845aa9f23e955147cbe94393473744d3f470b6170e6e156516992813f1cf48b5c4f625e4d2872f9211e5941 49]; decide

def tBody_23 : Bytes := ((Blob.packed 128 0x5aefd2e25f36449002c3a96905d07c8e5fae80777059a8d6237a640d05aedbfb2cccc8753d1d6d2966e328851beba3f10d96e3f826e90eaf09c935624ab6d7d50f4ef2f07d30c69b700d424812254a9750c5e80e01a20c617c077e3c4d7e20935b67b23d0e5c09211d91f95b6ae95e842046b6237ccafa897562128b555c2e32).data ++ ((Blob.packed 128 0x59c82157009d44563a5b5bb0000b32867f25cc855e638f8b4844c60a46277f887919fbe40f1cc3df635e10bc0ef7bf3553a14935422c78d90f5a99ef2e267b535f574db52e7a57d862b5d33361d770f60f2fc09c7d4313dc1963c66d3894f31a59f90e9162ca50b90f3f4e2004e5fe1520c308ce6ce99f5864965d00270dc746).data ++ ((Blob.packed 128 0x73935e1c701360c15c94138f4f782f695a21db0a4a4534c966c2ba6f403bf6ab012581c27370677966d8530e746d841a60e55d9504ef15a8491683567f2721f222bd7a9e4a4e31e05695be7a715ba2940f3afb932333dc5e2c8b8e8304b1497507a45b2c704a2f2945eb40a70d7e6a7a18fe2d9f73c24db26eece8ed27207cf8).data ++ ((Blob.packed 128 0x66c240b6784b56b70009bd045bf45de30bf04de9425bd0e57aee2c0f23e1e5400b20e32c1c510dd317941b486caa1fb16ee389965fa0730e3e2238680a444c4c4627c9bf676db5fe083451b73b94f2571f40f75e0f1accd972ac93584f55635c21a85d24770cf0ae2716759954d324516933fea14384825728b748eb44f0ba36).data ++ (Blob.packed 28 0x42d5e3683acd3a9f64d09499152c190a3e49da686bd0545e7e329a65).data))))
def tFrame_23 : Bytes := [0, 183] ++ ([2] ++ le32 540) ++ tBody_23
theorem tPieces_23 : Sequential.pieces tProof transferClaims 23 540 = tBody_23 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 23 540 = slice x 3460 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_23
  refine (((slice_cat_left _ _ 3460 540 (by decide)).trans ((slice_cat_left _ _ 3460 540 (by decide)).trans ((slice_cat_left _ _ 3460 540 (by decide)).trans ((slice_cat_split_eq _ _ 3460 540 508 32 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 3460 508 1540 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 1540 508 516 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 516 508 4 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 4 508 252 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 4 252 124 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x5f36449002c3a96905d07c8e5fae80777059a8d6237a640d05aedbfb2cccc8753d1d6d2966e328851beba3f10d96e3f826e90eaf09c935624ab6d7d50f4ef2f07d30c69b700d424812254a9750c5e80e01a20c617c077e3c4d7e20935b67b23d0e5c09211d91f95b6ae95e842046b6237ccafa897562128b555c2e320000021c 4 124 0x5f36449002c3a96905d07c8e5fae80777059a8d6237a640d05aedbfb2cccc8753d1d6d2966e328851beba3f10d96e3f826e90eaf09c935624ab6d7d50f4ef2f07d30c69b700d424812254a9750c5e80e01a20c617c077e3c4d7e20935b67b23d0e5c09211d91f95b6ae95e842046b6237ccafa897562128b555c2e32 (by decide) rfl) (slice_packed 128 0x9d44563a5b5bb0000b32867f25cc855e638f8b4844c60a46277f887919fbe40f1cc3df635e10bc0ef7bf3553a14935422c78d90f5a99ef2e267b535f574db52e7a57d862b5d33361d770f60f2fc09c7d4313dc1963c66d3894f31a59f90e9162ca50b90f3f4e2004e5fe1520c308ce6ce99f5864965d00270dc7465aefd2e2 0 128 0x9d44563a5b5bb0000b32867f25cc855e638f8b4844c60a46277f887919fbe40f1cc3df635e10bc0ef7bf3553a14935422c78d90f5a99ef2e267b535f574db52e7a57d862b5d33361d770f60f2fc09c7d4313dc1963c66d3894f31a59f90e9162ca50b90f3f4e2004e5fe1520c308ce6ce99f5864965d00270dc7465aefd2e2 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x701360c15c94138f4f782f695a21db0a4a4534c966c2ba6f403bf6ab012581c27370677966d8530e746d841a60e55d9504ef15a8491683567f2721f222bd7a9e4a4e31e05695be7a715ba2940f3afb932333dc5e2c8b8e8304b1497507a45b2c704a2f2945eb40a70d7e6a7a18fe2d9f73c24db26eece8ed27207cf859c82157 0 128 0x701360c15c94138f4f782f695a21db0a4a4534c966c2ba6f403bf6ab012581c27370677966d8530e746d841a60e55d9504ef15a8491683567f2721f222bd7a9e4a4e31e05695be7a715ba2940f3afb932333dc5e2c8b8e8304b1497507a45b2c704a2f2945eb40a70d7e6a7a18fe2d9f73c24db26eece8ed27207cf859c82157 (by decide) rfl) (slice_packed 128 0x784b56b70009bd045bf45de30bf04de9425bd0e57aee2c0f23e1e5400b20e32c1c510dd317941b486caa1fb16ee389965fa0730e3e2238680a444c4c4627c9bf676db5fe083451b73b94f2571f40f75e0f1accd972ac93584f55635c21a85d24770cf0ae2716759954d324516933fea14384825728b748eb44f0ba3673935e1c 0 128 0x784b56b70009bd045bf45de30bf04de9425bd0e57aee2c0f23e1e5400b20e32c1c510dd317941b486caa1fb16ee389965fa0730e3e2238680a444c4c4627c9bf676db5fe083451b73b94f2571f40f75e0f1accd972ac93584f55635c21a85d24770cf0ae2716759954d324516933fea14384825728b748eb44f0ba3673935e1c (by decide) rfl)))))))) ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans ((slice_cat_left _ _ 0 32 (by decide)).trans (slice_packed 128 0xd7d9ac1872051175c78acc7de81308302aacfb3af7a38f5ed79cea35c04c1a553e1a496994916407baf97f557ed50219f3cb435d7941942d70e9d65de2ff766ef2ef8b561812a14f037f1943cd10e11c4221c77ef4ab57094dafb70000021c0242d5e3683acd3a9f64d09499152c190a3e49da686bd0545e7e329a6566c240b6 0 32 0x42d5e3683acd3a9f64d09499152c190a3e49da686bd0545e7e329a6566c240b6 (by decide) rfl)))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 4) (n := 124) (k := 128) (x := 0x9d44563a5b5bb0000b32867f25cc855e638f8b4844c60a46277f887919fbe40f1cc3df635e10bc0ef7bf3553a14935422c78d90f5a99ef2e267b535f574db52e7a57d862b5d33361d770f60f2fc09c7d4313dc1963c66d3894f31a59f90e9162ca50b90f3f4e2004e5fe1520c308ce6ce99f5864965d00270dc7465aefd2e2) (lo := 0x5aefd2e2) (hi := 0x9d44563a5b5bb0000b32867f25cc855e638f8b4844c60a46277f887919fbe40f1cc3df635e10bc0ef7bf3553a14935422c78d90f5a99ef2e267b535f574db52e7a57d862b5d33361d770f60f2fc09c7d4313dc1963c66d3894f31a59f90e9162ca50b90f3f4e2004e5fe1520c308ce6ce99f5864965d00270dc746) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x5f36449002c3a96905d07c8e5fae80777059a8d6237a640d05aedbfb2cccc8753d1d6d2966e328851beba3f10d96e3f826e90eaf09c935624ab6d7d50f4ef2f07d30c69b700d424812254a9750c5e80e01a20c617c077e3c4d7e20935b67b23d0e5c09211d91f95b6ae95e842046b6237ccafa897562128b555c2e32) (y := 0x5aefd2e2) (z := 0x5aefd2e25f36449002c3a96905d07c8e5fae80777059a8d6237a640d05aedbfb2cccc8753d1d6d2966e328851beba3f10d96e3f826e90eaf09c935624ab6d7d50f4ef2f07d30c69b700d424812254a9750c5e80e01a20c617c077e3c4d7e20935b67b23d0e5c09211d91f95b6ae95e842046b6237ccafa897562128b555c2e32) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 4) (n := 124) (k := 128) (x := 0x701360c15c94138f4f782f695a21db0a4a4534c966c2ba6f403bf6ab012581c27370677966d8530e746d841a60e55d9504ef15a8491683567f2721f222bd7a9e4a4e31e05695be7a715ba2940f3afb932333dc5e2c8b8e8304b1497507a45b2c704a2f2945eb40a70d7e6a7a18fe2d9f73c24db26eece8ed27207cf859c82157) (lo := 0x59c82157) (hi := 0x701360c15c94138f4f782f695a21db0a4a4534c966c2ba6f403bf6ab012581c27370677966d8530e746d841a60e55d9504ef15a8491683567f2721f222bd7a9e4a4e31e05695be7a715ba2940f3afb932333dc5e2c8b8e8304b1497507a45b2c704a2f2945eb40a70d7e6a7a18fe2d9f73c24db26eece8ed27207cf8) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x9d44563a5b5bb0000b32867f25cc855e638f8b4844c60a46277f887919fbe40f1cc3df635e10bc0ef7bf3553a14935422c78d90f5a99ef2e267b535f574db52e7a57d862b5d33361d770f60f2fc09c7d4313dc1963c66d3894f31a59f90e9162ca50b90f3f4e2004e5fe1520c308ce6ce99f5864965d00270dc746) (y := 0x59c82157) (z := 0x59c82157009d44563a5b5bb0000b32867f25cc855e638f8b4844c60a46277f887919fbe40f1cc3df635e10bc0ef7bf3553a14935422c78d90f5a99ef2e267b535f574db52e7a57d862b5d33361d770f60f2fc09c7d4313dc1963c66d3894f31a59f90e9162ca50b90f3f4e2004e5fe1520c308ce6ce99f5864965d00270dc746) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 4) (n := 124) (k := 128) (x := 0x784b56b70009bd045bf45de30bf04de9425bd0e57aee2c0f23e1e5400b20e32c1c510dd317941b486caa1fb16ee389965fa0730e3e2238680a444c4c4627c9bf676db5fe083451b73b94f2571f40f75e0f1accd972ac93584f55635c21a85d24770cf0ae2716759954d324516933fea14384825728b748eb44f0ba3673935e1c) (lo := 0x73935e1c) (hi := 0x784b56b70009bd045bf45de30bf04de9425bd0e57aee2c0f23e1e5400b20e32c1c510dd317941b486caa1fb16ee389965fa0730e3e2238680a444c4c4627c9bf676db5fe083451b73b94f2571f40f75e0f1accd972ac93584f55635c21a85d24770cf0ae2716759954d324516933fea14384825728b748eb44f0ba36) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x701360c15c94138f4f782f695a21db0a4a4534c966c2ba6f403bf6ab012581c27370677966d8530e746d841a60e55d9504ef15a8491683567f2721f222bd7a9e4a4e31e05695be7a715ba2940f3afb932333dc5e2c8b8e8304b1497507a45b2c704a2f2945eb40a70d7e6a7a18fe2d9f73c24db26eece8ed27207cf8) (y := 0x73935e1c) (z := 0x73935e1c701360c15c94138f4f782f695a21db0a4a4534c966c2ba6f403bf6ab012581c27370677966d8530e746d841a60e55d9504ef15a8491683567f2721f222bd7a9e4a4e31e05695be7a715ba2940f3afb932333dc5e2c8b8e8304b1497507a45b2c704a2f2945eb40a70d7e6a7a18fe2d9f73c24db26eece8ed27207cf8) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 4) (n := 28) (k := 32) (x := 0x42d5e3683acd3a9f64d09499152c190a3e49da686bd0545e7e329a6566c240b6) (lo := 0x66c240b6) (hi := 0x42d5e3683acd3a9f64d09499152c190a3e49da686bd0545e7e329a65) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 124) (n := 4) (k := 128) (x := 0x784b56b70009bd045bf45de30bf04de9425bd0e57aee2c0f23e1e5400b20e32c1c510dd317941b486caa1fb16ee389965fa0730e3e2238680a444c4c4627c9bf676db5fe083451b73b94f2571f40f75e0f1accd972ac93584f55635c21a85d24770cf0ae2716759954d324516933fea14384825728b748eb44f0ba36) (y := 0x66c240b6) (z := 0x66c240b6784b56b70009bd045bf45de30bf04de9425bd0e57aee2c0f23e1e5400b20e32c1c510dd317941b486caa1fb16ee389965fa0730e3e2238680a444c4c4627c9bf676db5fe083451b73b94f2571f40f75e0f1accd972ac93584f55635c21a85d24770cf0ae2716759954d324516933fea14384825728b748eb44f0ba36) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_23 : frameBytes tProof transferClaims 23 = some tFrame_23 := by
  refine frameBytes_of_parts tProof transferClaims tBody_23 23 540 [2] (by decide) tPieces_23 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 23 = 3455 by decide]
    have h1 : slice tProof 3455 5 = (Blob.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_left _ _ 3455 5 (by decide)).trans ((slice_cat_right_eq _ _ 3455 5 1535 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 1535 5 511 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 511 5 1 4 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 511 1 255 (by decide) (by decide)).trans ((slice_cat_right_eq _ _ 255 1 127 (by decide) (by decide)).trans (slice_packed 128 0x21c91421a0e3b6a1443f87d2917ec57ac74015e38360842362ba1d77521f137de14319dfb632fe8be7976174a0d00214c080dec75007c14ef36c02d0a0b390b2a4cf7879f34cc2d130aa292c6754ed7b14a5b35090a85723864a21f5917aee884575fccc80ffcc436207a97a16b373d350d4be27e15b13bba598cb09173da12 127 1 0x2 (by decide) rfl))) ((slice_cat_left _ _ 0 4 (by decide)).trans ((slice_cat_left _ _ 0 4 (by decide)).trans (slice_packed 128 0x5f36449002c3a96905d07c8e5fae80777059a8d6237a640d05aedbfb2cccc8753d1d6d2966e328851beba3f10d96e3f826e90eaf09c935624ab6d7d50f4ef2f07d30c69b700d424812254a9750c5e80e01a20c617c077e3c4d7e20935b67b23d0e5c09211d91f95b6ae95e842046b6237ccafa897562128b555c2e320000021c 0 4 0x21c (by decide) rfl)))))))))))).trans ?_
      refine (packed_append_k (m := 1) (n := 4) (k := 5) (x := 0x2) (y := 0x21c) (z := 0x21c02) rfl rfl).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_23; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_23; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x5aefd2e25f36449002c3a96905d07c8e5fae80777059a8d6237a640d05aedbfb2cccc8753d1d6d2966e328851beba3f10d96e3f826e90eaf09c935624ab6d7d50f4ef2f07d30c69b700d424812254a9750c5e80e01a20c617c077e3c4d7e20935b67b23d0e5c09211d91f95b6ae95e842046b6237ccafa897562128b555c2e32 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x59c82157009d44563a5b5bb0000b32867f25cc855e638f8b4844c60a46277f887919fbe40f1cc3df635e10bc0ef7bf3553a14935422c78d90f5a99ef2e267b535f574db52e7a57d862b5d33361d770f60f2fc09c7d4313dc1963c66d3894f31a59f90e9162ca50b90f3f4e2004e5fe1520c308ce6ce99f5864965d00270dc746 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x73935e1c701360c15c94138f4f782f695a21db0a4a4534c966c2ba6f403bf6ab012581c27370677966d8530e746d841a60e55d9504ef15a8491683567f2721f222bd7a9e4a4e31e05695be7a715ba2940f3afb932333dc5e2c8b8e8304b1497507a45b2c704a2f2945eb40a70d7e6a7a18fe2d9f73c24db26eece8ed27207cf8 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x66c240b6784b56b70009bd045bf45de30bf04de9425bd0e57aee2c0f23e1e5400b20e32c1c510dd317941b486caa1fb16ee389965fa0730e3e2238680a444c4c4627c9bf676db5fe083451b73b94f2571f40f75e0f1accd972ac93584f55635c21a85d24770cf0ae2716759954d324516933fea14384825728b748eb44f0ba36 (by decide)) (wordsOK_packed 7 0x42d5e3683acd3a9f64d09499152c190a3e49da686bd0545e7e329a65 (by decide))))))
theorem tFrame_len_23 : (tFrame_23).length = 547 := by
  unfold tFrame_23 tBody_23
  simp [le32, Blob.Sized_size]
theorem tFrame_sig_23 :
    (tFrame_23)[0]?.getD 0 = 0 ∧ (tFrame_23)[1]?.getD 0 = 183 ∧
    (tFrame_23)[2]?.getD 0 = 2 ∧ (tFrame_23)[3]?.getD 0 = 28 ∧
    (tFrame_23)[56]?.getD 0 = 74 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_23 tBody_23
  have hpre : ([0, 183] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x5aefd2e25f36449002c3a96905d07c8e5fae80777059a8d6237a640d05aedbfb2cccc8753d1d6d2966e328851beba3f10d96e3f826e90eaf09c935624ab6d7d50f4ef2f07d30c69b700d424812254a9750c5e80e01a20c617c077e3c4d7e20935b67b23d0e5c09211d91f95b6ae95e842046b6237ccafa897562128b555c2e32 49]; decide

def tBody_24 : Bytes := ((Blob.packed 128 0x2e03ea86477a5901838e3fc0b4c036d0650b5290caf68de7c10384d7dca9fda34549ed122d7d9ac1872051175c78acc7de81308302aacfb3af7a38f5ed79cea35c04c1a553e1a496994916407baf97f557ed50219f3cb435d7941942d70e9d65de2ff766ef2ef8b561812a14f037f1943cd10e11c4221c77ef4ab57094dafb7).data ++ ((Blob.packed 128 0x7c6d671a6baab2575c16a6e218d1113b62b1091e5be685d144e5764152bc38763b2b8c560d2095204072a2434f0d01c10031d97465acf5813e9b50ec69c9d9283b2c1fe1352ab4c615a4073734b9103c170b44a80e4e81934647797f67ba69647058ee447d607c510ec1b9eb49909f90564470e146ca433111f54d165e4743c9).data ++ ((Blob.packed 128 0x79dd9b1b2912355c039360a761e1e0110cf4f29c78af71151f3ffe345b23e54525f04cce17bde4ab15a1e261340a80c1263d6fd410148c7d03fb743e28ad31f46fe8a9456212a7b13a9239e878b012776634f6b90c1187026ccf60091d5fc6f81241a912063f54a4496a071200cc2741327dc6975487a8cd2611b9bf603b7660).data ++ ((Blob.packed 128 0x4421b0442633ded152292c573927e8c3341cd7193870e4715567273143f94b2e6c7ac58626f4501e29dffcee31e036ec19075b9c75a2fdda523b88fc35c61c8079b7141d2fe20b14521a068d4dedfb4e2f7ca09267eb66652ff6b48703280c3d123e42c359c4346f653d3996108b3b8b4ee74fe67b48665671d4181532ff330a).data ++ (Blob.packed 28 0x22d100e27976ef9e5c7314e26b4dab9634aa5786045159577e3c4f68).data))))
def tFrame_24 : Bytes := [0, 184] ++ ([2] ++ le32 540) ++ tBody_24
theorem tPieces_24 : Sequential.pieces tProof transferClaims 24 540 = tBody_24 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 24 540 = slice x 4005 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_24
  refine (((slice_cat_left _ _ 4005 540 (by decide)).trans ((slice_cat_left _ _ 4005 540 (by decide)).trans ((slice_cat_left _ _ 4005 540 (by decide)).trans ((slice_cat_right_eq _ _ 4005 540 37 (by decide) (by decide)).trans ((slice_cat_left _ _ 37 540 (by decide)).trans ((slice_cat_left _ _ 37 540 (by decide)).trans ((slice_cat_split_eq _ _ 37 540 475 65 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 37 475 219 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 37 219 91 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xd7d9ac1872051175c78acc7de81308302aacfb3af7a38f5ed79cea35c04c1a553e1a496994916407baf97f557ed50219f3cb435d7941942d70e9d65de2ff766ef2ef8b561812a14f037f1943cd10e11c4221c77ef4ab57094dafb70000021c0242d5e3683acd3a9f64d09499152c190a3e49da686bd0545e7e329a6566c240b6 37 91 0xd7d9ac1872051175c78acc7de81308302aacfb3af7a38f5ed79cea35c04c1a553e1a496994916407baf97f557ed50219f3cb435d7941942d70e9d65de2ff766ef2ef8b561812a14f037f1943cd10e11c4221c77ef4ab57094dafb7 (by decide) rfl) (slice_packed 128 0x2095204072a2434f0d01c10031d97465acf5813e9b50ec69c9d9283b2c1fe1352ab4c615a4073734b9103c170b44a80e4e81934647797f67ba69647058ee447d607c510ec1b9eb49909f90564470e146ca433111f54d165e4743c902e03ea86477a5901838e3fc0b4c036d0650b5290caf68de7c10384d7dca9fda34549ed122 0 128 0x2095204072a2434f0d01c10031d97465acf5813e9b50ec69c9d9283b2c1fe1352ab4c615a4073734b9103c170b44a80e4e81934647797f67ba69647058ee447d607c510ec1b9eb49909f90564470e146ca433111f54d165e4743c902e03ea86477a5901838e3fc0b4c036d0650b5290caf68de7c10384d7dca9fda34549ed122 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xbde4ab15a1e261340a80c1263d6fd410148c7d03fb743e28ad31f46fe8a9456212a7b13a9239e878b012776634f6b90c1187026ccf60091d5fc6f81241a912063f54a4496a071200cc2741327dc6975487a8cd2611b9bf603b76607c6d671a6baab2575c16a6e218d1113b62b1091e5be685d144e5764152bc38763b2b8c560d 0 128 0xbde4ab15a1e261340a80c1263d6fd410148c7d03fb743e28ad31f46fe8a9456212a7b13a9239e878b012776634f6b90c1187026ccf60091d5fc6f81241a912063f54a4496a071200cc2741327dc6975487a8cd2611b9bf603b76607c6d671a6baab2575c16a6e218d1113b62b1091e5be685d144e5764152bc38763b2b8c560d (by decide) rfl) (slice_packed 128 0xf4501e29dffcee31e036ec19075b9c75a2fdda523b88fc35c61c8079b7141d2fe20b14521a068d4dedfb4e2f7ca09267eb66652ff6b48703280c3d123e42c359c4346f653d3996108b3b8b4ee74fe67b48665671d4181532ff330a79dd9b1b2912355c039360a761e1e0110cf4f29c78af71151f3ffe345b23e54525f04cce17 0 128 0xf4501e29dffcee31e036ec19075b9c75a2fdda523b88fc35c61c8079b7141d2fe20b14521a068d4dedfb4e2f7ca09267eb66652ff6b48703280c3d123e42c359c4346f653d3996108b3b8b4ee74fe67b48665671d4181532ff330a79dd9b1b2912355c039360a761e1e0110cf4f29c78af71151f3ffe345b23e54525f04cce17 (by decide) rfl))))) ((slice_cat_left _ _ 0 65 (by decide)).trans ((slice_cat_left _ _ 0 65 (by decide)).trans (slice_packed 128 0x6d8d0d3e7ba211bb9c6c3e00525a168c61c93bd395713001dce41bf95ffa226fb56a77aa401f6f6d6a6025688b3a16c31e6555babd170f4611720000021c0222d100e27976ef9e5c7314e26b4dab9634aa5786045159577e3c4f684421b0442633ded152292c573927e8c3341cd7193870e4715567273143f94b2e6c7ac58626 0 65 0x22d100e27976ef9e5c7314e26b4dab9634aa5786045159577e3c4f684421b0442633ded152292c573927e8c3341cd7193870e4715567273143f94b2e6c7ac58626 (by decide) rfl)))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 37) (n := 91) (k := 128) (x := 0x2095204072a2434f0d01c10031d97465acf5813e9b50ec69c9d9283b2c1fe1352ab4c615a4073734b9103c170b44a80e4e81934647797f67ba69647058ee447d607c510ec1b9eb49909f90564470e146ca433111f54d165e4743c902e03ea86477a5901838e3fc0b4c036d0650b5290caf68de7c10384d7dca9fda34549ed122) (lo := 0x2e03ea86477a5901838e3fc0b4c036d0650b5290caf68de7c10384d7dca9fda34549ed122) (hi := 0x2095204072a2434f0d01c10031d97465acf5813e9b50ec69c9d9283b2c1fe1352ab4c615a4073734b9103c170b44a80e4e81934647797f67ba69647058ee447d607c510ec1b9eb49909f90564470e146ca433111f54d165e4743c9) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0xd7d9ac1872051175c78acc7de81308302aacfb3af7a38f5ed79cea35c04c1a553e1a496994916407baf97f557ed50219f3cb435d7941942d70e9d65de2ff766ef2ef8b561812a14f037f1943cd10e11c4221c77ef4ab57094dafb7) (y := 0x2e03ea86477a5901838e3fc0b4c036d0650b5290caf68de7c10384d7dca9fda34549ed122) (z := 0x2e03ea86477a5901838e3fc0b4c036d0650b5290caf68de7c10384d7dca9fda34549ed122d7d9ac1872051175c78acc7de81308302aacfb3af7a38f5ed79cea35c04c1a553e1a496994916407baf97f557ed50219f3cb435d7941942d70e9d65de2ff766ef2ef8b561812a14f037f1943cd10e11c4221c77ef4ab57094dafb7) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 37) (n := 91) (k := 128) (x := 0xbde4ab15a1e261340a80c1263d6fd410148c7d03fb743e28ad31f46fe8a9456212a7b13a9239e878b012776634f6b90c1187026ccf60091d5fc6f81241a912063f54a4496a071200cc2741327dc6975487a8cd2611b9bf603b76607c6d671a6baab2575c16a6e218d1113b62b1091e5be685d144e5764152bc38763b2b8c560d) (lo := 0x7c6d671a6baab2575c16a6e218d1113b62b1091e5be685d144e5764152bc38763b2b8c560d) (hi := 0xbde4ab15a1e261340a80c1263d6fd410148c7d03fb743e28ad31f46fe8a9456212a7b13a9239e878b012776634f6b90c1187026ccf60091d5fc6f81241a912063f54a4496a071200cc2741327dc6975487a8cd2611b9bf603b7660) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0x2095204072a2434f0d01c10031d97465acf5813e9b50ec69c9d9283b2c1fe1352ab4c615a4073734b9103c170b44a80e4e81934647797f67ba69647058ee447d607c510ec1b9eb49909f90564470e146ca433111f54d165e4743c9) (y := 0x7c6d671a6baab2575c16a6e218d1113b62b1091e5be685d144e5764152bc38763b2b8c560d) (z := 0x7c6d671a6baab2575c16a6e218d1113b62b1091e5be685d144e5764152bc38763b2b8c560d2095204072a2434f0d01c10031d97465acf5813e9b50ec69c9d9283b2c1fe1352ab4c615a4073734b9103c170b44a80e4e81934647797f67ba69647058ee447d607c510ec1b9eb49909f90564470e146ca433111f54d165e4743c9) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 37) (n := 91) (k := 128) (x := 0xf4501e29dffcee31e036ec19075b9c75a2fdda523b88fc35c61c8079b7141d2fe20b14521a068d4dedfb4e2f7ca09267eb66652ff6b48703280c3d123e42c359c4346f653d3996108b3b8b4ee74fe67b48665671d4181532ff330a79dd9b1b2912355c039360a761e1e0110cf4f29c78af71151f3ffe345b23e54525f04cce17) (lo := 0x79dd9b1b2912355c039360a761e1e0110cf4f29c78af71151f3ffe345b23e54525f04cce17) (hi := 0xf4501e29dffcee31e036ec19075b9c75a2fdda523b88fc35c61c8079b7141d2fe20b14521a068d4dedfb4e2f7ca09267eb66652ff6b48703280c3d123e42c359c4346f653d3996108b3b8b4ee74fe67b48665671d4181532ff330a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0xbde4ab15a1e261340a80c1263d6fd410148c7d03fb743e28ad31f46fe8a9456212a7b13a9239e878b012776634f6b90c1187026ccf60091d5fc6f81241a912063f54a4496a071200cc2741327dc6975487a8cd2611b9bf603b7660) (y := 0x79dd9b1b2912355c039360a761e1e0110cf4f29c78af71151f3ffe345b23e54525f04cce17) (z := 0x79dd9b1b2912355c039360a761e1e0110cf4f29c78af71151f3ffe345b23e54525f04cce17bde4ab15a1e261340a80c1263d6fd410148c7d03fb743e28ad31f46fe8a9456212a7b13a9239e878b012776634f6b90c1187026ccf60091d5fc6f81241a912063f54a4496a071200cc2741327dc6975487a8cd2611b9bf603b7660) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 37) (n := 28) (k := 65) (x := 0x22d100e27976ef9e5c7314e26b4dab9634aa5786045159577e3c4f684421b0442633ded152292c573927e8c3341cd7193870e4715567273143f94b2e6c7ac58626) (lo := 0x4421b0442633ded152292c573927e8c3341cd7193870e4715567273143f94b2e6c7ac58626) (hi := 0x22d100e27976ef9e5c7314e26b4dab9634aa5786045159577e3c4f68) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 91) (n := 37) (k := 128) (x := 0xf4501e29dffcee31e036ec19075b9c75a2fdda523b88fc35c61c8079b7141d2fe20b14521a068d4dedfb4e2f7ca09267eb66652ff6b48703280c3d123e42c359c4346f653d3996108b3b8b4ee74fe67b48665671d4181532ff330a) (y := 0x4421b0442633ded152292c573927e8c3341cd7193870e4715567273143f94b2e6c7ac58626) (z := 0x4421b0442633ded152292c573927e8c3341cd7193870e4715567273143f94b2e6c7ac58626f4501e29dffcee31e036ec19075b9c75a2fdda523b88fc35c61c8079b7141d2fe20b14521a068d4dedfb4e2f7ca09267eb66652ff6b48703280c3d123e42c359c4346f653d3996108b3b8b4ee74fe67b48665671d4181532ff330a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_24 : frameBytes tProof transferClaims 24 = some tFrame_24 := by
  refine frameBytes_of_parts tProof transferClaims tBody_24 24 540 [2] (by decide) tPieces_24 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 24 = 4000 by decide]
    have h1 : slice tProof 4000 5 = (Blob.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 4000 5 (by decide)).trans ((slice_cat_left _ _ 4000 5 (by decide)).trans ((slice_cat_left _ _ 4000 5 (by decide)).trans ((slice_cat_right_eq _ _ 4000 5 32 (by decide) (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans ((slice_cat_left _ _ 32 5 (by decide)).trans (slice_packed 128 0xd7d9ac1872051175c78acc7de81308302aacfb3af7a38f5ed79cea35c04c1a553e1a496994916407baf97f557ed50219f3cb435d7941942d70e9d65de2ff766ef2ef8b561812a14f037f1943cd10e11c4221c77ef4ab57094dafb70000021c0242d5e3683acd3a9f64d09499152c190a3e49da686bd0545e7e329a6566c240b6 32 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_24; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_24; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x2e03ea86477a5901838e3fc0b4c036d0650b5290caf68de7c10384d7dca9fda34549ed122d7d9ac1872051175c78acc7de81308302aacfb3af7a38f5ed79cea35c04c1a553e1a496994916407baf97f557ed50219f3cb435d7941942d70e9d65de2ff766ef2ef8b561812a14f037f1943cd10e11c4221c77ef4ab57094dafb7 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x7c6d671a6baab2575c16a6e218d1113b62b1091e5be685d144e5764152bc38763b2b8c560d2095204072a2434f0d01c10031d97465acf5813e9b50ec69c9d9283b2c1fe1352ab4c615a4073734b9103c170b44a80e4e81934647797f67ba69647058ee447d607c510ec1b9eb49909f90564470e146ca433111f54d165e4743c9 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x79dd9b1b2912355c039360a761e1e0110cf4f29c78af71151f3ffe345b23e54525f04cce17bde4ab15a1e261340a80c1263d6fd410148c7d03fb743e28ad31f46fe8a9456212a7b13a9239e878b012776634f6b90c1187026ccf60091d5fc6f81241a912063f54a4496a071200cc2741327dc6975487a8cd2611b9bf603b7660 (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x4421b0442633ded152292c573927e8c3341cd7193870e4715567273143f94b2e6c7ac58626f4501e29dffcee31e036ec19075b9c75a2fdda523b88fc35c61c8079b7141d2fe20b14521a068d4dedfb4e2f7ca09267eb66652ff6b48703280c3d123e42c359c4346f653d3996108b3b8b4ee74fe67b48665671d4181532ff330a (by decide)) (wordsOK_packed 7 0x22d100e27976ef9e5c7314e26b4dab9634aa5786045159577e3c4f68 (by decide))))))
theorem tFrame_len_24 : (tFrame_24).length = 547 := by
  unfold tFrame_24 tBody_24
  simp [le32, Blob.Sized_size]
theorem tFrame_sig_24 :
    (tFrame_24)[0]?.getD 0 = 0 ∧ (tFrame_24)[1]?.getD 0 = 184 ∧
    (tFrame_24)[2]?.getD 0 = 2 ∧ (tFrame_24)[3]?.getD 0 = 28 ∧
    (tFrame_24)[56]?.getD 0 = 249 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_24 tBody_24
  have hpre : ([0, 184] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x2e03ea86477a5901838e3fc0b4c036d0650b5290caf68de7c10384d7dca9fda34549ed122d7d9ac1872051175c78acc7de81308302aacfb3af7a38f5ed79cea35c04c1a553e1a496994916407baf97f557ed50219f3cb435d7941942d70e9d65de2ff766ef2ef8b561812a14f037f1943cd10e11c4221c77ef4ab57094dafb7 49]; decide

def tBody_25 : Bytes := ((Blob.packed 128 0x59525354680d0b355c2f2ced7f5dfc577e9d662e642c09bd1c63d3bc35d04b981798ab406728cd5537cedb8710d91b11629dee7127a283926c2a70fa591862aa285ca563579d6d8d0d3e7ba211bb9c6c3e00525a168c61c93bd395713001dce41bf95ffa226fb56a77aa401f6f6d6a6025688b3a16c31e6555babd170f461172).data ++ ((Blob.packed 128 0x14480c3c647dd1a714244da857e02c564552b4fb06de54f1555ea23b2646eb63305fc93770e14cf06bedc2663f17c1d30b89a8043044c94444aaee2810d57c124a97c3db5ae67d613d263b8f61827ecc4a46194b77be09a6743fc91d41a617ac6b66ba902d6684f26355917f15332c9313f5f70e02b18fb47d64f8321407dcab).data ++ ((Blob.packed 128 0x627e91ad515daf1656db75c232f5969351ca696b6ac349aa695ee3586e4110ef5a48a5b802ab451430890f4439c1240b4deb20056159c4cb0ad478246b40346851fe39423dcc394a5bffcd0907b196f95214f90b2d18dfdf67d5559a1d3d7e9677e40c8f17f36acf156082703f796cfc5d0b88d8082cef6b6825029a7499a73d).data ++ ((Blob.packed 128 0x58693312e76f60c3928c7b30911334d21cfc19c10a684f22c05308e01eaca7d51a7e2631225f9ed4eb4456809d76a0a6cb45a9d5d069716169468891c654157731abc5575499e6e216905f37481d4596e492e612b11b40c68b0dc91568ad8585541cb7052be93d67326ce913d3cafa5333643362f4674a50f0fefc169dd7526).data ++ (Blob.packed 28 0x351a9ee515724e361e2fffba0981bde5116c2d245d770ca61083c8ba).data))))
def tFrame_25 : Bytes := [0, 185] ++ ([2] ++ le32 540) ++ tBody_25
theorem tPieces_25 : Sequential.pieces tProof transferClaims 25 540 = tBody_25 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 25 540 = slice x 4550 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_25
  refine (((slice_cat_left _ _ 4550 540 (by decide)).trans ((slice_cat_left _ _ 4550 540 (by decide)).trans ((slice_cat_left _ _ 4550 540 (by decide)).trans ((slice_cat_right_eq _ _ 4550 540 582 (by decide) (by decide)).trans ((slice_cat_left _ _ 582 540 (by decide)).trans ((slice_cat_split_eq _ _ 582 540 442 98 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_right_eq _ _ 582 442 70 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 70 442 186 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 70 186 58 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x6d8d0d3e7ba211bb9c6c3e00525a168c61c93bd395713001dce41bf95ffa226fb56a77aa401f6f6d6a6025688b3a16c31e6555babd170f4611720000021c0222d100e27976ef9e5c7314e26b4dab9634aa5786045159577e3c4f684421b0442633ded152292c573927e8c3341cd7193870e4715567273143f94b2e6c7ac58626 70 58 0x6d8d0d3e7ba211bb9c6c3e00525a168c61c93bd395713001dce41bf95ffa226fb56a77aa401f6f6d6a6025688b3a16c31e6555babd170f461172 (by decide) rfl) (slice_packed 128 0x7d613d263b8f61827ecc4a46194b77be09a6743fc91d41a617ac6b66ba902d6684f26355917f15332c9313f5f70e02b18fb47d64f8321407dcab59525354680d0b355c2f2ced7f5dfc577e9d662e642c09bd1c63d3bc35d04b981798ab406728cd5537cedb8710d91b11629dee7127a283926c2a70fa591862aa285ca563579d 0 128 0x7d613d263b8f61827ecc4a46194b77be09a6743fc91d41a617ac6b66ba902d6684f26355917f15332c9313f5f70e02b18fb47d64f8321407dcab59525354680d0b355c2f2ced7f5dfc577e9d662e642c09bd1c63d3bc35d04b981798ab406728cd5537cedb8710d91b11629dee7127a283926c2a70fa591862aa285ca563579d (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x394a5bffcd0907b196f95214f90b2d18dfdf67d5559a1d3d7e9677e40c8f17f36acf156082703f796cfc5d0b88d8082cef6b6825029a7499a73d14480c3c647dd1a714244da857e02c564552b4fb06de54f1555ea23b2646eb63305fc93770e14cf06bedc2663f17c1d30b89a8043044c94444aaee2810d57c124a97c3db5ae6 0 128 0x394a5bffcd0907b196f95214f90b2d18dfdf67d5559a1d3d7e9677e40c8f17f36acf156082703f796cfc5d0b88d8082cef6b6825029a7499a73d14480c3c647dd1a714244da857e02c564552b4fb06de54f1555ea23b2646eb63305fc93770e14cf06bedc2663f17c1d30b89a8043044c94444aaee2810d57c124a97c3db5ae6 (by decide) rfl) (slice_packed 128 0x9e6e216905f37481d4596e492e612b11b40c68b0dc91568ad8585541cb7052be93d67326ce913d3cafa5333643362f4674a50f0fefc169dd7526627e91ad515daf1656db75c232f5969351ca696b6ac349aa695ee3586e4110ef5a48a5b802ab451430890f4439c1240b4deb20056159c4cb0ad478246b40346851fe39423dcc 0 128 0x9e6e216905f37481d4596e492e612b11b40c68b0dc91568ad8585541cb7052be93d67326ce913d3cafa5333643362f4674a50f0fefc169dd7526627e91ad515daf1656db75c232f5969351ca696b6ac349aa695ee3586e4110ef5a48a5b802ab451430890f4439c1240b4deb20056159c4cb0ad478246b40346851fe39423dcc (by decide) rfl)))))) ((slice_cat_left _ _ 0 98 (by decide)).trans ((slice_cat_left _ _ 0 98 (by decide)).trans ((slice_cat_left _ _ 0 98 (by decide)).trans (slice_packed 128 0xe92fc509b92c9bf33741e2ff3c3218eb6b0f61a24578adbf7c0000021c02351a9ee515724e361e2fffba0981bde5116c2d245d770ca61083c8ba058693312e76f60c3928c7b30911334d21cfc19c10a684f22c05308e01eaca7d51a7e2631225f9ed4eb4456809d76a0a6cb45a9d5d069716169468891c654157731abc557549 0 98 0x351a9ee515724e361e2fffba0981bde5116c2d245d770ca61083c8ba058693312e76f60c3928c7b30911334d21cfc19c10a684f22c05308e01eaca7d51a7e2631225f9ed4eb4456809d76a0a6cb45a9d5d069716169468891c654157731abc557549 (by decide) rfl)))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 70) (n := 58) (k := 128) (x := 0x7d613d263b8f61827ecc4a46194b77be09a6743fc91d41a617ac6b66ba902d6684f26355917f15332c9313f5f70e02b18fb47d64f8321407dcab59525354680d0b355c2f2ced7f5dfc577e9d662e642c09bd1c63d3bc35d04b981798ab406728cd5537cedb8710d91b11629dee7127a283926c2a70fa591862aa285ca563579d) (lo := 0x59525354680d0b355c2f2ced7f5dfc577e9d662e642c09bd1c63d3bc35d04b981798ab406728cd5537cedb8710d91b11629dee7127a283926c2a70fa591862aa285ca563579d) (hi := 0x7d613d263b8f61827ecc4a46194b77be09a6743fc91d41a617ac6b66ba902d6684f26355917f15332c9313f5f70e02b18fb47d64f8321407dcab) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0x6d8d0d3e7ba211bb9c6c3e00525a168c61c93bd395713001dce41bf95ffa226fb56a77aa401f6f6d6a6025688b3a16c31e6555babd170f461172) (y := 0x59525354680d0b355c2f2ced7f5dfc577e9d662e642c09bd1c63d3bc35d04b981798ab406728cd5537cedb8710d91b11629dee7127a283926c2a70fa591862aa285ca563579d) (z := 0x59525354680d0b355c2f2ced7f5dfc577e9d662e642c09bd1c63d3bc35d04b981798ab406728cd5537cedb8710d91b11629dee7127a283926c2a70fa591862aa285ca563579d6d8d0d3e7ba211bb9c6c3e00525a168c61c93bd395713001dce41bf95ffa226fb56a77aa401f6f6d6a6025688b3a16c31e6555babd170f461172) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 70) (n := 58) (k := 128) (x := 0x394a5bffcd0907b196f95214f90b2d18dfdf67d5559a1d3d7e9677e40c8f17f36acf156082703f796cfc5d0b88d8082cef6b6825029a7499a73d14480c3c647dd1a714244da857e02c564552b4fb06de54f1555ea23b2646eb63305fc93770e14cf06bedc2663f17c1d30b89a8043044c94444aaee2810d57c124a97c3db5ae6) (lo := 0x14480c3c647dd1a714244da857e02c564552b4fb06de54f1555ea23b2646eb63305fc93770e14cf06bedc2663f17c1d30b89a8043044c94444aaee2810d57c124a97c3db5ae6) (hi := 0x394a5bffcd0907b196f95214f90b2d18dfdf67d5559a1d3d7e9677e40c8f17f36acf156082703f796cfc5d0b88d8082cef6b6825029a7499a73d) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0x7d613d263b8f61827ecc4a46194b77be09a6743fc91d41a617ac6b66ba902d6684f26355917f15332c9313f5f70e02b18fb47d64f8321407dcab) (y := 0x14480c3c647dd1a714244da857e02c564552b4fb06de54f1555ea23b2646eb63305fc93770e14cf06bedc2663f17c1d30b89a8043044c94444aaee2810d57c124a97c3db5ae6) (z := 0x14480c3c647dd1a714244da857e02c564552b4fb06de54f1555ea23b2646eb63305fc93770e14cf06bedc2663f17c1d30b89a8043044c94444aaee2810d57c124a97c3db5ae67d613d263b8f61827ecc4a46194b77be09a6743fc91d41a617ac6b66ba902d6684f26355917f15332c9313f5f70e02b18fb47d64f8321407dcab) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 70) (n := 58) (k := 128) (x := 0x9e6e216905f37481d4596e492e612b11b40c68b0dc91568ad8585541cb7052be93d67326ce913d3cafa5333643362f4674a50f0fefc169dd7526627e91ad515daf1656db75c232f5969351ca696b6ac349aa695ee3586e4110ef5a48a5b802ab451430890f4439c1240b4deb20056159c4cb0ad478246b40346851fe39423dcc) (lo := 0x627e91ad515daf1656db75c232f5969351ca696b6ac349aa695ee3586e4110ef5a48a5b802ab451430890f4439c1240b4deb20056159c4cb0ad478246b40346851fe39423dcc) (hi := 0x9e6e216905f37481d4596e492e612b11b40c68b0dc91568ad8585541cb7052be93d67326ce913d3cafa5333643362f4674a50f0fefc169dd7526) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0x394a5bffcd0907b196f95214f90b2d18dfdf67d5559a1d3d7e9677e40c8f17f36acf156082703f796cfc5d0b88d8082cef6b6825029a7499a73d) (y := 0x627e91ad515daf1656db75c232f5969351ca696b6ac349aa695ee3586e4110ef5a48a5b802ab451430890f4439c1240b4deb20056159c4cb0ad478246b40346851fe39423dcc) (z := 0x627e91ad515daf1656db75c232f5969351ca696b6ac349aa695ee3586e4110ef5a48a5b802ab451430890f4439c1240b4deb20056159c4cb0ad478246b40346851fe39423dcc394a5bffcd0907b196f95214f90b2d18dfdf67d5559a1d3d7e9677e40c8f17f36acf156082703f796cfc5d0b88d8082cef6b6825029a7499a73d) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd_end (m := 70) (n := 28) (k := 98) (x := 0x351a9ee515724e361e2fffba0981bde5116c2d245d770ca61083c8ba058693312e76f60c3928c7b30911334d21cfc19c10a684f22c05308e01eaca7d51a7e2631225f9ed4eb4456809d76a0a6cb45a9d5d069716169468891c654157731abc557549) (lo := 0x58693312e76f60c3928c7b30911334d21cfc19c10a684f22c05308e01eaca7d51a7e2631225f9ed4eb4456809d76a0a6cb45a9d5d069716169468891c654157731abc557549) (hi := 0x351a9ee515724e361e2fffba0981bde5116c2d245d770ca61083c8ba) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 58) (n := 70) (k := 128) (x := 0x9e6e216905f37481d4596e492e612b11b40c68b0dc91568ad8585541cb7052be93d67326ce913d3cafa5333643362f4674a50f0fefc169dd7526) (y := 0x58693312e76f60c3928c7b30911334d21cfc19c10a684f22c05308e01eaca7d51a7e2631225f9ed4eb4456809d76a0a6cb45a9d5d069716169468891c654157731abc557549) (z := 0x58693312e76f60c3928c7b30911334d21cfc19c10a684f22c05308e01eaca7d51a7e2631225f9ed4eb4456809d76a0a6cb45a9d5d069716169468891c654157731abc5575499e6e216905f37481d4596e492e612b11b40c68b0dc91568ad8585541cb7052be93d67326ce913d3cafa5333643362f4674a50f0fefc169dd7526) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  rfl
theorem tFrameBytes_25 : frameBytes tProof transferClaims 25 = some tFrame_25 := by
  refine frameBytes_of_parts tProof transferClaims tBody_25 25 540 [2] (by decide) tPieces_25 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 25 = 4545 by decide]
    have h1 : slice tProof 4545 5 = (Blob.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 4545 5 (by decide)).trans ((slice_cat_left _ _ 4545 5 (by decide)).trans ((slice_cat_left _ _ 4545 5 (by decide)).trans ((slice_cat_right_eq _ _ 4545 5 577 (by decide) (by decide)).trans ((slice_cat_left _ _ 577 5 (by decide)).trans ((slice_cat_left _ _ 577 5 (by decide)).trans ((slice_cat_right_eq _ _ 577 5 65 (by decide) (by decide)).trans ((slice_cat_left _ _ 65 5 (by decide)).trans ((slice_cat_left _ _ 65 5 (by decide)).trans (slice_packed 128 0x6d8d0d3e7ba211bb9c6c3e00525a168c61c93bd395713001dce41bf95ffa226fb56a77aa401f6f6d6a6025688b3a16c31e6555babd170f4611720000021c0222d100e27976ef9e5c7314e26b4dab9634aa5786045159577e3c4f684421b0442633ded152292c573927e8c3341cd7193870e4715567273143f94b2e6c7ac58626 65 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_25; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_25; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x59525354680d0b355c2f2ced7f5dfc577e9d662e642c09bd1c63d3bc35d04b981798ab406728cd5537cedb8710d91b11629dee7127a283926c2a70fa591862aa285ca563579d6d8d0d3e7ba211bb9c6c3e00525a168c61c93bd395713001dce41bf95ffa226fb56a77aa401f6f6d6a6025688b3a16c31e6555babd170f461172 (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x14480c3c647dd1a714244da857e02c564552b4fb06de54f1555ea23b2646eb63305fc93770e14cf06bedc2663f17c1d30b89a8043044c94444aaee2810d57c124a97c3db5ae67d613d263b8f61827ecc4a46194b77be09a6743fc91d41a617ac6b66ba902d6684f26355917f15332c9313f5f70e02b18fb47d64f8321407dcab (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x627e91ad515daf1656db75c232f5969351ca696b6ac349aa695ee3586e4110ef5a48a5b802ab451430890f4439c1240b4deb20056159c4cb0ad478246b40346851fe39423dcc394a5bffcd0907b196f95214f90b2d18dfdf67d5559a1d3d7e9677e40c8f17f36acf156082703f796cfc5d0b88d8082cef6b6825029a7499a73d (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x58693312e76f60c3928c7b30911334d21cfc19c10a684f22c05308e01eaca7d51a7e2631225f9ed4eb4456809d76a0a6cb45a9d5d069716169468891c654157731abc5575499e6e216905f37481d4596e492e612b11b40c68b0dc91568ad8585541cb7052be93d67326ce913d3cafa5333643362f4674a50f0fefc169dd7526 (by decide)) (wordsOK_packed 7 0x351a9ee515724e361e2fffba0981bde5116c2d245d770ca61083c8ba (by decide))))))
theorem tFrame_len_25 : (tFrame_25).length = 547 := by
  unfold tFrame_25 tBody_25
  simp [le32, Blob.Sized_size]
theorem tFrame_sig_25 :
    (tFrame_25)[0]?.getD 0 = 0 ∧ (tFrame_25)[1]?.getD 0 = 185 ∧
    (tFrame_25)[2]?.getD 0 = 2 ∧ (tFrame_25)[3]?.getD 0 = 28 ∧
    (tFrame_25)[56]?.getD 0 = 156 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_25 tBody_25
  have hpre : ([0, 185] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x59525354680d0b355c2f2ced7f5dfc577e9d662e642c09bd1c63d3bc35d04b981798ab406728cd5537cedb8710d91b11629dee7127a283926c2a70fa591862aa285ca563579d6d8d0d3e7ba211bb9c6c3e00525a168c61c93bd395713001dce41bf95ffa226fb56a77aa401f6f6d6a6025688b3a16c31e6555babd170f461172 49]; decide

def tBody_26 : Bytes := ((Blob.packed 128 0x1e5369c4513a47b95f97f5236ab6fa582af0a96b777151ca46ac31b146345d2e75959e002e8c55ac268dc249603aed5b6639ad290865145a476813ab5b35dcc833bb064908f479a843b4ccd373ced9ec2aaae1cc7beb89eb64c6afb572bba7756205bf3969b290e92fc509b92c9bf33741e2ff3c3218eb6b0f61a24578adbf7c).data ++ ((Blob.packed 128 0x474672a4656c5ec441c2e3761944ba2949f6610147921a1b73009a9437d8c83b3f2f16427aaa475572fd9eaf22df57c44f280d404dde30e206f8110f2aa4f6667fba72f15c324db22b38a2225362230529a587bd4ba13e9102b5999b637c73890dbbc04177743b980772608c0bb5034a4938d52c62db28f0019816e43701a409).data ++ ((Blob.packed 128 0x5f64909328d4a4ba18e3875a52384d5f45571901642ff02b26210df51bea9dd377c5a9d11e76f61f6263ad627287de3508534be7665c2d647e70e6627e3fd56a5211487e0ecd57d4407c302362d667600a5430487e627a9e7b6f7f9655081a031207493a2c488bd3328960df7eedadeb4b7bf0e064b7bbd41ce7f7d16c5e151a).data ++ ((Blob.packed 128 0x4fca5d7d1f58f6d312efd9fc212ad9d636663bea2536a95950d8f57961dc87a877ab147210ac3909404c9878109a726f03c15f502426e6e3631da8c630f1f1934b57fcbf4e8cda217ed98dc60cad42e86226ab24683c3fcc249dd6ae367075a875e8cf1e7689744b52c5eeb35eeb5895486696de6a61232028328903590469df).data ++ (Blob.packed 28 0x102565920bf5dd55257755241e227cb34f6dfd6e5d64a1e83ae6e245).data))))
def tFrame_26 : Bytes := [0, 186] ++ ([2] ++ le32 540) ++ tBody_26
theorem tPieces_26 : Sequential.pieces tProof transferClaims 26 540 = tBody_26 := by
  have h0 : ∀ x cl, Sequential.pieces x cl 26 540 = slice x 5095 540 :=
    fun _ _ => by unfold Sequential.pieces recordOffset; simp
  rw [h0, tProof_eq]; unfold tBody_26
  refine (((slice_cat_left _ _ 5095 540 (by decide)).trans ((slice_cat_left _ _ 5095 540 (by decide)).trans ((slice_cat_left _ _ 5095 540 (by decide)).trans ((slice_cat_right_eq _ _ 5095 540 1127 (by decide) (by decide)).trans ((slice_cat_left _ _ 1127 540 (by decide)).trans ((slice_cat_right_eq _ _ 1127 540 103 (by decide) (by decide)).trans ((slice_cat_split_eq _ _ 103 540 409 131 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 103 409 153 256 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) ((slice_cat_split_eq _ _ 103 153 25 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xe92fc509b92c9bf33741e2ff3c3218eb6b0f61a24578adbf7c0000021c02351a9ee515724e361e2fffba0981bde5116c2d245d770ca61083c8ba058693312e76f60c3928c7b30911334d21cfc19c10a684f22c05308e01eaca7d51a7e2631225f9ed4eb4456809d76a0a6cb45a9d5d069716169468891c654157731abc557549 103 25 0xe92fc509b92c9bf33741e2ff3c3218eb6b0f61a24578adbf7c (by decide) rfl) (slice_packed 128 0x980772608c0bb5034a4938d52c62db28f0019816e43701a4091e5369c4513a47b95f97f5236ab6fa582af0a96b777151ca46ac31b146345d2e75959e002e8c55ac268dc249603aed5b6639ad290865145a476813ab5b35dcc833bb064908f479a843b4ccd373ced9ec2aaae1cc7beb89eb64c6afb572bba7756205bf3969b290 0 128 0x980772608c0bb5034a4938d52c62db28f0019816e43701a4091e5369c4513a47b95f97f5236ab6fa582af0a96b777151ca46ac31b146345d2e75959e002e8c55ac268dc249603aed5b6639ad290865145a476813ab5b35dcc833bb064908f479a843b4ccd373ced9ec2aaae1cc7beb89eb64c6afb572bba7756205bf3969b290 (by decide) rfl))) ((slice_cat_split_eq _ _ 0 256 128 128 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0xd3328960df7eedadeb4b7bf0e064b7bbd41ce7f7d16c5e151a474672a4656c5ec441c2e3761944ba2949f6610147921a1b73009a9437d8c83b3f2f16427aaa475572fd9eaf22df57c44f280d404dde30e206f8110f2aa4f6667fba72f15c324db22b38a2225362230529a587bd4ba13e9102b5999b637c73890dbbc04177743b 0 128 0xd3328960df7eedadeb4b7bf0e064b7bbd41ce7f7d16c5e151a474672a4656c5ec441c2e3761944ba2949f6610147921a1b73009a9437d8c83b3f2f16427aaa475572fd9eaf22df57c44f280d404dde30e206f8110f2aa4f6667fba72f15c324db22b38a2225362230529a587bd4ba13e9102b5999b637c73890dbbc04177743b (by decide) rfl) (slice_packed 128 0x4b52c5eeb35eeb5895486696de6a61232028328903590469df5f64909328d4a4ba18e3875a52384d5f45571901642ff02b26210df51bea9dd377c5a9d11e76f61f6263ad627287de3508534be7665c2d647e70e6627e3fd56a5211487e0ecd57d4407c302362d667600a5430487e627a9e7b6f7f9655081a031207493a2c488b 0 128 0x4b52c5eeb35eeb5895486696de6a61232028328903590469df5f64909328d4a4ba18e3875a52384d5f45571901642ff02b26210df51bea9dd377c5a9d11e76f61f6263ad627287de3508534be7665c2d647e70e6627e3fd56a5211487e0ecd57d4407c302362d667600a5430487e627a9e7b6f7f9655081a031207493a2c488b (by decide) rfl))))) ((slice_cat_left _ _ 0 131 (by decide)).trans ((slice_cat_split_eq _ _ 0 131 128 3 (by decide) (by decide) (by decide) (by decide)).trans (congrArg₂ (· ++ ·) (slice_packed 128 0x920bf5dd55257755241e227cb34f6dfd6e5d64a1e83ae6e2454fca5d7d1f58f6d312efd9fc212ad9d636663bea2536a95950d8f57961dc87a877ab147210ac3909404c9878109a726f03c15f502426e6e3631da8c630f1f1934b57fcbf4e8cda217ed98dc60cad42e86226ab24683c3fcc249dd6ae367075a875e8cf1e768974 0 128 0x920bf5dd55257755241e227cb34f6dfd6e5d64a1e83ae6e2454fca5d7d1f58f6d312efd9fc212ad9d636663bea2536a95950d8f57961dc87a877ab147210ac3909404c9878109a726f03c15f502426e6e3631da8c630f1f1934b57fcbf4e8cda217ed98dc60cad42e86226ab24683c3fcc249dd6ae367075a875e8cf1e768974 (by decide) rfl) (slice_packed 128 0x566d78cc3dfbe5204be855aa143583da164303ef3c66d1dc671294886d67b8d605f07b8c20b9d11c15ccde50183fa75c204c151226a15ebd595cb84941e749232249704e640513e810dfeb383b4bba93304340c14c4cf8685c9e15fa0a1157a06b1041f47ddee0e550deae7905b5c92d4a0474c36ad54a8b0000096003102565 0 3 0x102565 (by decide) rfl))))))))))))).trans ?_
  try simp only [List.append_assoc]
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0x980772608c0bb5034a4938d52c62db28f0019816e43701a4091e5369c4513a47b95f97f5236ab6fa582af0a96b777151ca46ac31b146345d2e75959e002e8c55ac268dc249603aed5b6639ad290865145a476813ab5b35dcc833bb064908f479a843b4ccd373ced9ec2aaae1cc7beb89eb64c6afb572bba7756205bf3969b290) (lo := 0x1e5369c4513a47b95f97f5236ab6fa582af0a96b777151ca46ac31b146345d2e75959e002e8c55ac268dc249603aed5b6639ad290865145a476813ab5b35dcc833bb064908f479a843b4ccd373ced9ec2aaae1cc7beb89eb64c6afb572bba7756205bf3969b290) (hi := 0x980772608c0bb5034a4938d52c62db28f0019816e43701a409) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0xe92fc509b92c9bf33741e2ff3c3218eb6b0f61a24578adbf7c) (y := 0x1e5369c4513a47b95f97f5236ab6fa582af0a96b777151ca46ac31b146345d2e75959e002e8c55ac268dc249603aed5b6639ad290865145a476813ab5b35dcc833bb064908f479a843b4ccd373ced9ec2aaae1cc7beb89eb64c6afb572bba7756205bf3969b290) (z := 0x1e5369c4513a47b95f97f5236ab6fa582af0a96b777151ca46ac31b146345d2e75959e002e8c55ac268dc249603aed5b6639ad290865145a476813ab5b35dcc833bb064908f479a843b4ccd373ced9ec2aaae1cc7beb89eb64c6afb572bba7756205bf3969b290e92fc509b92c9bf33741e2ff3c3218eb6b0f61a24578adbf7c) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0xd3328960df7eedadeb4b7bf0e064b7bbd41ce7f7d16c5e151a474672a4656c5ec441c2e3761944ba2949f6610147921a1b73009a9437d8c83b3f2f16427aaa475572fd9eaf22df57c44f280d404dde30e206f8110f2aa4f6667fba72f15c324db22b38a2225362230529a587bd4ba13e9102b5999b637c73890dbbc04177743b) (lo := 0x474672a4656c5ec441c2e3761944ba2949f6610147921a1b73009a9437d8c83b3f2f16427aaa475572fd9eaf22df57c44f280d404dde30e206f8110f2aa4f6667fba72f15c324db22b38a2225362230529a587bd4ba13e9102b5999b637c73890dbbc04177743b) (hi := 0xd3328960df7eedadeb4b7bf0e064b7bbd41ce7f7d16c5e151a) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0x980772608c0bb5034a4938d52c62db28f0019816e43701a409) (y := 0x474672a4656c5ec441c2e3761944ba2949f6610147921a1b73009a9437d8c83b3f2f16427aaa475572fd9eaf22df57c44f280d404dde30e206f8110f2aa4f6667fba72f15c324db22b38a2225362230529a587bd4ba13e9102b5999b637c73890dbbc04177743b) (z := 0x474672a4656c5ec441c2e3761944ba2949f6610147921a1b73009a9437d8c83b3f2f16427aaa475572fd9eaf22df57c44f280d404dde30e206f8110f2aa4f6667fba72f15c324db22b38a2225362230529a587bd4ba13e9102b5999b637c73890dbbc04177743b980772608c0bb5034a4938d52c62db28f0019816e43701a409) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0x4b52c5eeb35eeb5895486696de6a61232028328903590469df5f64909328d4a4ba18e3875a52384d5f45571901642ff02b26210df51bea9dd377c5a9d11e76f61f6263ad627287de3508534be7665c2d647e70e6627e3fd56a5211487e0ecd57d4407c302362d667600a5430487e627a9e7b6f7f9655081a031207493a2c488b) (lo := 0x5f64909328d4a4ba18e3875a52384d5f45571901642ff02b26210df51bea9dd377c5a9d11e76f61f6263ad627287de3508534be7665c2d647e70e6627e3fd56a5211487e0ecd57d4407c302362d667600a5430487e627a9e7b6f7f9655081a031207493a2c488b) (hi := 0x4b52c5eeb35eeb5895486696de6a61232028328903590469df) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0xd3328960df7eedadeb4b7bf0e064b7bbd41ce7f7d16c5e151a) (y := 0x5f64909328d4a4ba18e3875a52384d5f45571901642ff02b26210df51bea9dd377c5a9d11e76f61f6263ad627287de3508534be7665c2d647e70e6627e3fd56a5211487e0ecd57d4407c302362d667600a5430487e627a9e7b6f7f9655081a031207493a2c488b) (z := 0x5f64909328d4a4ba18e3875a52384d5f45571901642ff02b26210df51bea9dd377c5a9d11e76f61f6263ad627287de3508534be7665c2d647e70e6627e3fd56a5211487e0ecd57d4407c302362d667600a5430487e627a9e7b6f7f9655081a031207493a2c488bd3328960df7eedadeb4b7bf0e064b7bbd41ce7f7d16c5e151a) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_split_snd (m := 103) (n := 25) (k := 128) (x := 0x920bf5dd55257755241e227cb34f6dfd6e5d64a1e83ae6e2454fca5d7d1f58f6d312efd9fc212ad9d636663bea2536a95950d8f57961dc87a877ab147210ac3909404c9878109a726f03c15f502426e6e3631da8c630f1f1934b57fcbf4e8cda217ed98dc60cad42e86226ab24683c3fcc249dd6ae367075a875e8cf1e768974) (lo := 0x4fca5d7d1f58f6d312efd9fc212ad9d636663bea2536a95950d8f57961dc87a877ab147210ac3909404c9878109a726f03c15f502426e6e3631da8c630f1f1934b57fcbf4e8cda217ed98dc60cad42e86226ab24683c3fcc249dd6ae367075a875e8cf1e768974) (hi := 0x920bf5dd55257755241e227cb34f6dfd6e5d64a1e83ae6e245) rfl rfl rfl).trans ?_
  refine (packed_append_head (m := 25) (n := 103) (k := 128) (x := 0x4b52c5eeb35eeb5895486696de6a61232028328903590469df) (y := 0x4fca5d7d1f58f6d312efd9fc212ad9d636663bea2536a95950d8f57961dc87a877ab147210ac3909404c9878109a726f03c15f502426e6e3631da8c630f1f1934b57fcbf4e8cda217ed98dc60cad42e86226ab24683c3fcc249dd6ae367075a875e8cf1e768974) (z := 0x4fca5d7d1f58f6d312efd9fc212ad9d636663bea2536a95950d8f57961dc87a877ab147210ac3909404c9878109a726f03c15f502426e6e3631da8c630f1f1934b57fcbf4e8cda217ed98dc60cad42e86226ab24683c3fcc249dd6ae367075a875e8cf1e7689744b52c5eeb35eeb5895486696de6a61232028328903590469df) rfl rfl).trans ?_
  apply congrArg (_ ++ ·)
  refine (packed_append_k (m := 25) (n := 3) (k := 28) (x := 0x920bf5dd55257755241e227cb34f6dfd6e5d64a1e83ae6e245) (y := 0x102565) (z := 0x102565920bf5dd55257755241e227cb34f6dfd6e5d64a1e83ae6e245) rfl rfl).trans ?_
  rfl
theorem tFrameBytes_26 : frameBytes tProof transferClaims 26 = some tFrame_26 := by
  refine frameBytes_of_parts tProof transferClaims tBody_26 26 540 [2] (by decide) tPieces_26 ?_ ?_ ?_
  · intro _
    rw [show recordOffset 26 = 5090 by decide]
    have h1 : slice tProof 5090 5 = (Blob.packed 5 0x21c02).data := by
      rw [tProof_eq]; refine (((slice_cat_left _ _ 5090 5 (by decide)).trans ((slice_cat_left _ _ 5090 5 (by decide)).trans ((slice_cat_left _ _ 5090 5 (by decide)).trans ((slice_cat_right_eq _ _ 5090 5 1122 (by decide) (by decide)).trans ((slice_cat_left _ _ 1122 5 (by decide)).trans ((slice_cat_right_eq _ _ 1122 5 98 (by decide) (by decide)).trans ((slice_cat_left _ _ 98 5 (by decide)).trans ((slice_cat_left _ _ 98 5 (by decide)).trans ((slice_cat_left _ _ 98 5 (by decide)).trans (slice_packed 128 0xe92fc509b92c9bf33741e2ff3c3218eb6b0f61a24578adbf7c0000021c02351a9ee515724e361e2fffba0981bde5116c2d245d770ca61083c8ba058693312e76f60c3928c7b30911334d21cfc19c10a684f22c05308e01eaca7d51a7e2631225f9ed4eb4456809d76a0a6cb45a9d5d069716169468891c654157731abc557549 98 5 0x21c02 (by decide) rfl))))))))))).trans ?_
      rfl
    have h2 : ([2] ++ le32 540) = (Blob.packed 5 0x21c02).data :=
      eq_packed_of_check _ 5 0x21c02 rfl rfl
    exact h1.trans h2.symm
  · unfold tBody_26; simp only [List.length_append, Blob.Sized_size]
  · intro _; rw [ite_eq_right (by decide)]
    unfold tBody_26; exact (wordsOK_append _ _ 128 412 (by decide) (wordsOK_packed 32 0x1e5369c4513a47b95f97f5236ab6fa582af0a96b777151ca46ac31b146345d2e75959e002e8c55ac268dc249603aed5b6639ad290865145a476813ab5b35dcc833bb064908f479a843b4ccd373ced9ec2aaae1cc7beb89eb64c6afb572bba7756205bf3969b290e92fc509b92c9bf33741e2ff3c3218eb6b0f61a24578adbf7c (by decide)) (wordsOK_append _ _ 128 284 (by decide) (wordsOK_packed 32 0x474672a4656c5ec441c2e3761944ba2949f6610147921a1b73009a9437d8c83b3f2f16427aaa475572fd9eaf22df57c44f280d404dde30e206f8110f2aa4f6667fba72f15c324db22b38a2225362230529a587bd4ba13e9102b5999b637c73890dbbc04177743b980772608c0bb5034a4938d52c62db28f0019816e43701a409 (by decide)) (wordsOK_append _ _ 128 156 (by decide) (wordsOK_packed 32 0x5f64909328d4a4ba18e3875a52384d5f45571901642ff02b26210df51bea9dd377c5a9d11e76f61f6263ad627287de3508534be7665c2d647e70e6627e3fd56a5211487e0ecd57d4407c302362d667600a5430487e627a9e7b6f7f9655081a031207493a2c488bd3328960df7eedadeb4b7bf0e064b7bbd41ce7f7d16c5e151a (by decide)) (wordsOK_append _ _ 128 28 (by decide) (wordsOK_packed 32 0x4fca5d7d1f58f6d312efd9fc212ad9d636663bea2536a95950d8f57961dc87a877ab147210ac3909404c9878109a726f03c15f502426e6e3631da8c630f1f1934b57fcbf4e8cda217ed98dc60cad42e86226ab24683c3fcc249dd6ae367075a875e8cf1e7689744b52c5eeb35eeb5895486696de6a61232028328903590469df (by decide)) (wordsOK_packed 7 0x102565920bf5dd55257755241e227cb34f6dfd6e5d64a1e83ae6e245 (by decide))))))
theorem tFrame_len_26 : (tFrame_26).length = 547 := by
  unfold tFrame_26 tBody_26
  simp [le32, Blob.Sized_size]
theorem tFrame_sig_26 :
    (tFrame_26)[0]?.getD 0 = 0 ∧ (tFrame_26)[1]?.getD 0 = 186 ∧
    (tFrame_26)[2]?.getD 0 = 2 ∧ (tFrame_26)[3]?.getD 0 = 28 ∧
    (tFrame_26)[56]?.getD 0 = 217 := by
  refine ⟨by rfl, by rfl, by rfl, by rfl, ?_⟩
  unfold tFrame_26 tBody_26
  have hpre : ([0, 186] ++ ([2] ++ le32 540) : Bytes).length = 7 := by decide
  rw [List.getElem?_append_right (by rw [hpre]; decide), hpre]
  rw [List.getElem?_append_left (by rw [Blob.Sized_size]; decide)]
  rw [packed_getElem? 128 0x1e5369c4513a47b95f97f5236ab6fa582af0a96b777151ca46ac31b146345d2e75959e002e8c55ac268dc249603aed5b6639ad290865145a476813ab5b35dcc833bb064908f479a843b4ccd373ced9ec2aaae1cc7beb89eb64c6afb572bba7756205bf3969b290e92fc509b92c9bf33741e2ff3c3218eb6b0f61a24578adbf7c 49]; decide

#print axioms tFrameBytes_26
end V2Model.B3Replay
