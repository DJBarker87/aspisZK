import E2EPortHL5Sem

/-! Extension of the nine-index distinctness proof from E2ELeafTreeCore to include
the native and token-mode payers at indices 10 and 12. The loop lemma there is private. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Payment.Codecs
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.InvocationEnv7
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert AspisRefine.PoolHash4
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32 AspisE2E.CheckpointRoots

attribute [local instance] Classical.propDecidable

private theorem usize_add1_val (k : Usize) (hk : k.val < 384) :
    (Std.Usize.wrapping_add k 1#usize).val = k.val + 1 := by
  have hSz : 384 < UScalar.size UScalarTy.Usize := by simpa [Usize.size] using (384#usize).hSize
  have h1 : (1#usize).val = 1 := rfl
  rw [Usize.wrapping_add_val_eq, h1, Nat.mod_eq_of_lt (by omega)]

private theorem keys_repeat_loop_false_ne
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keys : Array solana_pubkey.Pubkey 20#usize) (count left right : Usize)
    (hCnt : count.val ≤ 20) (hLBound : left.val ≤ count.val)
    (hRBound : right.val ≤ count.val + 1) (hLR : left.val < right.val)
    (hLoop : processor.keys_repeat_loop keys count false left right = .ok false)
    (l r : Nat) (hLeftLe : left.val ≤ l) (hLt : l < r) (hRCnt : r < count.val)
    (hRightLe : l = left.val → right.val ≤ r) :
    keys.val[l]'(by simp; omega) ≠ keys.val[r]'(by simp; omega) := by
  unfold processor.keys_repeat_loop at hLoop
  rw [loop.eq_1] at hLoop
  obtain ⟨cfStep, hBody, hCont⟩ := bind_ok_inv _ _ _ hLoop
  unfold processor.keys_repeat_loop.body at hBody
  simp only [Bool.false_eq_true, ↓reduceIte] at hBody
  have hLeftLtCnt : left < count := by scalar_tac
  rw [ite_eq_left hLeftLtCnt] at hBody
  have hSz20 : 20 < Usize.size := by simpa using (20#usize).hSize
  by_cases hRC : right.val < count.val
  · have hRightLtCnt : right < count := by scalar_tac
    rw [ite_eq_left hRightLtCnt] at hBody
    have hReadL : Array.index_usize keys left = .ok (keys.val[left.val]'(by simp; omega)) := by
      simp [Array.index_usize, show left.val < 20 by omega]
    have hReadR : Array.index_usize keys right = .ok (keys.val[right.val]'(by simp; omega)) := by
      simp [Array.index_usize, show right.val < 20 by omega]
    rw [hReadL, bind_ok, hReadR, bind_ok, eqRow, bind_ok] at hBody
    simp only [lift, bind_ok] at hBody
    have hStepEq := Result.ok_injective hBody
    subst hStepEq
    cases hDec : decide (keys.val[left.val]'(by simp; omega) = keys.val[right.val]'(by simp; omega)) with
    | true =>
      rw [hDec] at hCont
      dsimp only at hCont
      -- `keys_repeat_loop ... true ...` immediately returns `done true`, contradicting `.ok false`!
      rw [loop.eq_1] at hCont
      obtain ⟨cf2, hb2, hc2⟩ := bind_ok_inv _ _ _ hCont
      unfold processor.keys_repeat_loop.body at hb2
      simp only [↓reduceIte] at hb2
      have := Result.ok_injective hb2; subst this; simp at hc2
    | false =>
      rw [hDec] at hCont
      by_cases hMatch : l = left.val ∧ r = right.val
      · rcases hMatch with ⟨rfl, rfl⟩
        exact of_decide_eq_false hDec
      · have hR1 : (Std.Usize.wrapping_add right 1#usize).val = right.val + 1 :=
          usize_add1_val right (by omega)
        exact keys_repeat_loop_false_ne eqRow keys count left (Std.Usize.wrapping_add right 1#usize)
          hCnt hLBound (by omega) (by omega) hCont l r hLeftLe hLt hRCnt (fun hEqL => by
            have hGe := hRightLe hEqL
            have hNeR : r ≠ right.val := fun hEqR => hMatch ⟨hEqL, hEqR⟩
            omega)
  · have hNotRLt : ¬ right < count := by scalar_tac
    rw [ite_eq_right hNotRLt] at hBody
    simp only [lift, bind_ok] at hBody
    have hStepEq := Result.ok_injective hBody
    subst hStepEq
    have hL1 : (Std.Usize.wrapping_add left 1#usize).val = left.val + 1 :=
      usize_add1_val left (by omega)
    have hR1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_add left 1#usize) 1#usize).val = left.val + 2 := by
      rw [usize_add1_val _ (by omega), hL1]
    have hNeL : l ≠ left.val := fun hEq => by have := hRightLe hEq; omega
    exact keys_repeat_loop_false_ne eqRow keys count (Std.Usize.wrapping_add left 1#usize)
      (Std.Usize.wrapping_add (Std.Usize.wrapping_add left 1#usize) 1#usize)
      hCnt (by omega) (by omega) (by omega) hCont l r (by omega) hLt hRCnt (fun hEq => by omega)
termination_by (21 - left.val) * 22 + (21 - right.val)
decreasing_by
  · have hR1 : (Std.Usize.wrapping_add right 1#usize).val = right.val + 1 :=
      usize_add1_val right (by omega)
    rw [hR1]; omega
  · have hL1 : (Std.Usize.wrapping_add left 1#usize).val = left.val + 1 :=
      usize_add1_val left (by omega)
    have hR1 : (Std.Usize.wrapping_add (Std.Usize.wrapping_add left 1#usize) 1#usize).val = left.val + 2 := by
      rw [usize_add1_val _ (by omega), hL1]
    rw [hL1, hR1]; omega

theorem unique13
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (hUniq : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (i j : Usize) (hi9 : i.val < 13) (hj9 : j.val < 13)
    (ai aj : solana_account_info.AccountInfo)
    (hi : Slice.index_usize accounts i = .ok ai)
    (hj : Slice.index_usize accounts j = .ok aj)
    (hNeIdx : i ≠ j) :
    ai.key ≠ aj.key := by
  have hLenOfIdx : ∀ (x : Usize) (ax : solana_account_info.AccountInfo),
      Slice.index_usize accounts x = .ok ax → x.val < accounts.val.length := by
    intro x ax hx
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq] at hx
    cases hq : accounts.val[x.val]? with
    | none => rw [hq] at hx; simp at hx
    | some _ => exact (List.getElem?_eq_some_iff.mp hq).1
  have hILt : i.val < accounts.val.length := hLenOfIdx i ai hi
  have hJLt : j.val < accounts.val.length := hLenOfIdx j aj hj
  have hKeyOf : ∀ (x : Usize) (ax : solana_account_info.AccountInfo) (p : solana_pubkey.Pubkey),
      Slice.index_usize accounts x = .ok ax →
      processor.account_key_or_zero accounts x = .ok p → p = ax.key := by
    intro x ax p hIdx hK
    have hXLen := hLenOfIdx x ax hIdx
    unfold processor.account_key_or_zero at hK
    have hLtLen : x < Slice.len accounts := by
      simp only [Slice.len, UScalar.lt_equiv, Usize.ofNatCore_val_eq]; exact hXLen
    rw [ite_eq_left hLtLen, hIdx, bind_ok] at hK
    exact (Result.ok_injective hK).symm
  unfold processor.require_unique_accounts processor.UNIQUE_ACCOUNTS_MAX at hUniq
  dsimp only at hUniq
  split at hUniq; · simp at hUniq
  rename_i hCntLe
  have hCnt20 : (Slice.len accounts).val ≤ 20 := by
    simp only [gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq] at hCntLe; omega
  obtain ⟨p0, hp0, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p1, hp1, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p2, hp2, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p3, hp3, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p4, hp4, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p5, hp5, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p6, hp6, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p7, hp7, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p8, hp8, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p9, hp9, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p10, hp10, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p11, hp11, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p12, hp12, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p13, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p14, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p15, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p16, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p17, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p18, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨p19, _, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  obtain ⟨bRep, hRep, hUniq⟩ := bind_ok_inv _ _ _ hUniq
  cases bRep with
  | true => simp at hUniq
  | false =>
    let arr := Array.make 20#usize [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19]
    have hArrAt : ∀ (x : Usize) (hx9 : x.val < 13) (ax : solana_account_info.AccountInfo),
        Slice.index_usize accounts x = .ok ax → arr.val[x.val]'(by simp [arr]; omega) = ax.key := by
      intro x hx9 ax hIdx
      have hxv : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨
          x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8 ∨ x.val = 9 ∨ x.val = 10 ∨ x.val = 11 ∨ x.val = 12 := by omega
      rcases hxv with h | h | h | h | h | h | h | h | h | h | h | h | h
      · have hx : x = 0#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 0#usize ax p0 hIdx hp0
      · have hx : x = 1#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 1#usize ax p1 hIdx hp1
      · have hx : x = 2#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 2#usize ax p2 hIdx hp2
      · have hx : x = 3#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 3#usize ax p3 hIdx hp3
      · have hx : x = 4#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 4#usize ax p4 hIdx hp4
      · have hx : x = 5#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 5#usize ax p5 hIdx hp5
      · have hx : x = 6#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 6#usize ax p6 hIdx hp6
      · have hx : x = 7#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 7#usize ax p7 hIdx hp7
      · have hx : x = 8#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 8#usize ax p8 hIdx hp8
      · have hx : x = 9#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 9#usize ax p9 hIdx hp9
      · have hx : x = 10#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 10#usize ax p10 hIdx hp10
      · have hx : x = 11#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 11#usize ax p11 hIdx hp11
      · have hx : x = 12#usize := UScalar.eq_of_val_eq h; subst hx; exact hKeyOf 12#usize ax p12 hIdx hp12
    have hNeVal : i.val ≠ j.val := fun h => hNeIdx (UScalar.eq_of_val_eq h)
    have hCntEq : (Slice.len accounts).val = accounts.val.length := by simp [Slice.len]
    have hAtI := hArrAt i hi9 ai hi
    have hAtJ := hArrAt j hj9 aj hj
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    rcases Nat.lt_or_gt_of_ne hNeVal with hlt | hgt
    · have hNe := keys_repeat_loop_false_ne eqRow arr (Slice.len accounts) 0#usize 1#usize
        hCnt20 (by omega) (by rw [hCntEq]; omega) (by omega) hRep i.val j.val
        (by omega) hlt (by rw [hCntEq]; exact hJLt) (fun h0 => by omega)
      rw [hAtI, hAtJ] at hNe; exact hNe
    · have hNe := keys_repeat_loop_false_ne eqRow arr (Slice.len accounts) 0#usize 1#usize
        hCnt20 (by omega) (by rw [hCntEq]; omega) (by omega) hRep j.val i.val
        (by omega) hgt (by rw [hCntEq]; exact hILt) (fun h0 => by omega)
      rw [hAtI, hAtJ] at hNe; exact Ne.symm hNe

theorem separated9 (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    {ac : Slice solana_account_info.AccountInfo}
    (hUniq : processor.require_unique_accounts ac = .ok (.Ok ()))
    {pay : Usize} (hp : 9 ≤ pay.val ∧ pay.val < 13) : Separated ac pay 9 := by
  intro i j a b hi hj ha hb
  have h : j.val < i.val ∨ j.val = pay.val := hj.imp_right (congrArg UScalar.val)
  exact unique13 eqRow ac hUniq i j (by omega) (by omega) a b ha hb (by intro e; subst j; omega)

#print axioms separated9
end AspisE2E.PortH.L5
