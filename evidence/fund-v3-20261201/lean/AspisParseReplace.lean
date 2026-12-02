import AspisVaultPrimitive3
import AspisPoolNonTokenWrites

namespace AspisRefine.Pool.VaultConfig.Primitive3
open Aeneas Aeneas.Std AspisX2

theorem getElem?_replace (l amt : List U8) (j : Nat) (hl : amt.length = 8) (h72 : 72 ≤ l.length)
    (hj : j < 64 ∨ 72 ≤ j) : (replaceAmount l amt)[j]? = l[j]? := by
  unfold replaceAmount
  rw [List.append_assoc]
  have h64 : (List.take 64 l).length = 64 := by simp; omega
  rcases hj with hj | hj
  · rw [List.getElem?_append_left (by omega)]
    simp [List.getElem?_take, hj]
  · rw [List.getElem?_append_right (by omega), h64, List.getElem?_append_right (by omega), hl]
    simp only [List.getElem?_drop]
    congr 1
    omega

theorem slice_replace (l amt : List U8) (a b : Nat) (hl : amt.length = 8) (h72 : 72 ≤ l.length)
    (hb : b ≤ 64 ∨ 72 ≤ a) :
    List.slice a b (replaceAmount l amt) = List.slice a b l := by
  unfold List.slice
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · rw [getElem?_replace l amt (a+i) hl h72 (by omega)]
  · rfl

theorem replace_length (l amt : List U8) (hl : amt.length = 8) (h72 : 72 ≤ l.length) :
    (replaceAmount l amt).length = l.length := by
  unfold replaceAmount
  simp [hl]; omega

theorem replace_replace (e a0 a : List U8) (h0 : a0.length = 8) (size : 72 ≤ e.length) :
    replaceAmount (replaceAmount e a0) a = replaceAmount e a := by
  have prefixBound : 64 ≤ e.length := by omega
  have head : (replaceAmount e a0).take 64 = e.take 64 := by
    simp [replaceAmount, Nat.min_eq_left prefixBound]
  have tail : (replaceAmount e a0).drop 72 = e.drop 72 := by
    simp [replaceAmount, List.drop_append, h0, Nat.min_eq_left prefixBound]
  unfold replaceAmount
  unfold replaceAmount at head tail
  rw [head, tail]

theorem slice_amount (l amt : List U8) (hl : amt.length = 8) (h72 : 72 ≤ l.length) :
    List.slice 64 72 (replaceAmount l amt) = amt := by
  unfold List.slice replaceAmount
  have h64 : (List.take 64 l).length = 64 := by simp; omega
  rw [List.append_assoc, List.drop_left' h64, show 72 - 64 = amt.length by omega]
  exact List.take_left' rfl

theorem index_range_replace (data data' : Slice U8) (amt : List U8)
    (hv : data'.val = replaceAmount data.val amt) (hl : amt.length = 8)
    (h72 : 72 ≤ data.val.length) (a b : Usize) (hb : b.val ≤ 64 ∨ 72 ≤ a.val) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data'
      {start := a, «end» := b} =
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
      {start := a, «end» := b} := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  have hlen : data'.val.length = data.val.length := by rw [hv]; exact replace_length _ _ hl h72
  have hl' : data'.length = data.length := hlen
  simp only [hl']
  by_cases c : a ≤ b ∧ ↑b ≤ data.length
  · simp only [c, and_self, if_true]
    have key : List.slice a.val b.val data'.val = List.slice a.val b.val data.val := by
      rw [hv]; exact slice_replace _ _ _ _ hl h72 hb
    congr 1
    apply Slice.ext
    rw [Slice.from_val, Slice.from_val]
    exact key
  · simp only [c, if_false]

theorem parse_replace_amount (data data' : Slice U8) (amt : List U8)
    (hv : data'.val = replaceAmount data.val amt) (hl : amt.length = 8)
    (t : vault.LegacyTokenAccountV1)
    (hp : vault.parse_legacy_token_account_v1 data = .ok (.Ok t)) :
    ∃ t', vault.parse_legacy_token_account_v1 data' = .ok (.Ok t') ∧
      t'.mint = t.mint ∧ t'.authority = t.authority ∧ t'.has_delegate = t.has_delegate ∧
      t'.is_native = t.is_native ∧ t'.delegated_amount = t.delegated_amount ∧
      t'.has_close_authority = t.has_close_authority := by
  have h165 := token_parse_length data t hp
  have h72 : 72 ≤ data.val.length := by omega
  have hlen' : data'.val.length = data.val.length := by rw [hv]; exact replace_length _ _ hl h72
  have r72 : ∀ a b : Usize, (b.val ≤ 64 ∨ 72 ≤ a.val) →
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data'
        {start := a, «end» := b} =
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
        {start := a, «end» := b} := fun a b hb => index_range_replace data data' amt hv hl h72 a b hb
  have rfrom : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data'
        {start := vault.TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET} =
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data
        {start := vault.TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET} := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    have c129 : vault.TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET.val = 129 := by
      unfold vault.TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET; rfl
    have hl' : data'.length = data.length := hlen'
    simp only [hl']
    by_cases c : ↑vault.TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET ≤ data.length
    · simp only [c, ite_true]
      congr 1
      apply Slice.ext
      simp only [Slice.drop, Slice.from_val]
      rw [hv]
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_drop]
      exact getElem?_replace _ _ _ hl h72 (by omega)
    · simp only [c, ite_false]
  have ridx : data'.index_usize vault.TOKEN_ACCOUNT_STATE_OFFSET =
      data.index_usize vault.TOKEN_ACCOUNT_STATE_OFFSET := by
    unfold Slice.index_usize
    have c108 : vault.TOKEN_ACCOUNT_STATE_OFFSET.val = 108 := by
      unfold vault.TOKEN_ACCOUNT_STATE_OFFSET; rfl
    have hg : data'.val[vault.TOKEN_ACCOUNT_STATE_OFFSET.val]? = data.val[vault.TOKEN_ACCOUNT_STATE_OFFSET.val]? := by
      rw [hv, getElem?_replace _ _ _ hl h72 (by omega)]
    rw [show data'[vault.TOKEN_ACCOUNT_STATE_OFFSET]? = data[vault.TOKEN_ACCOUNT_STATE_OFFSET]? from hg]
  have ramt : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data'
        {start := vault.TOKEN_ACCOUNT_AMOUNT_OFFSET, «end» := vault.TOKEN_ACCOUNT_DELEGATE_OFFSET} =
      .ok (Slice.from amt (by rw [hl]; scalar_tac)) := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
    have c64 : vault.TOKEN_ACCOUNT_AMOUNT_OFFSET.val = 64 := by
      unfold vault.TOKEN_ACCOUNT_AMOUNT_OFFSET; rfl
    have c72 : vault.TOKEN_ACCOUNT_DELEGATE_OFFSET.val = 72 := by
      unfold vault.TOKEN_ACCOUNT_DELEGATE_OFFSET; rfl
    have hl' : data'.length = data.length := hlen'
    have hcond : vault.TOKEN_ACCOUNT_AMOUNT_OFFSET ≤ vault.TOKEN_ACCOUNT_DELEGATE_OFFSET ∧
        ↑vault.TOKEN_ACCOUNT_DELEGATE_OFFSET ≤ data'.length := by
      refine ⟨by rw [UScalar.le_equiv]; omega, ?_⟩
      show _ ≤ data'.val.length
      omega
    simp only [hcond, and_self, ite_true]
    congr 1
    apply Slice.ext
    rw [Slice.from_val, Slice.from_val, hv, c64, c72]
    exact slice_amount _ _ hl h72
  unfold vault.parse_legacy_token_account_v1 at hp
  simp only [Slice.len] at hp
  split at hp
  · obtain ⟨e,he,hp⟩ := bind_ok_inv _ _ _ hp
    simp at hp
  rename_i hne
  obtain ⟨s1,hs1,hp⟩ := bind_ok_inv _ _ _ hp
  obtain ⟨r1,hr1,hp⟩ := bind_ok_inv _ _ _ hp
  cases r1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hp
  | Ok v1 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hp
  obtain ⟨i1,hi1,hp⟩ := bind_ok_inv _ _ _ hp
  split at hp
  · obtain ⟨e,he,hp⟩ := bind_ok_inv _ _ _ hp
    simp at hp
  rename_i hst
  obtain ⟨s2,hs2,hp⟩ := bind_ok_inv _ _ _ hp
  obtain ⟨r2,hr2,hp⟩ := bind_ok_inv _ _ _ hp
  cases r2 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hp
  | Ok v2 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hp
  obtain ⟨s3,hs3,hp⟩ := bind_ok_inv _ _ _ hp
  obtain ⟨r3,hr3,hp⟩ := bind_ok_inv _ _ _ hp
  cases r3 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hp
  | Ok v3 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hp
  obtain ⟨s4,hs4,hp⟩ := bind_ok_inv _ _ _ hp
  obtain ⟨r4,hr4,hp⟩ := bind_ok_inv _ _ _ hp
  cases r4 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hp
  | Ok v4 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hp
  obtain ⟨pk,hpk,hp⟩ := bind_ok_inv _ _ _ hp
  obtain ⟨s5,hs5,hp⟩ := bind_ok_inv _ _ _ hp
  obtain ⟨r5,hr5,hp⟩ := bind_ok_inv _ _ _ hp
  cases r5 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hp
  | Ok v5 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hp
  obtain ⟨pk1,hpk1,hp⟩ := bind_ok_inv _ _ _ hp
  obtain ⟨s6,hs6,hp⟩ := bind_ok_inv _ _ _ hp
  obtain ⟨r6,hr6,hp⟩ := bind_ok_inv _ _ _ hp
  cases r6 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hp
  | Ok v6 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hp
  simp only [Aeneas.Std.lift, bind_ok] at hp
  obtain ⟨s7,hs7,hp⟩ := bind_ok_inv _ _ _ hp
  obtain ⟨r7,hr7,hp⟩ := bind_ok_inv _ _ _ hp
  cases r7 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hp
  | Ok v7 =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Aeneas.Std.lift] at hp
  have ht := core.result.Result.Ok.inj (Result.ok_injective hp)
  subst ht
  have cO : ∀ (x : Usize) (n : Nat), x.val = n → x.val = n := fun _ _ h => h
  have c72 : vault.TOKEN_ACCOUNT_DELEGATE_OFFSET.val = 72 := by unfold vault.TOKEN_ACCOUNT_DELEGATE_OFFSET; rfl
  have c109 : vault.TOKEN_ACCOUNT_IS_NATIVE_OFFSET.val = 109 := by unfold vault.TOKEN_ACCOUNT_IS_NATIVE_OFFSET; rfl
  have c121 : vault.TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET.val = 121 := by unfold vault.TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET; rfl
  have c108 : vault.TOKEN_ACCOUNT_STATE_OFFSET.val = 108 := by unfold vault.TOKEN_ACCOUNT_STATE_OFFSET; rfl
  have c0 : vault.TOKEN_ACCOUNT_MINT_OFFSET.val = 0 := by unfold vault.TOKEN_ACCOUNT_MINT_OFFSET; rfl
  have c32 : vault.TOKEN_ACCOUNT_AUTHORITY_OFFSET.val = 32 := by unfold vault.TOKEN_ACCOUNT_AUTHORITY_OFFSET; rfl
  have c64 : vault.TOKEN_ACCOUNT_AMOUNT_OFFSET.val = 64 := by unfold vault.TOKEN_ACCOUNT_AMOUNT_OFFSET; rfl
  have c129 : vault.TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET.val = 129 := by unfold vault.TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET; rfl
  have R1 := r72 vault.TOKEN_ACCOUNT_DELEGATE_OFFSET vault.TOKEN_ACCOUNT_STATE_OFFSET (Or.inr (by omega))
  have R2 := r72 vault.TOKEN_ACCOUNT_IS_NATIVE_OFFSET vault.TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET (Or.inr (by omega))
  have R4 := r72 vault.TOKEN_ACCOUNT_MINT_OFFSET vault.TOKEN_ACCOUNT_AUTHORITY_OFFSET (Or.inl (by omega))
  have R5 := r72 vault.TOKEN_ACCOUNT_AUTHORITY_OFFSET vault.TOKEN_ACCOUNT_AMOUNT_OFFSET (Or.inl (by omega))
  have R7 := r72 vault.TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET vault.TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET (Or.inr (by omega))
  obtain ⟨arr,harr⟩ : ∃ arr, vault.token_array 8#usize (Slice.from amt (by rw [hl]; scalar_tac)) = .ok (.Ok arr) := by
    unfold vault.token_array
    simp [core.array.TryFromArrayCopySlice.try_from, core.result.Result.map_err, hl]
  refine ⟨(vault.LegacyTokenAccountV1.mk pk pk1 (core.num.U64.from_le_bytes arr)
      (core.option.Option.is_some v1) (core.option.Option.is_some v2)
      (core.num.U64.from_le_bytes v7) (core.option.Option.is_some v3)), ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold vault.parse_legacy_token_account_v1
  simp only [Slice.len]
  have hne' : ¬ (Usize.ofNatCore data'.val.length (by have h := data'.bound; scalar_tac) !=
      vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES) = true := by
    have e : data'.val.length = data.val.length := hlen'
    simp only [e]
    exact hne
  simp only [hne', ite_false, R1, R2, R4, R5, R7, rfrom, ridx, ramt, hs1, hr1, hi1, hst, hs2, hr2, hs3, hr3,
    hs4, hr4, hpk, hs5, hr5, hpk1, harr, hs7, hr7, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    Aeneas.Std.lift, Bool.false_eq_true]

#print axioms parse_replace_amount
end AspisRefine.Pool.VaultConfig.Primitive3

