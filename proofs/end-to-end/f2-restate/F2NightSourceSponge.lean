import E2EPoolPoseidonBridge

/-! Ordered width-16 inputs of the extracted field sponge, on successful calls. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.F2Night

open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisE2E.PoolPoseidonBridge AspisE2E.UtxoConservation
open AspisContracts.CoreSliceIteratorModel
open R0P (poseidonPermutation)

attribute [local instance] Classical.propDecidable

private theorem bind_ok_inv {α β : Type} (m : Result α) (f : α → Result β) (y : β)
    (h : Aeneas.Std.bind m f = .ok y) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa only [bind_ok] using h⟩
  | div => simp at h
  | vis e k => have he := congrArg Result.match h; simp [bind_vis] at he

private theorem absorb_loop_toM31 (chunk : Slice aspis_core.field.M31)
    (hl : chunk.val.length ≤ 8) (hc : ∀ x ∈ chunk.val, Canon x)
    (idx : Nat) (hidx : idx ≤ chunk.val.length) (st out : State)
    (hst : CanonicalWords11 st)
    (h : aspis_statement.poseidon2.hash_fields_loop0_loop0
      { iter := { slice := chunk, i := idx }, count := index3 idx (by omega) } st = .ok out) :
    CanonicalWords11 out ∧
    (∀ l : Fin 16, stateToM31 out l =
      if hlt : idx ≤ l.val ∧ l.val < chunk.val.length then
        stateToM31 st l + m31ToExact (chunk.val[l.val]'hlt.2)
      else stateToM31 st l) := by
  induction hn : (chunk.val.length - idx) generalizing idx st with
  | zero =>
    have hEq : idx = chunk.val.length := by omega
    subst hEq
    have hBody : aspis_statement.poseidon2.hash_fields_loop0_loop0.body
        { iter := { slice := chunk, i := chunk.val.length }, count := index3 chunk.val.length (by omega) } st =
        .ok (.done st) := by
      unfold aspis_statement.poseidon2.hash_fields_loop0_loop0.body
      have hLenEq : (Slice.len chunk).val = chunk.val.length := rfl
      have hEnum : core.iter.adapters.enumerate.IteratorEnumerate.next
          (core.iter.traits.iterator.IteratorSliceIter aspis_core.field.M31)
          { iter := { slice := chunk, i := chunk.val.length }, count := index3 chunk.val.length (by omega) } =
          .ok (none, { iter := { slice := chunk, i := chunk.val.length }, count := index3 chunk.val.length (by omega) }) := by
        simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next,
          hLenEq, lt_irrefl, ↓reduceDIte, bind_ok]
        rfl
      rw [hEnum, bind_ok]
      rfl
    unfold aspis_statement.poseidon2.hash_fields_loop0_loop0 at h
    rw [loop_done3 _ _ _ (by simpa only [uncurry_apply_pair] using hBody)] at h
    have hOutEq := Result.ok_injective h
    subst hOutEq
    refine ⟨hst, fun l => ?_⟩
    have hNo : ¬ (chunk.val.length ≤ l.val ∧ l.val < chunk.val.length) := by omega
    simp [hNo]
  | succ m ih =>
    have hlt : idx < chunk.val.length := by omega
    have hlt16 : idx < 16 := by omega
    have hAddCount : (index3 idx (by omega) + 1#usize : Result Usize) = Result.ok (index3 (idx + 1) (by omega)) := by
      obtain ⟨r, hr, hrVal⟩ := spec_result (Usize.add_spec (x := index3 idx (by omega)) (y := 1#usize) (by
        have hs := (20#usize).hSize; simp only [index_val3, UScalar.ofNatCore_val_eq]; scalar_tac))
      have hEq : r = index3 (idx + 1) (by omega) := UScalar.eq_of_val_eq (by simpa [index3] using hrVal)
      rwa [← hEq]
    obtain ⟨cur, hCur, hCurEq⟩ := spec_result (Array.index_usize_spec st (index3 idx (by omega)) (by simp [index3]; omega))
    have hCurCan : Canon cur := by rw [hCurEq]; exact canon_of_words hst idx hlt16
    have hWordCan : Canon (chunk.val[idx]'hlt) := hc _ (List.getElem_mem hlt)
    have hAdd := add_returns3 cur (chunk.val[idx]'hlt) hCurCan hWordCan
    let v := modWord3 (cur.val + (chunk.val[idx]'hlt).val)
    obtain ⟨st1, hSt1, hSt1Eq⟩ := spec_result (Array.update_spec st (index3 idx (by omega)) v (by simp [index3]; omega))
    have hBody : aspis_statement.poseidon2.hash_fields_loop0_loop0.body
        { iter := { slice := chunk, i := idx }, count := index3 idx (by omega) } st =
        .ok (.cont ({ iter := { slice := chunk, i := idx + 1 }, count := index3 (idx + 1) (by omega) }, st1)) := by
      unfold aspis_statement.poseidon2.hash_fields_loop0_loop0.body
      have hLenEq : (Slice.len chunk).val = chunk.val.length := rfl
      have hEnum : core.iter.adapters.enumerate.IteratorEnumerate.next
          (core.iter.traits.iterator.IteratorSliceIter aspis_core.field.M31)
          { iter := { slice := chunk, i := idx }, count := index3 idx (by omega) } =
          .ok (some (index3 idx (by omega), chunk.val[idx]'hlt),
               { iter := { slice := chunk, i := idx + 1 }, count := index3 (idx + 1) (by omega) }) := by
        simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next,
          hLenEq, hlt, ↓reduceDIte, bind_ok, hAddCount]
        rfl
      rw [hEnum, bind_ok]
      change (do
        let m ← Array.index_usize st (index3 idx (by omega))
        let m1 ← aspis_core.field.M31.add m (chunk.val[idx]'hlt)
        let a ← Array.update st (index3 idx (by omega)) m1
        Result.ok (ControlFlow.cont (({ iter := { slice := chunk, i := idx + 1 }, count := index3 (idx + 1) (by omega) } : WordEnum2), a))) = _
      rw [hCur, bind_tc_ok, hAdd, bind_tc_ok, hSt1, bind_tc_ok]
    unfold aspis_statement.poseidon2.hash_fields_loop0_loop0 at h
    rw [loop_cont3 _ _ _ (by simpa only [uncurry_apply_pair] using hBody)] at h
    have hSt1Can : CanonicalWords11 st1 := by rw [hSt1Eq]; exact canon_set _ _ _ hst (mod_word_canonical3 _)
    obtain ⟨hOutCan, hOutVal⟩ := ih (idx + 1) (by omega) st1 hSt1Can h (by omega)
    refine ⟨hOutCan, fun l => ?_⟩
    rw [hOutVal l]
    by_cases hle : l.val = idx
    · have hCond1 : ¬ (idx + 1 ≤ l.val ∧ l.val < chunk.val.length) := by omega
      have hCond2 : idx ≤ l.val ∧ l.val < chunk.val.length := by omega
      simp only [hCond2]
      unfold stateToM31
      simp only [hSt1Eq, Array.set_val_eq, index_val3, hle, List.getElem_set_self, v]
      rw [modWord3_toM31, Nat.cast_add, hCurEq]
      have hCurAt : st.val[(index3 idx (by omega)).val]'(by simp [index3]; omega) =
          st.val[idx]'(by simp; omega) := by
        simp only [index_val3]
      rw [hCurAt]
      simp only [show ¬ (idx + 1 ≤ idx ∧ True) by omega, ↓reduceDIte]
      rfl
    · by_cases hlt' : idx ≤ l.val ∧ l.val < chunk.val.length
      · have hCond1 : idx + 1 ≤ l.val ∧ l.val < chunk.val.length := by omega
        simp only [hCond1, hlt', stateToM31, hSt1Eq, Array.set_val_eq, index_val3]
        rw [List.getElem_set_ne (by omega)]
      · have hCond1 : ¬ (idx + 1 ≤ l.val ∧ l.val < chunk.val.length) := by omega
        simp only [hCond1, hlt', ↓reduceDIte, stateToM31, hSt1Eq, Array.set_val_eq, index_val3]
        rw [List.getElem_set_ne (by omega)]

private theorem array_make8_of_state (s : State) (i : Fin 8) :
    (Array.make 8#usize [s.val[(0#usize).val], s.val[(1#usize).val], s.val[(2#usize).val], s.val[(3#usize).val],
        s.val[(4#usize).val], s.val[(5#usize).val], s.val[(6#usize).val], s.val[(7#usize).val]]).val[i.val]'(by simp) =
      s.val[i.val]'(by simp; omega) := by
  fin_cases i <;> rfl

def sourceChunk (rem : List aspis_core.field.M31) : DigestM31 :=
  fun i => if hi : i.val < (rem.take 8).length then m31ToExact ((rem.take 8)[i.val]'hi) else 0

theorem sourceSponge_step (view : FieldView2) (proj : FieldProjection2 view)
    (stFinal : State) (it : core.slice.iter.Chunks aspis_core.field.M31) (st : State)
    (rem : List aspis_core.field.M31) (hne : rem ≠ [])
    (hView : view it = (rem, 8)) (hRemCan : ∀ x ∈ rem, Canon x) (hStCan : CanonicalWords11 st)
    (hRun : aspis_statement.poseidon2.hash_fields_loop0 it st = .ok stFinal) :
    ∃ (it' : core.slice.iter.Chunks aspis_core.field.M31) (st' : State),
      view it' = (rem.drop 8, 8) ∧
      CanonicalWords11 st' ∧
      ∃ query : State, CanonicalWords11 query ∧
        stateToM31 query = absorb (stateToM31 st) (sourceChunk rem) ∧
        aspis_statement.poseidon2.permute_optimized_untraced query = .ok st' ∧
        stateToM31 st' = poseidonPermutation (stateToM31 query) ∧
        aspis_statement.poseidon2.hash_fields_loop0 it' st' = .ok stFinal := by
  unfold aspis_statement.poseidon2.hash_fields_loop0 at hRun
  rw [loop.eq_1] at hRun
  obtain ⟨cf, hBody, hAfter⟩ := bind_ok_inv _ _ _ hRun
  unfold aspis_statement.poseidon2.hash_fields_loop0.body at hBody
  obtain ⟨⟨ans, it'⟩, hNext, hRest⟩ := bind_ok_inv _ _ _ hBody
  obtain ⟨hDrop, hSz, hAns⟩ := proj.2 it ans it' (by rw [hView]; omega) hNext
  cases ans with
  | none => rw [hView] at hAns; exact (hne hAns).elim
  | some part =>
    obtain ⟨_, hPartVal⟩ := hAns
    rw [hView] at hPartVal hDrop hSz
    simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, bind_ok] at hRest
    obtain ⟨stAbs, hAbs, hRest2⟩ := bind_ok_inv _ _ _ hRest
    obtain ⟨stPerm, hPerm, hRest3⟩ := bind_ok_inv _ _ _ hRest2
    have hCfEq : cf = ControlFlow.cont (it', stPerm) := (Result.ok_injective hRest3).symm
    subst hCfEq
    have hPartLen : part.val.length ≤ 8 := by rw [hPartVal]; simp
    have hPartCan : ∀ x ∈ part.val, Canon x := fun x hx =>
      hRemCan x (List.mem_of_mem_take (hPartVal ▸ hx))
    have hAbsZero : ({ iter := { slice := part, i := 0 }, count := 0#usize } : WordEnum2) =
        { iter := { slice := part, i := 0 }, count := index3 0 (by omega) } := by
      congr 1
    rw [hAbsZero] at hAbs
    obtain ⟨hAbsCan, hAbsM31⟩ := absorb_loop_toM31 part hPartLen hPartCan 0 (by omega) st stAbs hStCan hAbs
    obtain ⟨hPermCan, hPermM31⟩ := permute_optimized_untraced_toM31 stAbs stPerm hAbsCan hPerm
    have hView' : view it' = (rem.drop 8, 8) := Prod.ext hDrop hSz
    refine ⟨it', stPerm, hView', hPermCan, stAbs, hAbsCan, ?_, hPerm, hPermM31, hAfter⟩
    unfold sourceChunk absorb
    funext l
    rw [hAbsM31 l]
    by_cases hl8 : l.val < 8
    · by_cases hlp : l.val < part.val.length
      · have hlt' : l.val < (rem.take 8).length := by rwa [← hPartVal]
        simp only [hl8, hlp, Nat.zero_le, true_and, ↓reduceDIte]
        congr 1
        simp only [hlt', ↓reduceDIte, hPartVal]
      · have hlt' : ¬ l.val < (rem.take 8).length := by rwa [← hPartVal]
        simp only [hl8, hlp, hlt', Nat.zero_le, true_and, ↓reduceDIte, add_zero]
    · have hlp : ¬ (0 ≤ l.val ∧ l.val < part.val.length) := by omega
      simp only [hl8, hlp, ↓reduceDIte]

/-- Recover the initial state and the extraction of the final digest from a
successful nonempty source hash. The opaque iterator is used via its projection. -/
theorem sourceSponge_start (view : FieldView2) (proj : FieldProjection2 view)
    (domain len : U32) (input : Slice U32) (out : Digest12)
    (hd : Canon domain) (hl : Canon len) (hn : input.val ≠ [])
    (hInLen : input.val.length = len.val)
    (h : aspis_statement.poseidon2.hash_fields domain input = .ok out) :
    ∃ (it : core.slice.iter.Chunks U32) (start final : State),
      view it = (input.val, 8) ∧ CanonicalWords11 start ∧
      stateToM31 start = spongeInit (m31ToExact domain) (m31ToExact len) ∧
      aspis_statement.poseidon2.hash_fields_loop0 it start = .ok final ∧
      out.val = final.val.take 8 := by
  unfold aspis_statement.poseidon2.hash_fields aspis_statement.poseidon2.RATE at h
  dsimp only at h
  obtain ⟨st1, hSt1, hSt1Eq⟩ := spec_result (Array.update_spec
    (Array.repeat 16#usize aspis_core.field.M31.ZERO) 8#usize domain (by decide))
  rw [hSt1, bind_ok] at h
  simp only [lift, bind_ok] at h
  have hNine : Usize.wrapping_add 8#usize 1#usize = 9#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt]
    · decide
    · have := (9#usize).hSize; scalar_tac
  rw [hNine] at h
  obtain ⟨⟨_, back⟩, hIdxMut, _, hBack⟩ := spec_result (Array.index_mut_usize_spec st1 9#usize (by simp))
  rw [hIdxMut, bind_ok] at h
  have hNotEmpty : core.slice.Slice.is_empty (input) = .ok false := by
    unfold core.slice.Slice.is_empty
    simp [hn]
  simp only [hNotEmpty, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨it0, hChunks, hLoop⟩ := bind_ok_inv _ _ _ h
  have hView0 : view it0 = ((input).val, 8) := proj.1 _ 8#usize it0 (by decide) hChunks
  set stInit := back (UScalar.cast .U32 (Slice.len (input)))
  have hInitEq : stInit = Aeneas.Std.Array.set (Aeneas.Std.Array.set (Array.repeat 16#usize 0#u32) 8#usize domain) 9#usize len := by
    have hCast : UScalar.cast .U32 (Slice.len (input)) = len := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]
      change input.val.length % (2 ^ 32) = len.val
      rw [hInLen]
      exact Nat.mod_eq_of_lt (show len.val < 2 ^ 32 from len.hBounds)
    dsimp [stInit]
    rw [hBack, hSt1Eq, hCast]
    unfold aspis_core.field.M31.ZERO
    rfl
  have hInitCan : CanonicalWords11 stInit := by
    rw [hInitEq]
    apply canon_set _ _ _ (canon_set _ _ _ _ hd) hl
    intro x hx; have : x = 0#u32 := by simpa [Array.repeat] using hx
    subst this; decide
  have hInitM31 : stateToM31 stInit = spongeInit (m31ToExact domain) (m31ToExact len) := by
    funext l; rw [hInitEq]; fin_cases l <;>
      simp [stateToM31, spongeInit, m31ToExact, Array.set_val_eq, Array.repeat]
  obtain ⟨stFinal, hLoopEq, hExtract⟩ := bind_ok_inv _ _ _ hLoop
  have hGet : ∀ k : Usize, (hk : k.val < 8) →
      Array.index_usize stFinal k = .ok (stFinal.val[k.val]'(by simp; omega)) := fun k hk => by
    obtain ⟨v, hv, rfl⟩ := spec_result (Array.index_usize_spec stFinal k (by simp; omega))
    exact hv
  simp only [hGet 0#usize (by decide), hGet 1#usize (by decide), hGet 2#usize (by decide),
    hGet 3#usize (by decide), hGet 4#usize (by decide), hGet 5#usize (by decide),
    hGet 6#usize (by decide), hGet 7#usize (by decide), bind_ok, Result.ok.injEq] at hExtract
  refine ⟨it0, stInit, stFinal, hView0, hInitCan, hInitM31, hLoopEq, ?_⟩
  subst out
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_take]
  have hi8 : i < 8 := by simpa using hi
  exact array_make8_of_state stFinal ⟨i, hi8⟩

theorem sourceSponge_done (view : FieldView2) (proj : FieldProjection2 view)
    (it : core.slice.iter.Chunks U32) (st final : State)
    (hView : view it = ([], 8))
    (h : aspis_statement.poseidon2.hash_fields_loop0 it st = .ok final) :
    st = final := by
  unfold aspis_statement.poseidon2.hash_fields_loop0 at h
  rw [loop.eq_1] at h
  obtain ⟨cf, hBody, hAfter⟩ := bind_ok_inv _ _ _ h
  unfold aspis_statement.poseidon2.hash_fields_loop0.body at hBody
  obtain ⟨⟨ans, next⟩, hNext, hRest⟩ := bind_ok_inv _ _ _ hBody
  obtain ⟨_, _, hAns⟩ := proj.2 it ans next (by rw [hView]; omega) hNext
  cases ans with
  | some part => rw [hView] at hAns; exact (hAns.1 rfl).elim
  | none =>
    have he : cf = ControlFlow.done st := (Result.ok_injective hRest).symm
    subst cf
    exact Result.ok_injective hAfter

#print axioms sourceSponge_step
#print axioms sourceSponge_start
#print axioms sourceSponge_done

end AspisE2E.F2Night
