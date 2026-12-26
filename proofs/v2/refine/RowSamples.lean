import AbsorbedMatch

namespace V2.Refine.OnlineProof
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false

open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound.IOP
set_option maxRecDepth 4096
local notation "m" => Record.excluded

/-! ### 1. Tracking `wide` and `alpha` array updates through `Observed.read_rows` -/

theorem array_update_eq {α : Type} {n : Usize} (arr : Array α n) (idx : Usize) (x : α)
    (hlt : idx.val < n.val) :
    Array.update arr idx x = Result.ok (Aeneas.Std.Array.set arr idx x) := by
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem (by rw [arr.property]; exact hlt)]

theorem row_body_updates {H : Bytes → Block} (h : SHA H) (b : Slice U8)
    (s : SolanaDigest) (i j : U8) (hi : i.val < 27) (state : Block) (w : Samples17) (a : Samples10)
    (v : Quintic) (cursor : Usize)
    (next : core.iter.range.IteratorRange.next core.iter.range.StepU8 (rowRange i) =
        Result.ok (some i, rowRange j))
    {step ks} (run : Returns H (Observed.read_rows_loop_body b s (rowRange i) state w a v cursor)
      step ks) :
    (∃ e, step = .done (state, w, a, v, cursor, some e)) ∨
    ∃ pos z sample sum w' a',
      Returns H (Observed.read_row i b cursor s state v) (.Ok (pos, z, sample, sum)) ks ∧
      step = .cont (rowRange j, z, w', a', sum, pos) ∧
      (i.val ≤ 3 → w'.val = w.val.set (13 + i.val) sample ∧ a' = a) ∧
      (i.val = 4 → w'.val = w.val.set 12 sample ∧ a' = a) ∧
      (5 ≤ i.val → i.val ≤ 16 → w'.val = w.val.set (i.val - 5) sample ∧ a' = a) ∧
      (17 ≤ i.val → w' = w ∧ a'.val = a.val.set (i.val - 17) sample) := by
  simp only [Observed.read_rows_loop_body, next, returns_ok] at run
  obtain ⟨r, post, er, run, eq⟩ := (returns_bind h).mp run
  rcases r with ⟨pos, z, sample, total⟩ | e
  · right
    have hlow : 0#u8 ≤ i := by scalar_tac
    simp only [hlow, ↓reduceIte, Aeneas.Std.lift] at run
    by_cases h3 : i.val ≤ 3
    · have h3u : i ≤ 3#u8 := h3
      rw [ite_eq_left h3u] at run
      have hidx : (Usize.wrapping_add 13#usize (UScalar.cast .Usize i)).val = 13 + i.val := by
        have hS : 17 < UScalar.size .Usize := UScalar.hSize 17#usize
        rw [Usize.wrapping_add_val_eq, UScalar.ofNatCore_val_eq, U8.cast_Usize_val_eq,
          Nat.mod_eq_of_lt (by omega)]
      have hlt : (Usize.wrapping_add 13#usize (UScalar.cast .Usize i)).val < 17 := by omega
      have hupd := array_update_eq w (Usize.wrapping_add 13#usize (UScalar.cast .Usize i)) sample hlt
      simp only [bind_lift, returns_ok, hupd] at run
      obtain ⟨rfl, rfl⟩ := returns_pure.mp run
      rw [List.append_nil] at eq
      refine ⟨pos, z, sample, total, _, a, ⟨er, eq.symm⟩, rfl, ?_, fun h => by omega,
        fun h _ => by omega, fun h => by omega⟩
      intro _; refine ⟨?_, rfl⟩; simp [Aeneas.Std.Array.set, hidx]
    · have h3u : ¬ (i ≤ 3#u8) := h3
      rw [ite_eq_right h3u] at run
      by_cases h4 : i.val = 4
      · have h4u : i = 4#u8 := UScalar.eq_of_val_eq h4
        subst h4u
        have hupd := array_update_eq w 12#usize sample (by decide)
        change Returns H (do
          let a1 ← liftM (Array.update w 12#usize sample)
          pure (ControlFlow.cont (rowRange j, z, a1, a, total, pos))) step post at run
        simp only [hupd, returns_ok] at run
        obtain ⟨rfl, rfl⟩ := returns_pure.mp run
        rw [List.append_nil] at eq
        refine ⟨pos, z, sample, total, _, a, ⟨er, eq.symm⟩, rfl, fun h => by omega, ?_,
          fun h _ => by omega, fun h => by omega⟩
        intro _; exact ⟨by simp [Aeneas.Std.Array.set], rfl⟩
      · have hrun_not4 : Returns H (if 5#u8 ≤ i then
            if i ≤ 16#u8 then do
              let i1 ← liftM (Result.ok (U8.wrapping_sub i 5#u8))
              let i2 ← liftM (Result.ok (UScalar.cast .Usize i1))
              let a1 ← liftM (Array.update w i2 sample)
              pure (ControlFlow.cont (rowRange j, z, a1, a, total, pos))
            else do
              let i1 ← liftM (Result.ok (U8.wrapping_sub i 17#u8))
              let i2 ← liftM (Result.ok (UScalar.cast .Usize i1))
              let a1 ← liftM (Array.update a i2 sample)
              pure (ControlFlow.cont (rowRange j, z, w, a1, total, pos))
          else do
            let i1 ← liftM (Result.ok (U8.wrapping_sub i 17#u8))
            let i2 ← liftM (Result.ok (UScalar.cast .Usize i1))
            let a1 ← liftM (Array.update a i2 sample)
            pure (ControlFlow.cont (rowRange j, z, w, a1, total, pos))) step post := by
          split at run
          · exact absurd rfl h4
          · exact run
        have h5 : 5#u8 ≤ i := by show 5 ≤ i.val; omega
        rw [ite_eq_left h5] at hrun_not4
        have hS8 : UScalar.size UScalarTy.U8 = 256 := by rw [UScalar.size_def]; rfl
        by_cases h16 : i.val ≤ 16
        · have h16u : i ≤ 16#u8 := h16
          have hsub : (U8.wrapping_sub i 5#u8).val = i.val - 5 := by
            rw [U8.wrapping_sub_val_eq, hS8]; simp only [UScalar.ofNatCore_val_eq]; omega
          have hidx : (UScalar.cast .Usize (U8.wrapping_sub i 5#u8)).val = i.val - 5 := by
            rw [U8.cast_Usize_val_eq, hsub]
          have hupd := array_update_eq w (UScalar.cast .Usize (U8.wrapping_sub i 5#u8)) sample
            (by rw [hidx]; simp only [UScalar.ofNatCore_val_eq]; omega)
          rw [ite_eq_left h16u] at hrun_not4
          simp only [returns_ok, hupd] at hrun_not4
          obtain ⟨rfl, rfl⟩ := returns_pure.mp hrun_not4
          rw [List.append_nil] at eq
          refine ⟨pos, z, sample, total, _, a, ⟨er, eq.symm⟩, rfl, fun h => by omega,
            fun h => by omega, ?_, fun h => by omega⟩
          intro _ _; exact ⟨by simp [Aeneas.Std.Array.set, hidx], rfl⟩
        · have h16u : ¬ (i ≤ 16#u8) := h16
          have hsub : (U8.wrapping_sub i 17#u8).val = i.val - 17 := by
            rw [U8.wrapping_sub_val_eq, hS8]; simp only [UScalar.ofNatCore_val_eq]; omega
          have hidx : (UScalar.cast .Usize (U8.wrapping_sub i 17#u8)).val = i.val - 17 := by
            rw [U8.cast_Usize_val_eq, hsub]
          have hupd := array_update_eq a (UScalar.cast .Usize (U8.wrapping_sub i 17#u8)) sample
            (by rw [hidx]; simp only [UScalar.ofNatCore_val_eq]; omega)
          rw [ite_eq_right h16u] at hrun_not4
          simp only [returns_ok, hupd] at hrun_not4
          obtain ⟨rfl, rfl⟩ := returns_pure.mp hrun_not4
          rw [List.append_nil] at eq
          refine ⟨pos, z, sample, total, w, _, ⟨er, eq.symm⟩, rfl, fun h => by omega,
            fun h => by omega, fun _ h => by omega, ?_⟩
          intro _; exact ⟨rfl, by simp [Aeneas.Std.Array.set, hidx]⟩
  · exact .inl ⟨e, (returns_pure.mp run).1.symm⟩

/-- Slot index inside `wide : Samples17` for rows `0..16`. -/
def wideSlot (r : ℕ) : ℕ :=
  if r ≤ 3 then 13 + r else if r = 4 then 12 else r - 5

theorem rows_loop_samples {H : Bytes → Block} {x : Bytes} (h : SHA H)
    (b : Slice U8) (len : b.val.length = 8024)
    (wire : bytes b.val = slice x 16 8024) (s : SolanaDigest)
    (last : Block) (w' : Samples17) (a' : Samples10) (out : Quintic) (pos : Usize)
    (n : ℕ) (i : U8) (hi : i.val + n = 27)
    (state : Block) (w : Samples17) (a : Samples10) (v : Quintic)
    (cursor : Usize) (hc : 16 + cursor.val = recordOffset i.val) (ks : List Bytes)
    (run : Returns H (Observed.read_rows_loop (rowRange i) b s state w a v cursor)
      (last, w', a', out, pos, none) ks) :
    16 + pos.val = recordOffset 27 ∧ TaggedChain H x i.val n state last ks ∧
    (∀ r < i.val, r < 17 → w'.val[wideSlot r]? = w.val[wideSlot r]?) ∧
    (∀ r, 17 ≤ r → r < i.val → a'.val[r - 17]? = a.val[r - 17]?) ∧
    (∀ r, i.val ≤ r → r < 27 →
      ∃ kr, ks[3 * (r - i.val)]? = some kr ∧
        (r < 17 → ∃ q, w'.val[wideSlot r]? = some q ∧ CanonF q ∧ absF q = ordinaryCoin H (H kr)) ∧
        (17 ≤ r → ∃ q, a'.val[r - 17]? = some q ∧ CanonF q ∧ absF q = ordinaryCoin H (H kr))) := by
  induction n generalizing i state w a v cursor ks with
  | zero =>
    have e : i = 27#u8 := UScalar.val_eq_imp _ _ hi
    subst i
    unfold Observed.read_rows_loop at run
    obtain ⟨step, pre, body, tail⟩ := returns_unroll h _ _ _ _ run
    simp only [Observed.read_rows_loop_body, row_done, returns_ok, returns_pure] at body
    obtain ⟨rfl, rfl⟩ := body
    obtain ⟨eq, rfl⟩ := tail
    cases eq
    exact ⟨hc, .empty _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun r h1 h2 => by omega⟩
  | succ n ih =>
    have hilt : i.val < 27 := by omega
    obtain ⟨j, ej, next⟩ := row_next i hilt
    unfold Observed.read_rows_loop at run
    obtain ⟨step, pre, body, tail⟩ := returns_unroll h _ _ _ _ run
    rcases row_body_updates h b s i j hilt state w a v cursor next body with
      ⟨e, rfl⟩ | ⟨p, z, y, sum, w₁, a₁, row, rfl, hu3, hu4, hu16, hu26⟩
    · simp at tail
    obtain ⟨post, rest, rfl⟩ := tail
    have call := row.1
    rw [Observed.back_read_row] at call
    obtain ⟨valid, can, hp, hz, cy, vy, keys⟩ := read_row_success H h x i hilt
      b cursor s state v p z y sum len wire hc call
    obtain ⟨endpos, chain, hw_pres, ha_pres, hvals⟩ :=
      ih j (by omega) z w₁ a₁ sum p (by rw [ej, hp]) post rest
    rw [ej, hz] at chain
    have hpre_eq : pre = rowLog H state x i := row.2.symm.trans keys
    have hw_step : ∀ r, r < 17 → r ≠ i.val → w₁.val[wideSlot r]? = w.val[wideSlot r]? := by
      intro r hr hne
      by_cases h1 : i.val ≤ 3
      · rw [(hu3 h1).1]; apply List.getElem?_set_ne; unfold wideSlot; split_ifs <;> omega
      · by_cases h2 : i.val = 4
        · rw [(hu4 h2).1]; apply List.getElem?_set_ne; unfold wideSlot; split_ifs <;> omega
        · by_cases h3 : i.val ≤ 16
          · rw [(hu16 (by omega) h3).1]; apply List.getElem?_set_ne; unfold wideSlot; split_ifs <;> omega
          · rw [(hu26 (by omega)).1]
    have ha_step : ∀ r, 17 ≤ r → r < 27 → r ≠ i.val → a₁.val[r - 17]? = a.val[r - 17]? := by
      intro r hr1 hr2 hne
      by_cases h1 : i.val ≤ 3
      · rw [(hu3 h1).2]
      · by_cases h2 : i.val = 4
        · rw [(hu4 h2).2]
        · by_cases h3 : i.val ≤ 16
          · rw [(hu16 (by omega) h3).2]
          · rw [(hu26 (by omega)).2]; apply List.getElem?_set_ne; omega
    refine ⟨endpos, hpre_eq ▸ .more i hilt valid can chain, ?_, ?_, ?_⟩
    · intro r hr hr17
      rw [hw_pres r (by omega) hr17, hw_step r hr17 (by omega)]
    · intro r hr17 hr
      rw [ha_pres r hr17 (by omega), ha_step r hr17 (by omega) (by omega)]
    · intro r hge hrlt
      by_cases hre : r = i.val
      · subst hre
        refine ⟨rowKey state x i, by rw [hpre_eq, Nat.sub_self]; simp [rowLog], ?_, ?_⟩
        · intro hi17
          rw [hw_pres i.val (by omega) hi17]
          refine ⟨y, ?_, cy, vy⟩
          by_cases h1 : i.val ≤ 3
          · rw [(hu3 h1).1]; simp only [wideSlot, ite_eq_left h1]
            rw [List.getElem?_set_self (by rw [w.property]; simp; omega)]
          · by_cases h2 : i.val = 4
            · rw [(hu4 h2).1]; simp only [wideSlot, ite_eq_right h1, ite_eq_left h2]
              rw [List.getElem?_set_self (by rw [w.property]; simp)]
            · rw [(hu16 (by omega) (by omega)).1]
              simp only [wideSlot, ite_eq_right h1, ite_eq_right h2]
              rw [List.getElem?_set_self (by rw [w.property]; simp; omega)]
        · intro hi17
          rw [ha_pres i.val hi17 (by omega), (hu26 hi17).2]
          refine ⟨y, List.getElem?_set_self (by rw [a.property]; simp; omega), cy, vy⟩
      · obtain ⟨kr, hkr, hw_r, ha_r⟩ := hvals r (by omega) hrlt
        refine ⟨kr, ?_, hw_r, ha_r⟩
        have hlen_pre : pre.length = 3 := by rw [hpre_eq]; rfl
        have hidx_eq : 3 * (r - i.val) = pre.length + 3 * (r - j.val) := by rw [hlen_pre, ej]; omega
        rw [hidx_eq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact hkr

theorem read_rows_samples {H : Bytes → Block} {x : Bytes} (h : SHA H)
    (b : Slice U8) (len : b.val.length = 8024)
    (wire : bytes b.val = slice x 16 8024) (s : SolanaDigest)
    (state : Block) (w : Samples17) (a : Samples10) (last : Block)
    (w' : Samples17) (a' : Samples10) (out : Quintic) (pos : Usize) (ks : List Bytes)
    (run : Returns H (Observed.read_rows b s state w a) (.Ok (pos, last, out), w', a') ks) :
    pos.val = 5619 ∧ TaggedChain H x 0 27 state last ks ∧
    ∀ r < 27, ∃ kr, ks[3 * r]? = some kr ∧
      (r < 17 → ∃ q, w'.val[wideSlot r]? = some q ∧ CanonF q ∧ absF q = ordinaryCoin H (H kr)) ∧
      (17 ≤ r → ∃ q, a'.val[r - 17]? = some q ∧ CanonF q ∧ absF q = ordinaryCoin H (H kr)) := by
  unfold Observed.read_rows at run
  obtain ⟨⟨z, u, v, sum, j, failure⟩, post, ev, rest, eq⟩ := (returns_bind h).mp run
  cases failure with
  | some e => simp [returns_pure] at rest
  | none =>
    obtain ⟨same, rfl⟩ := returns_pure.mp rest
    cases same
    rw [List.append_nil] at eq
    obtain ⟨hp, chain, _, _, hvals⟩ :=
      rows_loop_samples h b len wire s _ _ _ _ _ 27 0#u8 rfl state w a Quintic.ZERO 32#usize rfl ks
        ⟨ev, eq.symm⟩
    change 16 + _ = 5635 at hp
    exact ⟨by omega, chain, fun r hr => by simpa using hvals r (Nat.zero_le _) hr⟩

/-! ### 2. Extracting `StateRows` from `PreparedF5W24_from_proof_with_slices` -/

theorem prep_has_state_rows {H : Bytes → Block} (h : SHA H)
    (pub : PairForestTerminalStatement24) (slices : Option CanonicalPublicSlices)
    (b : Slice U8) (s : SolanaDigest) (g g' : BatchValues) (p : PreparedF5W24) (pre : List Bytes)
    (len : b.val.length = 65372)
    (run : Returns H (Observed.PreparedF5W24_from_proof_with_slices pub slices b s g) (.Ok p, g') pre) :
    ∃ sem initial vals last tail,
      sectionAt b 16#usize 8040#usize = Result.ok sem ∧
      pre = initial ++ tail ∧
      StateRows H sem s p.point_alpha vals last initial := by
  have size : SEMANTIC_PREFIX_BYTES = Result.ok 8024#usize := by
    simpa only [SEMANTIC_BYTES] using semantic_size
  simp only [Observed.PreparedF5W24_from_proof_with_slices, semantic_start, size,
    ood_start, inactive_start, round0_start, folded_start, final_start, openings_start,
    Aeneas.Std.lift, returns_ok, semantic_end] at run
  obtain ⟨sem, es, run⟩ := (returns_local h).mp run
  obtain ⟨state, rest, er, run, e0⟩ := (returns_bind h).mp run
  rcases state with ⟨alpha, vals, last⟩ | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok, row27_start] at run
    have hsr : StateRows H sem s alpha vals last (callsOf (Observed.read_state_f5_with_slices pub slices sem s) H) :=
      state_rows H h pub slices sem s alpha vals last _ ⟨er, rfl⟩
    -- Step through the rest of `PreparedF5W24_from_proof_with_slices` to equate `p.point_alpha = alpha`.
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨o, _, _, run, _⟩ := (returns_bind h).mp run
    rcases o with _ | ⟨z, seed⟩
    · simp [returns_pure] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨inactive, _, run⟩ := (returns_local h).mp run
    rcases inactive with _ | d
    · simp [returns_pure] at run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    simp only [returns_ok] at run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨_, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨_, _, run⟩ := (returns_local h).mp run
    obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
    obtain ⟨⟨qr, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
    rcases qr with qok | qerr
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok] at run
      obtain ⟨⟨_, _⟩, _, _, run, _⟩ := (returns_bind h).mp run
      obtain ⟨_, _, run⟩ := (returns_local h).mp run
      have hp_eq := (returns_pure.mp run).1
      cases hp_eq
      exact ⟨sem, _, vals, last, rest, es, e0, hsr⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok] at run
      obtain ⟨_, hv, run⟩ := (returns_local h).mp run
      have eq := (returns_pure.mp run).1
      simp at eq
      simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at hv
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, returns_ok] at run
    obtain ⟨_, hv, run⟩ := (returns_local h).mp run
    have eq := (returns_pure.mp run).1
    simp at eq
    simp [eq, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at hv

/-! ### 3. Connecting early rows `0..26` and OOD points to `Online.attempt` -/

private theorem castScript_foldlM {m₀ n₀ : ℕ} (h : m₀ = n₀) (H : Bytes → Block) (ks : List Bytes)
    (j : Script m₀) (x claims : Bytes) (stops : Stops) (rs : List ℕ) (st : Digest) :
    rs.foldlM (Sequential.step (Refine.history (pin3H H) (pin3Ks ks)) (castScript h j)
      (Pin3Wire.swapMagic x) claims stops) st =
    rs.foldlM (Sequential.step (Refine.history H ks) j x claims stops) st := by
  induction rs generalizing st with
  | nil => rw [List.foldlM_nil, List.foldlM_nil]
  | cons r' tl ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    have hstep : Sequential.step (Refine.history (pin3H H) (pin3Ks ks)) (castScript h j)
        (Pin3Wire.swapMagic x) claims stops st r' =
      Sequential.step (Refine.history H ks) j x claims stops st r' := by
      rw [castScript_step, ← mapTrace_history, Pin3Wire.step_mapTrace]
    rw [hstep]
    cases Sequential.step (Refine.history H ks) j x claims stops st r' with
    | none => simp only [Option.bind_eq_bind, Option.bind_none]
    | some nxt => simp only [Option.bind_eq_bind, Option.bind_some]; exact ih nxt

theorem early_absorbed_match {H : Bytes → Block} {ks : List Bytes} {x claims data : Bytes}
    {stops : Stops} {z : Digest} {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l}
    {init : Bytes} {tagged rest : List Bytes} {last : Block}
    (hks : ks = (init :: tagged) ++ rest) (hnt : tagged.length = 81)
    (chain : TaggedChain H x 0 27 (H init) last tagged)
    (hinit : init = Pin3Wire.pin3Header ++ data ++ slice x 16 32)
    (ok : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log)
      (Pin3Wire.swapMagic x) claims stops data = some z) :
    ∀ r < 27, ∃ kr, tagged[3 * r]? = some kr ∧
      absorbed (Refine.history (pin3H H) (pin3Ks ks)) (script log) r = value (H kr) := by
  have hlen_ks : 82 ≤ ks.length := by rw [hks]; simp [hnt]
  have hlenEq : ks.reverse.length = (pin3Ks ks).reverse.length := by simp [pin3Ks]
  let mkScript : Script ks.reverse.length := fun st idx =>
    let p : ℕ :=
      match st with
      | .copy => if idx = 0 then 0 else 1 + 3 * (idx - 1)
      | .theta => 13
      | .equality => 16 + 3 * idx
      | .mu => 46
      | .eta => 49
      | .masked => 52 + 3 * idx
      | _ => 0
    ⟨⟨if h : p < ks.reverse.length then p else 0, by
        split_ifs with h
        · exact h
        · rw [List.length_reverse]; omega⟩,
      value (H init), value (H init), []⟩
  have hmk_early : ∀ r < 27, (mkScript (stageOf r).1 (stageOf r).2).pos.val = 1 + 3 * r := by
    intro r hr
    have hlt : 1 + 3 * r < ks.reverse.length := by rw [List.length_reverse]; omega
    have hpos : (match (stageOf r).1 with
      | .copy => if (stageOf r).2 = 0 then 0 else 1 + 3 * ((stageOf r).2 - 1)
      | .theta => 13
      | .equality => 16 + 3 * (stageOf r).2
      | .mu => 46
      | .eta => 49
      | .masked => 52 + 3 * (stageOf r).2
      | _ => 0) = 1 + 3 * r := by
      interval_cases r <;> decide
    dsimp only [mkScript]
    rw [hpos, dite_eq_left hlt]
  have hsteps0 := chain.steps claims stops ks [init] rest (by simpa using hks) mkScript
    (fun r _ hr => by simpa using hmk_early r hr)
  -- Transport `hsteps0` along `Pin3Wire.step_mapTrace` + `mapTrace_history`
  have hsteps1 : (List.range' 0 27).foldlM
      (Sequential.step (Refine.history (pin3H H) (pin3Ks ks)) (castScript hlenEq mkScript)
        (Pin3Wire.swapMagic x) claims stops)
      (value (H init)) = some (value last) :=
    (castScript_foldlM hlenEq H ks mkScript x claims stops (List.range' 0 27) (value (H init))).trans hsteps0
  -- Extract the prefix fold from `ok : parseProof ... = some z`.
  unfold parseProof at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, hfmt_ok, _, _, d0, hd0, hfold⟩ := ok
  have hpub_len : data.length = 2037 := by
    by_contra hne; simp [guard, hne] at hfmt_ok
  have hx_len : x.length = 65372 := by
    by_contra hne
    have hf : ¬ format (Pin3Wire.swapMagic x) := fun h => hne (by simpa [Pin3Wire.swapMagic_length] using h.1)
    simp [guard, hf] at hfmt_ok
  have hroot_len : (slice x 16 32).length = 32 := by simp [slice, hx_len]
  have hsw : Pin3Wire.swapHeader init = header ++ data ++ slice (Pin3Wire.swapMagic x) 16 32 := by
    rw [hinit, Pin3Wire.swapMagic_slice_ge7 x 16 32 (by decide)]
    exact Pin3Wire.swapHeader_pin3Initial data (slice x 16 32) hpub_len hroot_len
  rw [← hsw] at hd0
  have hd0_val : d0 = value (H init) := by
    have h1 := history_lookup_eq hd0
    simpa [pin3H, Pin3Wire.swapHeader_involutive] using h1
  subst hd0_val
  have hrows_split : rows = List.range' 0 27 ++ (27 :: List.range' 30 6 ++ List.range' 49 7) := by
    decide
  rw [hrows_split, List.foldlM_append, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold
  obtain ⟨u1, hfold1, _⟩ := hfold
  obtain ⟨hab_eq, _⟩ := foldlM_det hfold1 hsteps1
  intro r hr
  have hmem : r ∈ List.range' 0 27 := by simp; omega
  have hab_r := hab_eq r hmem
  have hkr_lt : 3 * r < tagged.length := by omega
  refine ⟨tagged[3 * r], List.getElem?_eq_getElem hkr_lt, ?_⟩
  have hreq : RequestAt ks (1 + 3 * r) tagged[3 * r] := by
    refine ⟨init :: tagged.take (3 * r), tagged.drop (3 * r + 1) ++ rest, ?_, by simp; omega⟩
    have hsplit : tagged = tagged.take (3 * r) ++ tagged[3 * r] :: tagged.drop (3 * r + 1) := by
      have := List.take_append_drop (3 * r) tagged
      rw [List.drop_eq_getElem_cons hkr_lt] at this
      exact this.symm
    rw [hks, List.cons_append]
    congr 1
    have hta : tagged ++ rest = (tagged.take (3 * r) ++ tagged[3 * r] :: tagged.drop (3 * r + 1)) ++ rest :=
      congrArg (· ++ rest) hsplit
    rw [List.append_assoc, List.cons_append] at hta
    exact hta
  rw [hab_r]
  have hout : output (Refine.history (pin3H H) (pin3Ks ks))
      (castScript hlenEq mkScript (stageOf r).1 (stageOf r).2).pos =
      output (Refine.history H ks) (mkScript (stageOf r).1 (stageOf r).2).pos := by
    rw [castScript_output, ← mapTrace_history]
    exact Pin3Wire.mapTrace_output (Refine.history H ks) (mkScript (stageOf r).1 (stageOf r).2).pos
  exact hout.trans (request_value hreq (hmk_early r hr) rfl)

/-- Connects `r.p.point_alpha` (all 10 coordinates, canonical) directly to `a.w .masked`,
and returns `wide` from `Observed.read_rows` with all 17 early coins matching `a.w`. -/
theorem source_masked_coins {D : Geometry M F G} {H : Bytes → Block}
    {pub : PairForestTerminalStatement24} {o : Option CanonicalPublicSlices}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {data : Bytes} {stops : Stops} {z : Digest} {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l}
    (h : SHA H) (inputs : PublicMatch pub o data)
    (src : Source H pub o b s ks r)
    (ord : OrderedStates (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (uniq : Uncontested basisF (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (ok : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log)
      (Pin3Wire.swapMagic (bytes b.val)) r.claims stops data = some z)
    (success : ∀ i, (Online.readCoins basisF D (v2Packing D)
      (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome)
    (leaves : Leaves Bytes) :
    let a := Online.attempt basisF D (v2Packing D) (Refine.history (pin3H H) (pin3Ks ks)) log success leaves
    ∀ j : Fin 10, ∃ q, r.p.point_alpha.val[j.val]? = some q ∧ CanonF q ∧
      absF q = (a.w .masked : Fin 10 → F) j := by
  let t := Refine.history (pin3H H) (pin3Ks ks)
  let a := Online.attempt basisF D (v2Packing D) t log success leaves
  have exec := Online.execution basisF D (v2Packing D) t log success leaves
  have len := src.wire.1.1
  rw [bytes_length] at len
  obtain ⟨pre, mid, order, prep, _, _⟩ := src.phases
  obtain ⟨_, hhead⟩ := initial_match h inputs len prep
  obtain ⟨sem, initial, vals, last, tail, esem, hpre_eq, hsr⟩ :=
    prep_has_state_rows h pub o b s _ r.g r.p pre len prep
  obtain ⟨init, pos, sum, wide, _, _, hinit_eq, hrows_ev, _, _, _⟩ := hsr
  have hinit_match : init = Pin3Wire.pin3Header ++ data ++ slice (bytes b.val) 16 32 := by
    have h1 : pre.head? = some init := by rw [hpre_eq, hinit_eq]; rfl
    exact Option.some.inj (h1.symm.trans hhead)
  obtain ⟨u_sem, eu_sem, sz_sem, eq_sem⟩ := region b 16#usize 8040#usize 8024 (by decide) (by simp; omega)
  unfold sectionAt at esem
  rw [esem, Result.ok.injEq] at eu_sem
  subst u_sem
  obtain ⟨_, chain, hvals⟩ := read_rows_samples h sem sz_sem eq_sem s (H init)
    (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)
    last wide r.p.point_alpha sum pos _ ⟨hrows_ev, rfl⟩
  have hks_eq : ks = (init :: callsOf (Observed.read_rows sem s (H init)
      (Array.repeat 17#usize Quintic.ZERO) (Array.repeat 10#usize Quintic.ZERO)) H) ++
      (tail ++ mid ++ callsOf (Observed.merged_merkle_f5 b r.p r.root s) H) := by
    rw [order, hpre_eq, hinit_eq]; simp [List.append_assoc]
  have hab := early_absorbed_match hks_eq chain.size chain hinit_match ok
  dsimp only
  intro j
  obtain ⟨kr1, hkr1, _, halpha⟩ := hvals (17 + j.val) (by omega)
  obtain ⟨q, hq, cq, vq⟩ := halpha (by omega)
  obtain ⟨kr2, hkr2, habj⟩ := hab (17 + j.val) (by omega)
  rw [hkr1, Option.some.injEq] at hkr2
  subst kr2
  have hidx_sub : 17 + j.val - 17 = j.val := by omega
  rw [hidx_sub] at hq
  obtain ⟨y, hy, ry⟩ := exec.semanticWords j
  have hs : Single .masked := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hp := probe_ordinary_eq ord uniq ok (i := .masked) hs j (0 : Fin 1) rfl habj
  have ey : y = value (pin3H H (suffix (H kr1) 1)) := Option.some.inj (hy.symm.trans hp)
  subst ey
  refine ⟨q, hq, cq, ?_⟩
  rw [vq, ← pin3H_ordinaryCoin H (H kr1), ordinaryCoin, ← reduce_basis, ry]

/-- Connects the three OOD circle points in `r.p.z` directly to `points D m a.w` via `onCircle`. -/
theorem source_ood_onCircle {D : Geometry M F G} {H : Bytes → Block}
    {b : Slice U8} {s : SolanaDigest} {ks : List Bytes} {r : Values}
    {x data : Bytes} {stops : Stops} {z : Digest} {l : List (Fin (pin3Ks ks).reverse.length)}
    {log : Recorded (Refine.history (pin3H H) (pin3Ks ks)) basisF l}
    (ord : OrderedStates (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (uniq : Uncontested basisF (Refine.history (pin3H H) (pin3Ks ks)) (pin3Ks ks).reverse.length)
    (ok : parseProof (Refine.history (pin3H H) (pin3Ks ks)) (script log) x r.claims stops data = some z)
    (valid : StopsValid basisF (Refine.history (pin3H H) (pin3Ks ks)) (script log) stops)
    (ab : AbsorbedMatch H ks log b s r)
    (success : ∀ i, (Online.readCoins basisF D (v2Packing D)
      (Refine.history (pin3H H) (pin3Ks ks)) log i).isSome)
    (leaves : Leaves Bytes) :
    let a := Online.attempt basisF D (v2Packing D) (Refine.history (pin3H H) (pin3Ks ks)) log success leaves
    let pts := points D m a.w
    let ts : Fin 3 → F := fun k => match k.val with | 0 => pts.1 | 1 => pts.2.1 | _ => pts.2.2
    ∀ k : Fin 3, ∃ pt, r.p.z.val[k.val]? = some pt ∧ onCircle (ts k) pt := by
  let t := Refine.history (pin3H H) (pin3Ks ks)
  let a := Online.attempt basisF D (v2Packing D) t log success leaves
  obtain ⟨_, _, d27, u, v, w, ca, cb, cc, _, fa, fb, fc, _, hpz, hab27⟩ := ab.ood
  have h0 := ood_coord_eq ord uniq ok valid success leaves hab27 (0 : Fin 3) 0#u8 rfl (pin3H_first fa)
  have h1 := ood_coord_eq ord uniq ok valid success leaves hab27 (1 : Fin 3) 1#u8 rfl (pin3H_first fb)
  have h2 := ood_coord_eq ord uniq ok valid success leaves hab27 (2 : Fin 3) 2#u8 rfl (pin3H_first fc)
  have hp : points D m a.w = (((v2Packing D .ood).symm (a.w .ood) (0 : Fin 3)).val,
      ((v2Packing D .ood).symm (a.w .ood) (1 : Fin 3)).val,
      ((v2Packing D .ood).symm (a.w .ood) (2 : Fin 3)).val) := by
    unfold points; rcases a.w .ood with ⟨p1, p2, p3⟩; rfl
  dsimp only [a] at hp h0 h1 h2
  dsimp only
  intro k
  fin_cases k
  · refine ⟨u, by rw [hpz]; rfl, ?_⟩
    show onCircle (points D m (Online.attempt basisF D (v2Packing D) t log success leaves).w).1 u
    rw [hp, h0]; exact (pin3H_first fa).2.2.2.2
  · refine ⟨v, by rw [hpz]; rfl, ?_⟩
    show onCircle (points D m (Online.attempt basisF D (v2Packing D) t log success leaves).w).2.1 v
    rw [hp, h1]; exact (pin3H_first fb).2.2.2.2
  · refine ⟨w, by rw [hpz]; rfl, ?_⟩
    show onCircle (points D m (Online.attempt basisF D (v2Packing D) t log success leaves).w).2.2 w
    rw [hp, h2]; exact (pin3H_first fc).2.2.2.2

#print axioms row_body_updates
#print axioms read_rows_samples
#print axioms prep_has_state_rows
#print axioms source_masked_coins
#print axioms source_ood_onCircle
end
end V2.Refine.OnlineProof
