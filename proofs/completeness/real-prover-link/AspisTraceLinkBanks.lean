import AspisTraceLinkFee

/-! Emitted `pair_forest_copy_builder.copy_cell`, `late_row`, and `merged_banks_loop`
composition for the pinned `ProverAspis` extraction: connects `Parts` (the 57 hash blocks,
path block, and aux block) to the 16384-cell `(stable, late)` merged banks. -/
set_option autoImplicit false

namespace AspisRefine.TraceLink
open Aeneas Aeneas.Std Result ProverAspis.aspis_statement.pool_v1.pair_forest_copy_builder

theorem c1_cols_val : (C1_COLS : Usize).val = 16 := by rw [C1_COLS]; simp
theorem path_row0_val : (PATH_ROW0 : Usize).val = 912 := by rw [PATH_ROW0]; simp
theorem aux_row0_val : (AUX_ROW0 : Usize).val = 1008 := by rw [AUX_ROW0]; simp

/-- Pure functional specification of `copy_cell` on `Parts` for `r < 1024`. -/
def copyCellSpec (pt : Parts) (c r : Nat) : U32 :=
  if c < 16 then
    if r < 912 then (pt.blocks.val[r / 16]!).val[(r % 16) * 16 + c]!
    else if r < 1008 then pt.path.val[(r - 912) * 16 + c]!
    else pt.aux.val[(r - 1008) * 16 + c]!
  else 0#u32

/-- Predicate for late-bank rows `544 ≤ r < 864` (blocks 34..53). -/
def isLateRow (r : Nat) : Bool := decide (544 ≤ r ∧ r < 864)

theorem copy_cell_spec (pt : Parts) (c r : Usize) (hpt : pt.blocks.val.length = 57)
    (hr : r.val < 1024) :
    copy_cell pt c r = ok (copyCellSpec pt c.val r.val) := by
  unfold copy_cell copyCellSpec
  by_cases hc : c < C1_COLS
  · have hc' : c.val < 16 := by rw [UScalar.lt_equiv, c1_cols_val] at hc; exact hc
    rw [if_pos hc, if_pos hc']
    by_cases hp : r < PATH_ROW0
    · have hp' : r.val < 912 := by rw [UScalar.lt_equiv, path_row0_val] at hp; exact hp
      rw [if_pos hp, if_pos hp']
      obtain ⟨q, hq, hqv⟩ := UScalar.div_spec r (y := 16#usize) (by simp)
      obtain ⟨m, hm, hmv⟩ := result_of_spec _ _ (UScalar.rem_spec r (y := 16#usize) (by simp))
      have hqv' : q.val = r.val / 16 := by rw [hqv]; simp
      have hmv' : m.val = r.val % 16 := by rw [hmv]; simp
      have hq57 : q.val < pt.blocks.val.length := by rw [hpt, hqv']; omega
      have hm16 : (Usize.wrapping_mul m 16#usize).val = (r.val % 16) * 16 := by
        rw [umul _ _ (by rw [hmv']; simp; omega), hmv']; simp
      have hidx : (Usize.wrapping_add (Usize.wrapping_mul m 16#usize) c).val =
          (r.val % 16) * 16 + c.val := by
        rw [uadd _ _ (by rw [hm16]; omega), hm16]
      rw [hq]; simp only [bind_ok]
      rw [vec_index_ok pt.blocks q hq57]; simp only [bind_ok]
      rw [hm]; simp only [lift, bind_ok]
      rw [index_ok (pt.blocks.val[q.val]!) _ (by rw [hidx]; simp; omega)]
      simp only [hqv', hidx]
    · have hp' : ¬ r.val < 912 := by rw [UScalar.lt_equiv, path_row0_val] at hp; exact hp
      rw [if_neg hp, if_neg hp']
      by_cases ha : r < AUX_ROW0
      · have ha' : r.val < 1008 := by rw [UScalar.lt_equiv, aux_row0_val] at ha; exact ha
        rw [if_pos ha, if_pos ha']
        have hsub : (Usize.wrapping_sub r PATH_ROW0).val = r.val - 912 := by
          rw [Usize.wrapping_sub_val_eq, path_row0_val]
          have hsz := usize_size_ge; rw [UScalar.size_def] at hsz ⊢
          rw [show r.val + (2 ^ UScalarTy.Usize.numBits - 912) =
            (r.val - 912) + 2 ^ UScalarTy.Usize.numBits by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h16 : (Usize.wrapping_mul (Usize.wrapping_sub r PATH_ROW0) 16#usize).val =
            (r.val - 912) * 16 := by
          rw [umul _ _ (by rw [hsub]; simp; omega), hsub]; simp
        have hidx : (Usize.wrapping_add (Usize.wrapping_mul (Usize.wrapping_sub r PATH_ROW0) 16#usize) c).val =
            (r.val - 912) * 16 + c.val := by
          rw [uadd _ _ (by rw [h16]; omega), h16]
        simp only [lift, bind_ok]
        rw [index_ok pt.path _ (by rw [hidx]; simp; omega)]
        simp only [hidx]
      · have ha' : ¬ r.val < 1008 := by rw [UScalar.lt_equiv, aux_row0_val] at ha; exact ha
        rw [if_neg ha, if_neg ha']
        have hsub : (Usize.wrapping_sub r AUX_ROW0).val = r.val - 1008 := by
          rw [Usize.wrapping_sub_val_eq, aux_row0_val]
          have hsz := usize_size_ge; rw [UScalar.size_def] at hsz ⊢
          rw [show r.val + (2 ^ UScalarTy.Usize.numBits - 1008) =
            (r.val - 1008) + 2 ^ UScalarTy.Usize.numBits by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h16 : (Usize.wrapping_mul (Usize.wrapping_sub r AUX_ROW0) 16#usize).val =
            (r.val - 1008) * 16 := by
          rw [umul _ _ (by rw [hsub]; simp; omega), hsub]; simp
        have hidx : (Usize.wrapping_add (Usize.wrapping_mul (Usize.wrapping_sub r AUX_ROW0) 16#usize) c).val =
            (r.val - 1008) * 16 + c.val := by
          rw [uadd _ _ (by rw [h16]; omega), h16]
        simp only [lift, bind_ok]
        rw [index_ok pt.aux _ (by rw [hidx]; simp; omega)]
        simp only [hidx]
  · have hc' : ¬ c.val < 16 := by rw [UScalar.lt_equiv, c1_cols_val] at hc; exact hc
    rw [if_neg hc, if_neg hc']

theorem late_row_spec (k : Usize) :
    late_row k = ok (isLateRow (k.val % 1024)) := by
  unfold late_row isLateRow
  obtain ⟨m, hm, hmv⟩ := result_of_spec _ _ (UScalar.rem_spec k (y := 1024#usize) (by simp))
  have hmv' : m.val = k.val % 1024 := by rw [hmv]; simp
  rw [hm]; simp only [bind_ok]
  by_cases h1 : 544#usize ≤ m
  · have h1v : 544 ≤ m.val := h1
    by_cases h2 : m < 864#usize
    · have h2v : m.val < 864 := by rw [UScalar.lt_equiv] at h2; simpa using h2
      simp [h1, h2, ← hmv', h1v, h2v]
    · have h2v : ¬ m.val < 864 := by rw [UScalar.lt_equiv] at h2; simpa using h2
      simp [h1, h2, ← hmv', h2v]
  · have h1v : ¬ 544 ≤ m.val := h1
    simp [h1, ← hmv', h1v]

theorem merged_banks_loop_spec (pt : Parts) (hpt : pt.blocks.val.length = 57) :
    ∀ (n : Nat) (s : Usize) (st lt : Array U32 16384#usize), s.val + n = 16384 →
      ∃ st' lt', merged_banks_loop { start := s, «end» := 16384#usize } pt st lt = ok (st', lt') ∧
        (∀ k < 16384,
          st'.val[k]! = (if s.val ≤ k then
            if isLateRow (k % 1024) then 0#u32 else copyCellSpec pt (k / 1024) (k % 1024)
            else st.val[k]!) ∧
          lt'.val[k]! = (if s.val ≤ k then
            if isLateRow (k % 1024) then copyCellSpec pt (k / 1024) (k % 1024) else 0#u32
            else lt.val[k]!))
  | 0, s, st, lt, hs => by
      refine ⟨st, lt, ?_, fun k hk => ?_⟩
      · rw [merged_banks_loop, loop]
        simp [merged_banks_loop.body, range_next_ge s 16384#usize (by simp; omega)]
      · constructor <;> rw [if_neg (by omega)]
  | n + 1, s, st, lt, hs => by
      have hslt : s.val < (16384#usize).val := by simp; omega
      obtain ⟨t, ht, hnext⟩ := range_next_lt s 16384#usize hslt
      have hlate := late_row_spec s
      let sv : U32 := if isLateRow (s.val % 1024) then 0#u32 else copyCellSpec pt (s.val / 1024) (s.val % 1024)
      let lv : U32 := if isLateRow (s.val % 1024) then copyCellSpec pt (s.val / 1024) (s.val % 1024) else 0#u32
      let st1 := st.set s sv
      let lt1 := lt.set s lv
      obtain ⟨st', lt', hrest, hspec⟩ := merged_banks_loop_spec pt hpt n t st1 lt1 (by omega)
      have hstep_sv : (if isLateRow (s.val % 1024) then ok 0#u32
          else do let i1 ← s / 1024#usize; let i2 ← s % 1024#usize; copy_cell pt i1 i2) = ok sv := by
        by_cases hl : isLateRow (s.val % 1024) = true
        · simp [sv, hl]
        · have hl' : isLateRow (s.val % 1024) = false := Bool.eq_false_iff.mpr hl
          simp only [sv, hl', Bool.false_eq_true, ite_false]
          obtain ⟨q, hq, hqv⟩ := UScalar.div_spec s (y := 1024#usize) (by simp)
          obtain ⟨m, hm, hmv⟩ := result_of_spec _ _ (UScalar.rem_spec s (y := 1024#usize) (by simp))
          have hqv' : q.val = s.val / 1024 := by rw [hqv]; simp
          have hmv' : m.val = s.val % 1024 := by rw [hmv]; simp
          rw [hq]; simp only [bind_ok]
          rw [hm]; simp only [bind_ok]
          rw [copy_cell_spec pt q m hpt (by omega), hqv', hmv']
      have hstep_lv : (if isLateRow (s.val % 1024) then do
            let i2 ← s % 1024#usize
            let i3 ← i2 / 16#usize
            let a1 ← pt.blocks.index_usize i3
            let i4 ← i2 % 16#usize
            let i5 ← lift (Usize.wrapping_mul i4 16#usize)
            let i6 ← s / 1024#usize
            let i7 ← lift (Usize.wrapping_add i5 i6)
            let i8 ← Array.index_usize a1 i7
            ok (pt, i8)
          else ok (pt, 0#u32)) = ok (pt, lv) := by
        by_cases hl : isLateRow (s.val % 1024) = true
        · simp only [lv, hl, ite_true]
          have hrange : 544 ≤ s.val % 1024 ∧ s.val % 1024 < 864 := of_decide_eq_true hl
          obtain ⟨i2, hi2, hi2v⟩ := result_of_spec _ _ (UScalar.rem_spec s (y := 1024#usize) (by simp))
          have hi2v' : i2.val = s.val % 1024 := by rw [hi2v]; simp
          obtain ⟨i3, hi3, hi3v⟩ := UScalar.div_spec i2 (y := 16#usize) (by simp)
          have hi3v' : i3.val = (s.val % 1024) / 16 := by rw [hi3v, hi2v']; simp
          obtain ⟨i4, hi4, hi4v⟩ := result_of_spec _ _ (UScalar.rem_spec i2 (y := 16#usize) (by simp))
          have hi4v' : i4.val = (s.val % 1024) % 16 := by rw [hi4v, hi2v']; simp
          obtain ⟨i6, hi6, hi6v⟩ := UScalar.div_spec s (y := 1024#usize) (by simp)
          have hi6v' : i6.val = s.val / 1024 := by rw [hi6v]; simp
          have hi5 : (Usize.wrapping_mul i4 16#usize).val = ((s.val % 1024) % 16) * 16 := by
            rw [umul _ _ (by rw [hi4v']; simp; omega), hi4v']; simp
          have hi7 : (Usize.wrapping_add (Usize.wrapping_mul i4 16#usize) i6).val =
              ((s.val % 1024) % 16) * 16 + s.val / 1024 := by
            rw [uadd _ _ (by rw [hi5, hi6v']; omega), hi5, hi6v']
          have hbl : pt.blocks.index_usize i3 = ok (pt.blocks.val[i3.val]!) := by
            simpa using vec_index_ok pt.blocks i3 (by rw [hpt, hi3v']; omega)
          rw [hi2]; simp only [bind_ok]
          rw [hi3]; simp only [bind_ok]
          rw [hbl]; simp only [bind_ok]
          rw [hi4]; simp only [lift, bind_ok]
          rw [hi6]; simp only [lift, bind_ok]
          rw [index_ok (pt.blocks.val[i3.val]!) _ (by rw [hi7]; simp; omega)]
          simp only [bind_ok, hi3v', hi7]
          unfold copyCellSpec
          rw [if_pos (by omega : s.val / 1024 < 16), if_pos (by omega : s.val % 1024 < 912)]
        · have hl' : isLateRow (s.val % 1024) = false := Bool.eq_false_iff.mpr hl
          simp [lv, hl']
      refine ⟨st', lt', ?_, fun k hk => ?_⟩
      · rw [merged_banks_loop, loop]
        have hb : merged_banks_loop.body { start := s, «end» := 16384#usize } pt st lt =
            ok (ControlFlow.cont ({ start := t, «end» := 16384#usize }, pt, st1, lt1)) := by
          unfold merged_banks_loop.body
          simp [hnext, hlate, hstep_sv, update_ok st s sv hslt, hstep_lv, update_ok lt s lv hslt, st1, lt1]
        simp only [hb, bind_ok]
        exact hrest
      · obtain ⟨hst', hlt'⟩ := hspec k hk
        rw [hst', hlt', ht]
        have hst1 : st1.val[k]! = if k = s.val then sv else st.val[k]! := by
          rw [Array.set_val_eq]; exact getElem!_set_list st.val s.val k sv (by rw [st.property]; exact hslt)
        have hlt1 : lt1.val[k]! = if k = s.val then lv else lt.val[k]! := by
          rw [Array.set_val_eq]; exact getElem!_set_list lt.val s.val k lv (by rw [lt.property]; exact hslt)
        by_cases hk1 : s.val + 1 ≤ k
        · constructor
          · rw [if_pos hk1, if_pos (by omega : s.val ≤ k)]
          · rw [if_pos hk1, if_pos (by omega : s.val ≤ k)]
        · constructor
          · rw [if_neg hk1, hst1]
            by_cases e : k = s.val
            · subst e; rw [if_pos rfl, if_pos (Nat.le_refl _)]
            · rw [if_neg e, if_neg (by omega : ¬ s.val ≤ k)]
          · rw [if_neg hk1, hlt1]
            by_cases e : k = s.val
            · subst e; rw [if_pos rfl, if_pos (Nat.le_refl _)]
            · rw [if_neg e, if_neg (by omega : ¬ s.val ≤ k)]

/-- Direct corollary at `s = 0`: every `(c, r)` cell in `(stable, late)` matches `Parts`. -/
theorem merged_banks_loop_zero (pt : Parts) (hpt : pt.blocks.val.length = 57) :
    ∃ st' lt',
      merged_banks_loop { start := 0#usize, «end» := 16384#usize } pt
        (Array.repeat 16384#usize 0#u32) (Array.repeat 16384#usize 0#u32) = ok (st', lt') ∧
      ∀ c < 16, ∀ r < 1024,
        st'.val[c * 1024 + r]! = (if isLateRow r then 0#u32 else copyCellSpec pt c r) ∧
        lt'.val[c * 1024 + r]! = (if isLateRow r then copyCellSpec pt c r else 0#u32) := by
  obtain ⟨st', lt', hloop, hspec⟩ := merged_banks_loop_spec pt hpt 16384 0#usize
    (Array.repeat 16384#usize 0#u32) (Array.repeat 16384#usize 0#u32) (by simp)
  refine ⟨st', lt', hloop, fun c hc r hr => ?_⟩
  have hk : c * 1024 + r < 16384 := by omega
  have hdiv : (c * 1024 + r) / 1024 = c := by omega
  have hmod : (c * 1024 + r) % 1024 = r := by omega
  obtain ⟨hs, hl⟩ := hspec (c * 1024 + r) hk
  simp only [show (0#usize : Usize).val = 0 by simp, Nat.zero_le, ite_true, hdiv, hmod] at hs hl
  exact ⟨hs, hl⟩

#print axioms copy_cell_spec
#print axioms late_row_spec
#print axioms merged_banks_loop_spec
#print axioms merged_banks_loop_zero
end AspisRefine.TraceLink
