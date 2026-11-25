import Link37e
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open AspisV8R15.ExactTowerBase (M31Exact QM31Exact)
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem array_idx_ok37 {α : Type} {n : Usize} [Inhabited α] (a : Array α n) (i : Usize)
    (hi : i.val < a.val.length) : Array.index_usize a i = ok a.val[i.val]! := by
  unfold Array.index_usize
  have : a.val[i.val]? = some a.val[i.val] := List.getElem?_eq_getElem hi
  simp [Array.getElem?_Usize_eq, this, getElem!_pos a.val i.val hi]

/-- The layout's `active` array (prover side) and the `u16` row masks (statement side) agree on every row number. -/
theorem active_masks_link_37 (platform : I1.PlatformWord64) (a : Array Bool 1024#usize) (m : Array U16 64#usize)
    (ha : pool_v1_pair_forest_copy_active_rows = ok (core.result.Result.Ok a))
    (hm : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1
      = ok (core.result.Result.Ok m)) :
    ∀ r, r < 1024 → a.val[r]? = some (maskBitB37 m r) := by
  -- the rows vector, from the active-array side
  have hrows_a : ∃ rows, aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1
      = ok (core.result.Result.Ok rows) ∧ active_rows (alloc.vec.Vec.deref rows) = ok a := by
    unfold pool_v1_pair_forest_copy_active_rows at ha
    obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ ha
    cases r
    case Err e =>
      exfalso
      simp [core.result.Result.map, core.result.Result.map_err, bind_tc_eq, bind_ok,
        pool_v1_pair_forest_copy_active_rows.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once] at h
    case Ok rows =>
      unfold core.result.Result.map at h
      obtain ⟨mapped, hmap, h⟩ := I1.bind_returns _ _ _ h
      dsimp only at hmap
      obtain ⟨m', hm', hmap⟩ := I1.bind_returns _ _ _ hmap
      have em := Result.ok_injective hmap
      subst em
      unfold core.result.Result.map_err at h
      dsimp only at h
      have e2 : m' = a := core.result.Result.Ok.inj (Result.ok_injective h)
      subst e2
      unfold pool_v1_pair_forest_copy_active_rows.closure.Insts.CoreOpsFunctionFnOnceTupleVecU16ArrayBool1024.call_once at hm'
      exact ⟨rows, hr, hm'⟩
  obtain ⟨rows, hrows, hact⟩ := hrows_a
  -- the same rows vector, from the masks side
  have hmask_loop : ∃ rows', aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_rows_v1
      = ok (core.result.Result.Ok rows') ∧
      aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1_loop rows'
        (Array.repeat 64#usize 0#u16) = ok m := by
    unfold aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 at hm
    simp only [bind_tc_eq, bind_ok] at hm
    obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ hm
    cases r
    case Err e =>
      exfalso
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
    case Ok rows' =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨iter, hiter, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨masks1, hl, h⟩ := I1.bind_returns _ _ _ h
      have e := core.result.Result.Ok.inj (Result.ok_injective h)
      subst e
      have hit : rows' = iter := Result.ok_injective (by simpa [alloc.vec.IntoIteratorVec.into_iter] using hiter)
      subst hit
      exact ⟨rows', hr, hl⟩
  obtain ⟨rows', hrows', hloop⟩ := hmask_loop
  have heq : rows' = rows := core.result.Result.Ok.inj (Result.ok_injective (hrows'.symm.trans hrows))
  subst heq
  have hs := active_rows_37 platform _ _ hact
  have hmb := masks_loop_37 platform rows' (Array.repeat 64#usize 0#u16) m
    (by
      intro r hr
      simp only [maskBitB37]
      rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
      have h64 : (64#usize).val = 64 := by simp
      have : r / 16 < 64 := by omega
      simp [h64, this])
    hloop
  intro r hr
  rw [hs r hr, hmb r hr]
  simp [alloc.vec.Vec.deref, Slice.from_val]

/-- A table balanced over the rows inactive in a layout `active` array is balanced over the rows whose mask bit is clear. -/
def BalMaskQ37 (m : Array U16 64#usize) (l : List aspis_core.field.QM31) : Prop :=
  l.length = 1024 ∧ (∀ x ∈ l, CanonQM31 x) ∧
  ∑ k ∈ Finset.range 1024, (if maskBitB37 m k = false then absQM31 ((l[k]?).getD aspis_core.field.QM31.ZERO) else 0) = 0

def BalMaskM37 (m : Array U16 64#usize) (l : List aspis_core.field.M31) : Prop :=
  l.length = 1024 ∧ (∀ x ∈ l, CanonM31 x) ∧
  ∑ k ∈ Finset.range 1024, (if maskBitB37 m k = false then absM31 ((l[k]?).getD aspis_core.field.M31.ZERO) else 0) = 0

theorem bal_mask_q37 (a : Act37) (m : Array U16 64#usize) (l : List aspis_core.field.QM31)
    (hlink : ∀ r, r < 1024 → a.val[r]? = some (maskBitB37 m r)) (hb : BalQ37 a l) : BalMaskQ37 m l := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨h1, h2, (Finset.sum_congr rfl (fun k hk => ?_)).trans h3⟩
  have hk' : k < 1024 := Finset.mem_range.mp hk
  rw [hlink k hk']
  simp

theorem bal_mask_m37 (a : Act37) (m : Array U16 64#usize) (l : List aspis_core.field.M31)
    (hlink : ∀ r, r < 1024 → a.val[r]? = some (maskBitB37 m r)) (hb : BalM37 a l) : BalMaskM37 m l := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨h1, h2, (Finset.sum_congr rfl (fun k hk => ?_)).trans h3⟩
  have hk' : k < 1024 := Finset.mem_range.mp hk
  rw [hlink k hk']
  simp

/-- The emitted `prover.inactive_sum_k` over a balanced table is exactly `ZERO`. -/
theorem inactive_sum_k_zero_37 (platform : I1.PlatformWord64) (m : Array U16 64#usize) (l : List aspis_core.field.QM31)
    (s : Slice aspis_core.field.QM31) (hs : s.val = l) (hb : BalMaskQ37 m l) :
    prover.inactive_sum_k s m = ok aspis_core.field.QM31.ZERO := by
  obtain ⟨hlen, hcan, hsum⟩ := hb
  unfold prover.inactive_sum_k prover.inactive_sum_k_loop
  have hslen : (Slice.len s).val = 1024 := by rw [slice_len_val26, hs, hlen]
  have hstep : ∀ x : aspis_core.field.QM31 × Usize × U32,
      (x.2.1.val ≤ 1024 ∧ x.2.2.val = x.2.1.val ∧ CanonQM31 x.1 ∧
        absQM31 x.1 = ∑ k ∈ Finset.range x.2.1.val,
          (if maskBitB37 m k = false then absQM31 ((l[k]?).getD aspis_core.field.QM31.ZERO) else 0)) →
      ∃ r, prover.inactive_sum_k_loop.body s m x.1 x.2.1 x.2.2 = ok r ∧
        match r with
        | .cont y => (y.2.1.val ≤ 1024 ∧ y.2.2.val = y.2.1.val ∧ CanonQM31 y.1 ∧
            absQM31 y.1 = ∑ k ∈ Finset.range y.2.1.val,
              (if maskBitB37 m k = false then absQM31 ((l[k]?).getD aspis_core.field.QM31.ZERO) else 0)) ∧
            1024 - y.2.1.val < 1024 - x.2.1.val
        | .done z => (CanonQM31 z ∧ absQM31 z = ∑ k ∈ Finset.range 1024,
              (if maskBitB37 m k = false then absQM31 ((l[k]?).getD aspis_core.field.QM31.ZERO) else 0)) := by
    rintro ⟨sum, row, bit⟩ ⟨hle, hbit, hcs, hsm⟩
    dsimp only at hle hbit hcs hsm
    unfold prover.inactive_sum_k_loop.body
    by_cases hlt : row < Slice.len s
    · simp only [hlt, ite_true]
      have hrow : row.val < 1024 := by
        have := (UScalar.lt_equiv row (Slice.len s)).mp hlt; omega
      have hs4 := shr4_val37 platform row
      have hmlen : m.val.length = 64 := m.property
      have hidx : (Usize.wrapping_shr row 4#u32).val < m.val.length := by rw [hs4, hmlen]; omega
      have hi2 : Array.index_usize m (Usize.wrapping_shr row 4#u32) = ok (m.val[row.val / 16]!) := by
        rw [array_idx_ok37 m _ hidx, hs4]
      have hrl : row.val < s.val.length := by rw [hs, hlen]; exact hrow
      have hx : Slice.index_usize s row = ok (s.val[row.val]!) := by
        unfold Slice.index_usize
        have : s.val[row.val]? = some s.val[row.val] := List.getElem?_eq_getElem hrl
        simp [Slice.getElem?_Usize_eq, this, getElem!_pos s.val row.val hrl]
      have hprobe := probe_zero_iff37 (m.val[row.val / 16]!) bit (row.val % 16) (by rw [hbit])
      have hw := wrap_succ37 row (Slice.len s) ((UScalar.lt_equiv row (Slice.len s)).mp hlt)
      have hbw : (U32.wrapping_add bit 1#u32).val = bit.val + 1 := by
        rw [U32.wrapping_add_val_eq]
        have h32 : UScalar.size UScalarTy.U32 = 4294967296 := by
          have hb : UScalarTy.U32.numBits = 32 := rfl
          rw [UScalar.size_def, hb]; norm_num
        have h1u : (1#u32).val = 1 := by simp
        have : bit.val + (1#u32).val < UScalar.size UScalarTy.U32 := by rw [h32, h1u]; omega
        rw [Nat.mod_eq_of_lt this, h1u]
      have hlrow : l[row.val]! = s.val[row.val]! := by
        rw [hs]
      have hcell : CanonQM31 (s.val[row.val]!) := by
        rw [← hlrow]
        have : l[row.val]! ∈ l := by
          rw [getElem!_pos l row.val (by rw [hs] at hrl; exact hrl)]; exact List.getElem_mem _
        exact hcan _ this
      have hgd : (l[row.val]?).getD aspis_core.field.QM31.ZERO = s.val[row.val]! := by
        rw [← hlrow, List.getElem?_eq_getElem (by rw [hs] at hrl; exact hrl), getElem!_pos l row.val (by rw [hs] at hrl; exact hrl)]
        rfl
      have hmb : maskBitB37 m row.val = (m.val[row.val / 16]!).val.testBit (row.val % 16) := rfl
      by_cases hz : (m.val[row.val / 16]! &&& U16.wrapping_shl 1#u16 (bit &&& 15#u32)) = 0#u16
      · have hbit0 : (m.val[row.val / 16]!).val.testBit (row.val % 16) = false := hprobe.mp hz
        obtain ⟨z, hz1, hzc, hzd⟩ := qm31_add_refines sum _ hcs hcell
        refine ⟨.cont (z, Usize.wrapping_add row 1#usize, U32.wrapping_add bit 1#u32), ?_, ?_⟩
        · simp only [lift, bind_ok, hi2, hz, ite_true, hx, hz1]
        · refine ⟨⟨by rw [hw]; omega, by rw [hbw, hw, hbit], hzc, ?_⟩, by rw [hw]; omega⟩
          rw [hw, Finset.sum_range_succ, hzd, hsm, hmb, hbit0, hgd]
          simp
      · have hbit1 : (m.val[row.val / 16]!).val.testBit (row.val % 16) = true := by
          by_contra hne
          have hne' : (m.val[row.val / 16]!).val.testBit (row.val % 16) = false := by simpa using hne
          exact hz (hprobe.mpr hne')
        refine ⟨.cont (sum, Usize.wrapping_add row 1#usize, U32.wrapping_add bit 1#u32), ?_, ?_⟩
        · simp only [lift, bind_ok, hi2, hz, ite_false]
        · refine ⟨⟨by rw [hw]; omega, by rw [hbw, hw, hbit], hcs, ?_⟩, by rw [hw]; omega⟩
          rw [hw, Finset.sum_range_succ, hsm, hmb, hbit1]
          simp
    · simp only [hlt, ite_false]
      have hge : 1024 ≤ row.val := by
        have := (UScalar.le_equiv (Slice.len s) row).mp (not_lt.mp hlt); omega
      have hrow : row.val = 1024 := by omega
      refine ⟨.done sum, rfl, hcs, ?_⟩
      rw [hsm, hrow]
  obtain ⟨y, hy, hcy, hay⟩ := I2.loop_ok_inv30
    (fun p => prover.inactive_sum_k_loop.body s m p.1 p.2.1 p.2.2)
    (fun p => 1024 - p.2.1.val)
    (fun p => p.2.1.val ≤ 1024 ∧ p.2.2.val = p.2.1.val ∧ CanonQM31 p.1 ∧
      absQM31 p.1 = ∑ k ∈ Finset.range p.2.1.val,
        (if maskBitB37 m k = false then absQM31 ((l[k]?).getD aspis_core.field.QM31.ZERO) else 0))
    (fun y => CanonQM31 y ∧ absQM31 y = ∑ k ∈ Finset.range 1024,
        (if maskBitB37 m k = false then absQM31 ((l[k]?).getD aspis_core.field.QM31.ZERO) else 0))
    (aspis_core.field.QM31.ZERO, 0#usize, 0#u32)
    ⟨by simp, by simp, qm31_zero_canon, by simp [absQM31_zero]⟩
    (by
      intro x hx
      obtain ⟨r, hr, hp⟩ := hstep x hx
      exact ⟨r, hr, by cases r <;> simpa using hp⟩)
  rw [hy]
  congr 1
  exact qm31_decode_injective _ _ hcy qm31_zero_canon (by rw [hay, hsum, absQM31_zero])

/-- The emitted `prover.inactive_sum_m31` over a balanced table is exactly `ZERO`. -/
theorem inactive_sum_m31_zero_37 (platform : I1.PlatformWord64) (m : Array U16 64#usize) (l : List aspis_core.field.M31)
    (s : Slice aspis_core.field.M31) (hs : s.val = l) (hb : BalMaskM37 m l) :
    prover.inactive_sum_m31 s m = ok aspis_core.field.M31.ZERO := by
  obtain ⟨hlen, hcan, hsum⟩ := hb
  unfold prover.inactive_sum_m31 prover.inactive_sum_m31_loop
  have hslen : (Slice.len s).val = 1024 := by rw [slice_len_val26, hs, hlen]
  have hstep : ∀ x : aspis_core.field.M31 × Usize × U32,
      (x.2.1.val ≤ 1024 ∧ x.2.2.val = x.2.1.val ∧ CanonM31 x.1 ∧
        absM31 x.1 = ∑ k ∈ Finset.range x.2.1.val,
          (if maskBitB37 m k = false then absM31 ((l[k]?).getD aspis_core.field.M31.ZERO) else 0)) →
      ∃ r, prover.inactive_sum_m31_loop.body s m x.1 x.2.1 x.2.2 = ok r ∧
        match r with
        | .cont y => (y.2.1.val ≤ 1024 ∧ y.2.2.val = y.2.1.val ∧ CanonM31 y.1 ∧
            absM31 y.1 = ∑ k ∈ Finset.range y.2.1.val,
              (if maskBitB37 m k = false then absM31 ((l[k]?).getD aspis_core.field.M31.ZERO) else 0)) ∧
            1024 - y.2.1.val < 1024 - x.2.1.val
        | .done z => (CanonM31 z ∧ absM31 z = ∑ k ∈ Finset.range 1024,
              (if maskBitB37 m k = false then absM31 ((l[k]?).getD aspis_core.field.M31.ZERO) else 0)) := by
    rintro ⟨sum, row, bit⟩ ⟨hle, hbit, hcs, hsm⟩
    dsimp only at hle hbit hcs hsm
    unfold prover.inactive_sum_m31_loop.body
    by_cases hlt : row < Slice.len s
    · simp only [hlt, ite_true]
      have hrow : row.val < 1024 := by
        have := (UScalar.lt_equiv row (Slice.len s)).mp hlt; omega
      have hs4 := shr4_val37 platform row
      have hmlen : m.val.length = 64 := m.property
      have hidx : (Usize.wrapping_shr row 4#u32).val < m.val.length := by rw [hs4, hmlen]; omega
      have hi2 : Array.index_usize m (Usize.wrapping_shr row 4#u32) = ok (m.val[row.val / 16]!) := by
        rw [array_idx_ok37 m _ hidx, hs4]
      have hrl : row.val < s.val.length := by rw [hs, hlen]; exact hrow
      have hx : Slice.index_usize s row = ok (s.val[row.val]!) := by
        unfold Slice.index_usize
        have : s.val[row.val]? = some s.val[row.val] := List.getElem?_eq_getElem hrl
        simp [Slice.getElem?_Usize_eq, this, getElem!_pos s.val row.val hrl]
      have hprobe := probe_zero_iff37 (m.val[row.val / 16]!) bit (row.val % 16) (by rw [hbit])
      have hw := wrap_succ37 row (Slice.len s) ((UScalar.lt_equiv row (Slice.len s)).mp hlt)
      have hbw : (U32.wrapping_add bit 1#u32).val = bit.val + 1 := by
        rw [U32.wrapping_add_val_eq]
        have h32 : UScalar.size UScalarTy.U32 = 4294967296 := by
          have hb : UScalarTy.U32.numBits = 32 := rfl
          rw [UScalar.size_def, hb]; norm_num
        have h1u : (1#u32).val = 1 := by simp
        have : bit.val + (1#u32).val < UScalar.size UScalarTy.U32 := by rw [h32, h1u]; omega
        rw [Nat.mod_eq_of_lt this, h1u]
      have hlrow : l[row.val]! = s.val[row.val]! := by
        rw [hs]
      have hcell : CanonM31 (s.val[row.val]!) := by
        rw [← hlrow]
        have : l[row.val]! ∈ l := by
          rw [getElem!_pos l row.val (by rw [hs] at hrl; exact hrl)]; exact List.getElem_mem _
        exact hcan _ this
      have hgd : (l[row.val]?).getD aspis_core.field.M31.ZERO = s.val[row.val]! := by
        rw [← hlrow, List.getElem?_eq_getElem (by rw [hs] at hrl; exact hrl), getElem!_pos l row.val (by rw [hs] at hrl; exact hrl)]
        rfl
      have hmb : maskBitB37 m row.val = (m.val[row.val / 16]!).val.testBit (row.val % 16) := rfl
      by_cases hz : (m.val[row.val / 16]! &&& U16.wrapping_shl 1#u16 (bit &&& 15#u32)) = 0#u16
      · have hbit0 : (m.val[row.val / 16]!).val.testBit (row.val % 16) = false := hprobe.mp hz
        obtain ⟨z, hz1, hzc, hzd⟩ := m31_add_refines sum _ hcs hcell
        refine ⟨.cont (z, Usize.wrapping_add row 1#usize, U32.wrapping_add bit 1#u32), ?_, ?_⟩
        · simp only [lift, bind_ok, hi2, hz, ite_true, hx, hz1]
        · refine ⟨⟨by rw [hw]; omega, by rw [hbw, hw, hbit], hzc, ?_⟩, by rw [hw]; omega⟩
          rw [hw, Finset.sum_range_succ, hzd, hsm, hmb, hbit0, hgd]
          simp
      · have hbit1 : (m.val[row.val / 16]!).val.testBit (row.val % 16) = true := by
          by_contra hne
          have hne' : (m.val[row.val / 16]!).val.testBit (row.val % 16) = false := by simpa using hne
          exact hz (hprobe.mpr hne')
        refine ⟨.cont (sum, Usize.wrapping_add row 1#usize, U32.wrapping_add bit 1#u32), ?_, ?_⟩
        · simp only [lift, bind_ok, hi2, hz, ite_false]
        · refine ⟨⟨by rw [hw]; omega, by rw [hbw, hw, hbit], hcs, ?_⟩, by rw [hw]; omega⟩
          rw [hw, Finset.sum_range_succ, hsm, hmb, hbit1]
          simp
    · simp only [hlt, ite_false]
      have hge : 1024 ≤ row.val := by
        have := (UScalar.le_equiv (Slice.len s) row).mp (not_lt.mp hlt); omega
      have hrow : row.val = 1024 := by omega
      refine ⟨.done sum, rfl, hcs, ?_⟩
      rw [hsm, hrow]
  obtain ⟨y, hy, hcy, hay⟩ := I2.loop_ok_inv30
    (fun p => prover.inactive_sum_m31_loop.body s m p.1 p.2.1 p.2.2)
    (fun p => 1024 - p.2.1.val)
    (fun p => p.2.1.val ≤ 1024 ∧ p.2.2.val = p.2.1.val ∧ CanonM31 p.1 ∧
      absM31 p.1 = ∑ k ∈ Finset.range p.2.1.val,
        (if maskBitB37 m k = false then absM31 ((l[k]?).getD aspis_core.field.M31.ZERO) else 0))
    (fun y => CanonM31 y ∧ absM31 y = ∑ k ∈ Finset.range 1024,
        (if maskBitB37 m k = false then absM31 ((l[k]?).getD aspis_core.field.M31.ZERO) else 0))
    (aspis_core.field.M31.ZERO, 0#usize, 0#u32)
    ⟨by simp, by simp, m31_zero_canon, by simp [absM31_zero]⟩
    (by
      intro x hx
      obtain ⟨r, hr, hp⟩ := hstep x hx
      exact ⟨r, hr, by cases r <;> simpa using hp⟩)
  rw [hy]
  congr 1
  exact absM31_injective_on _ _ hcy m31_zero_canon (by rw [hay, hsum, absM31_zero])


#print axioms active_masks_link_37
#print axioms inactive_sum_k_zero_37
#print axioms inactive_sum_m31_zero_37
end I3
