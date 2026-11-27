import Sampler37a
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

/-! cref37 item (1), continued: the padding, g, mask-only and cell samplers, and the whole material build.  Statements
are of the form "if the emitted function returned `Ok`, then ...", for every seed and every nonce store. -/

/-- The padding loop: pushes exactly the remaining rows, all canonical. -/
theorem padding_from_37 {H : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (active : Array Bool 1024#usize) (dependent : Usize) :
    ∀ (n : Nat) (expander : SeedExpander H) (values : alloc.vec.Vec aspis_core.field.QM31) (row : Usize),
      1024 - row.val = n → row.val ≤ 1024 → (∀ x ∈ values.val, CanonQM31 x) →
      ∀ out e', sample_mask_h1_padding_from dg expander values row active dependent
        = ok (core.result.Result.Ok out, e') →
        out.val.length = values.val.length + (1024 - row.val) ∧ ∀ x ∈ out.val, CanonQM31 x := by
  obtain ⟨zr, hzr, vzr⟩ := trace_rows26 platform
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro expander values row hn hrle hv out e' h
    rw [sample_mask_h1_padding_from] at h
    obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
    have hiz := Result.ok_injective (hi.symm.trans hzr)
    subst hiz
    by_cases hge : i ≤ row
    · simp only [ge_iff_le, hge, ite_true] at h
      have e := Result.ok_injective h
      have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
      subst e1
      have hge2 : 1024 ≤ row.val := by
        have := hge; simp [UScalar.le_equiv, vzr] at this; exact this
      refine ⟨by omega, hv⟩
    · simp only [ge_iff_le, hge, ite_false] at h
      have hr1 : row.val < 1024 := by
        have := hge; simp [UScalar.le_equiv, vzr] at this; exact this
      obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨⟨r, expander1⟩, hr, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
      rcases r with val | err
      · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        have e2 := Result.ok_injective hcf
        subst e2
        dsimp only at h
        obtain ⟨values1, hv1, h⟩ := I1.bind_returns _ _ _ h
        simp only [lift, bind_ok] at h
        have hq := padding_row_canon33 dg _ _ _ _ _ _ hr
        have hw := I2.wrap_add_small platform row 1#usize (by simp; omega)
        have h1 : (1#usize).val = 1 := by simp
        have hp := vec_push_read26 _ _ _ hv1
        have hcv : ∀ x ∈ values1.val, CanonQM31 x := I1.vec_push_preserves _ _ _ _ hv hq hv1
        have key := ih (1024 - (row.wrapping_add 1#usize).val) (by rw [hw, h1]; omega) _ _ _ rfl
          (by rw [hw, h1]; omega) hcv out e' h
        refine ⟨?_, key.2⟩
        rw [key.1, hp, hw, h1]
        simp
        omega
      · exfalso
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        have e2 := Result.ok_injective hcf
        subst e2
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, bind_ok, bind_tc_ok] at h
        have e := Result.ok_injective h
        have e1 := (Prod.mk.inj e).1
        simp at e1

theorem with_capacity_val37 {α : Type} (n : Usize) : (alloc.vec.Vec.with_capacity α n).val = [] := by
  simp [alloc.vec.Vec.with_capacity]

/-- `sample_mask_h1_padding` returning `Ok`: the padding vector is balanced over the rows inactive in `active`. -/
theorem sample_padding_37 {H : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (expander : SeedExpander H) (active : Array Bool 1024#usize) (dependent : Usize)
    (out : alloc.vec.Vec aspis_core.field.QM31) (e' : SeedExpander H)
    (h : sample_mask_h1_padding dg expander active dependent = ok (core.result.Result.Ok out, e')) :
    BalQ37 active out.val := by
  unfold sample_mask_h1_padding at h
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨r, expander1⟩, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r with val | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have e2 := Result.ok_injective hcf
    subst e2
    dsimp only at h
    have hvc := padding_from_37 platform dg active dependent _ expander _ 0#usize rfl (by simp)
      (by intro x hx; simp [alloc.vec.Vec.with_capacity] at hx) _ _ hr
    obtain ⟨hlen0, hcan0⟩ := hvc
    simp only [lift, bind_ok] at h
    obtain ⟨⟨r1, s1⟩, hb, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
    rcases r1 with u | err1
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      have e3 := Result.ok_injective hcf1
      subst e3
      dsimp only at h
      have e := Result.ok_injective h
      have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
      subst e1
      cases u
      have hlen : val.val.length = 1024 := by
        have := hlen0
        simp [with_capacity_val37] at this
        exact this
      exact (balance_qm31_ok37 platform _ _ _ _ hlen hcan0 hb).2.2
    · exfalso
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      have e2 := Result.ok_injective hcf1
      subst e2
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok, bind_tc_ok] at h
      have e := Result.ok_injective h
      have e1 := (Prod.mk.inj e).1
      simp at e1
  · exfalso
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have e2 := Result.ok_injective hcf
    subst e2
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_ok, bind_tc_ok] at h
    have e := Result.ok_injective h
    have e1 := (Prod.mk.inj e).1
    simp at e1

/-- `sample_mask_g` returning `Ok`: balanced over the inactive rows. -/
theorem sample_mask_g_37 {H : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (expander : SeedExpander H) (active : Array Bool 1024#usize) (dependent : Usize)
    (out : alloc.vec.Vec aspis_core.field.QM31) (e' : SeedExpander H)
    (h : sample_mask_g dg expander active dependent = ok (core.result.Result.Ok out, e')) :
    BalQ37 active out.val := by
  unfold sample_mask_g at h
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨zr, hzr, vzr⟩ := trace_rows26 platform
  have hiz := Result.ok_injective (hi.symm.trans hzr)
  subst hiz
  obtain ⟨⟨r, expander1, g1⟩, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r with val | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have e2 := Result.ok_injective hcf
    subst e2
    dsimp only at h
    obtain ⟨hlen0, hcan0⟩ := sample_qm31_into_37 platform dg expander _ _ (by simp [with_capacity_val37]) _ _ hr
    simp only [lift, bind_ok] at h
    obtain ⟨⟨r1, s1⟩, hb, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
    rcases r1 with u | err1
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      have e3 := Result.ok_injective hcf1
      subst e3
      dsimp only at h
      have e := Result.ok_injective h
      have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
      subst e1
      cases u
      have hlen : g1.val.length = 1024 := by
        have := hlen0
        simp [with_capacity_val37, vzr] at this
        exact this
      exact (balance_qm31_ok37 platform _ _ _ _ hlen hcan0 hb).2.2
    · exfalso
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      have e2 := Result.ok_injective hcf1
      subst e2
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok, bind_tc_ok] at h
      have e := Result.ok_injective h
      have e1 := (Prod.mk.inj e).1
      simp at e1
  · exfalso
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have e2 := Result.ok_injective hcf
    subst e2
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_ok, bind_tc_ok] at h
    have e := Result.ok_injective h
    have e1 := (Prod.mk.inj e).1
    simp at e1

/-- `sample_mask_column` returning `Ok`: one mask-only column, balanced over the inactive rows. -/
theorem sample_mask_column_37 {H : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (expander : SeedExpander H) (active : Array Bool 1024#usize) (dependent : Usize)
    (out : alloc.vec.Vec aspis_core.field.M31) (e' : SeedExpander H)
    (h : sample_mask_column dg expander active dependent = ok (core.result.Result.Ok out, e')) :
    BalM37 active out.val := by
  unfold sample_mask_column at h
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨zr, hzr, vzr⟩ := trace_rows26 platform
  have hiz := Result.ok_injective (hi.symm.trans hzr)
  subst hiz
  obtain ⟨⟨r, expander1, g1⟩, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r with val | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have e2 := Result.ok_injective hcf
    subst e2
    dsimp only at h
    obtain ⟨hlen0, hcan0⟩ := sample_m31_into_37 platform dg expander _ _ (by simp [with_capacity_val37]) _ _ hr
    simp only [lift, bind_ok] at h
    obtain ⟨⟨r1, s1⟩, hb, h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := I1.bind_returns _ _ _ h
    rcases r1 with u | err1
    · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      have e3 := Result.ok_injective hcf1
      subst e3
      dsimp only at h
      have e := Result.ok_injective h
      have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
      subst e1
      cases u
      have hlen : g1.val.length = 1024 := by
        have := hlen0
        simp [with_capacity_val37, vzr] at this
        exact this
      exact (balance_m31_ok37 platform _ _ _ _ hlen hcan0 hb).2.2
    · exfalso
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
      have e2 := Result.ok_injective hcf1
      subst e2
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok, bind_tc_ok] at h
      have e := Result.ok_injective h
      have e1 := (Prod.mk.inj e).1
      simp at e1
  · exfalso
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have e2 := Result.ok_injective hcf
    subst e2
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_ok, bind_tc_ok] at h
    have e := Result.ok_injective h
    have e1 := (Prod.mk.inj e).1
    simp at e1

/-- `sample_mask_columns` returning `Ok`: all ten mask-only columns are balanced over the inactive rows. -/
theorem sample_mask_columns_37 {H : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (expander : SeedExpander H) (active : Array Bool 1024#usize) (dependent : Usize)
    (out : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize) (e' : SeedExpander H)
    (h : sample_mask_columns dg expander active dependent = ok (core.result.Result.Ok out, e')) :
    ∀ i, i < 10 → BalM37 active (out.val[i]!).val := by
  unfold sample_mask_columns at h
  bt2 r0 hr0 v0
  bt2 r1 hr1 v1
  bt2 r2 hr2 v2
  bt2 r3 hr3 v3
  bt2 r4 hr4 v4
  bt2 r5 hr5 v5
  bt2 r6 hr6 v6
  bt2 r7 hr7 v7
  bt2 r8 hr8 v8
  bt2 r9 hr9 v9
  have e := Result.ok_injective h
  have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
  subst e1
  have k0 := sample_mask_column_37 platform dg _ _ _ _ _ hr0
  have k1 := sample_mask_column_37 platform dg _ _ _ _ _ hr1
  have k2 := sample_mask_column_37 platform dg _ _ _ _ _ hr2
  have k3 := sample_mask_column_37 platform dg _ _ _ _ _ hr3
  have k4 := sample_mask_column_37 platform dg _ _ _ _ _ hr4
  have k5 := sample_mask_column_37 platform dg _ _ _ _ _ hr5
  have k6 := sample_mask_column_37 platform dg _ _ _ _ _ hr6
  have k7 := sample_mask_column_37 platform dg _ _ _ _ _ hr7
  have k8 := sample_mask_column_37 platform dg _ _ _ _ _ hr8
  have k9 := sample_mask_column_37 platform dg _ _ _ _ _ hr9
  intro i hi
  interval_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3
  · exact k4
  · exact k5
  · exact k6
  · exact k7
  · exact k8
  · exact k9

/-- `sample_mask_cells` returning `Ok`: `count` canonical cell masks. -/
theorem sample_mask_cells_37 {H : Type} (platform : I1.PlatformWord64) (dg : aspis_core.digest.Digest32 H)
    (expander : SeedExpander H) (count : Usize)
    (out : alloc.vec.Vec aspis_core.field.M31) (e' : SeedExpander H)
    (h : sample_mask_cells dg expander count = ok (core.result.Result.Ok out, e')) :
    out.val.length = count.val ∧ ∀ x ∈ out.val, CanonM31 x := by
  unfold sample_mask_cells at h
  obtain ⟨⟨r, expander1, c11⟩, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  rcases r with val | err
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have e2 := Result.ok_injective hcf
    subst e2
    dsimp only at h
    have e := Result.ok_injective h
    have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
    subst e1
    obtain ⟨hlen0, hcan0⟩ := sample_m31_into_37 platform dg expander _ _ (by simp [with_capacity_val37]) _ _ hr
    refine ⟨?_, hcan0⟩
    have := hlen0
    simp [with_capacity_val37] at this
    exact this
  · exfalso
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    have e2 := Result.ok_injective hcf
    subst e2
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, bind_ok, bind_tc_ok] at h
    have e := Result.ok_injective h
    have e1 := (Prod.mk.inj e).1
    simp at e1

#print axioms padding_from_37
#print axioms sample_padding_37
#print axioms sample_mask_g_37
#print axioms sample_mask_column_37
#print axioms sample_mask_columns_37
#print axioms sample_mask_cells_37
end I3
