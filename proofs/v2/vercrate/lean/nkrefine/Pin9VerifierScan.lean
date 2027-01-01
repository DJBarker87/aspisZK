import nkrefine.FoldpinArithExtra

/-!
# V2-PIN-9 Verifier Canonical-Input Refinements (`Pin9VerifierScan`)

Proves the two canonical-input refinements for `AspisV2Pin8` used by
`ExplicitVerifierNK.back_verify_unobserved_with_slices_nk`:

1. `projected_f5_eq_of_inverses_canon` + `checked_geometry_f5_inverses_canon`:
   every entry in `geo.inverses` validated by `checked_geometry_f5` is `< P`,
   so every `Quintic.mul_m31` in `projected_f5` coincides with `AspisV2`.
2. `line_sums_half_g_loop0_eq_of_canon` + `canonical_scan_f5_folded_canon`:
   every 32-bit word in the 21 folded-leaf slices validated by `canonical_scan_f5`
   is `< P`, which together with canonical geometry inverses makes every `red1`
   in `line_sums_half_g` coincide with `AspisV2`.
-/

namespace V2.NKRefine.Pin9VerifierScan
open Aeneas Aeneas.Std V2.NKRefine.Pin9VerifierArith
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

-- p_u64_eq is inherited from Pin9VerifierArith

private theorem p_u64_val : AspisV2.aspis_core.field.quintic.P_U64.val = 2147483647 := by
  unfold AspisV2.aspis_core.field.quintic.P_U64; rfl

private theorem u64_add_val_of_lt (a b : Std.U64) (h : a.val + b.val < 18446744073709551616) :
    (Std.U64.wrapping_add a b).val = a.val + b.val := by
  rw [Std.U64.wrapping_add_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

private theorem u64_mul_val_of_lt (a b : Std.U64) (h : a.val * b.val < 18446744073709551616) :
    (Std.U64.wrapping_mul a b).val = a.val * b.val := by
  rw [Std.U64.wrapping_mul_val_eq, UScalar.size_def]; exact Nat.mod_eq_of_lt h

private theorem u64_sub_val_of_le (a b : Std.U64) (h : b.val ≤ a.val) :
    (Std.U64.wrapping_sub a b).val = a.val - b.val := by
  rw [Std.U64.wrapping_sub_val_eq, UScalar.size_def]
  have ha := a.hBounds; have hb := b.hBounds
  change a.val < 18446744073709551616 at ha; change b.val < 18446744073709551616 at hb
  change (a.val + (18446744073709551616 - b.val)) % 18446744073709551616 = _
  omega

private theorem bind_vis_eq {α β : Type} (e : RustEffect.Input)
    (k : RustEffect.Output e → Result α) (f g : α → Result β) :
    (Result.vis e k >>= f) = (Result.vis e k >>= g) := by
  cases e
  simp only [Bind.bind, Aeneas.Std.bind_vis]
  congr 1; funext r; exact PEmpty.elim r

private theorem bind_div_eq {α β : Type} (f g : α → Result β) :
    (Result.div >>= f) = (Result.div >>= g) := by
  simp only [Bind.bind, Aeneas.Std.bind_div]

private theorem arr_idx_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    ∃ x, Array.index_usize a i = Result.ok x ∧ a.val[i.val]? = some x := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  exact ⟨a.val[i.val], by simp [Array.index_usize, List.getElem?_eq_getElem hlt], List.getElem?_eq_getElem hlt⟩

private theorem arr_update_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < n.val) :
    ∃ a', Array.update a i v = Result.ok a' ∧
      a'.val[i.val]? = some v ∧
      ∀ j, j ≠ i.val → a'.val[j]? = a.val[j]? := by
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  refine ⟨Array.from (a.val.set i.val v) (by rw [List.length_set, a.property]), ?_, ?_, ?_⟩
  · simp [Array.update, List.getElem?_eq_getElem hlt]
  · simp [List.getElem?_set_self hlt]
  · intro j hne; simp [List.getElem?_set_ne (Ne.symm hne)]

private theorem usize_numBits_ge32 : 32 ≤ UScalarTy.Usize.numBits := by
  cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]

private theorem usize_max_ge : 4294967295 ≤ UScalar.max .Usize := by
  rw [UScalar.max_def]
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits :=
    le_trans (by decide) (Nat.pow_le_pow_right (by decide) usize_numBits_ge32)
  omega

private theorem usize_add_ok (a b c : Usize) (hc : a.val + b.val = c.val) (hb : c.val ≤ 4294967295) :
    a + b = Result.ok c := by
  have hle : a.val + b.val ≤ UScalar.max .Usize := le_trans (by omega) usize_max_ge
  have hspec := @UScalar.add_spec .Usize a b hle
  cases h : (a + b) with
  | ret r =>
    rw [h] at hspec
    have hv : r.val = a.val + b.val := by simpa [Aeneas.Std.WP.spec_ok] using hspec
    congr 1; apply UScalar.val_eq_imp; omega
  | vis e k => rw [h] at hspec; cases e; simp at hspec
  | div => rw [h] at hspec; simp [Aeneas.Std.WP.spec_div] at hspec

private theorem usize_mul_ok (a b c : Usize) (hc : a.val * b.val = c.val) (hb : c.val ≤ 4294967295) :
    a * b = Result.ok c := by
  have hle : a.val * b.val ≤ UScalar.max .Usize := le_trans (by omega) usize_max_ge
  have hspec := @UScalar.mul_spec .Usize a b hle
  cases h : (a * b) with
  | ret r =>
    rw [h] at hspec
    have hv : r.val = a.val * b.val := by simpa [Aeneas.Std.WP.spec_ok] using hspec
    congr 1; apply UScalar.val_eq_imp; omega
  | vis e k => rw [h] at hspec; cases e; simp at hspec
  | div => rw [h] at hspec; simp [Aeneas.Std.WP.spec_div] at hspec

private theorem usize_add_val (a b : Usize) (h : a.val + b.val < 4294967296) :
    (Std.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Std.Usize.wrapping_add_val_eq, UScalar.size_def]
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits :=
    le_trans (by decide) (Nat.pow_le_pow_right (by decide) usize_numBits_ge32)
  exact Nat.mod_eq_of_lt (by omega)

private theorem usize_mul_val (a b : Usize) (h : a.val * b.val < 4294967296) :
    (Std.Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Std.Usize.wrapping_mul_val_eq, UScalar.size_def]
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits :=
    le_trans (by decide) (Nat.pow_le_pow_right (by decide) usize_numBits_ge32)
  exact Nat.mod_eq_of_lt (by omega)

private theorem field_P_val : AspisV2.aspis_core.field.P.val = 2147483647 := by
  unfold AspisV2.aspis_core.field.P; rfl

/-! ### 1. `projected_f5` & `checked_geometry_f5` canonicality -/

theorem Quintic_mul_m31_canon
    (self : AspisV2.aspis_core.field.quintic.Quintic) (rhs : AspisV2.aspis_core.field.M31) :
    ∃ q, AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 self rhs = Result.ok q ∧
      ∀ i < 5, (q.val[i]?.getD 0#u32).val < 2147483647 := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31
  rw [V2.NKRefine.CrateVerifierEq.eq_crate_m31_M31_reduce,
      V2.NKRefine.CrateVerifierEq.eq_crate_quintic_Quintic_mul_m31]
  obtain ⟨mr, hmr, _, _⟩ := SolmathFields.Correct.reduce_correct (UScalar.cast .U64 rhs)
  simp only [Aeneas.Std.lift, Bind.bind, Aeneas.Std.bind_ok, hmr]
  unfold SolmathFields.quintic.Quintic.mul_m31
  obtain ⟨a0, ha0, _⟩ := arr_idx_ok self 0#usize (by decide)
  obtain ⟨a1, ha1, _⟩ := arr_idx_ok self 1#usize (by decide)
  obtain ⟨a2, ha2, _⟩ := arr_idx_ok self 2#usize (by decide)
  obtain ⟨a3, ha3, _⟩ := arr_idx_ok self 3#usize (by decide)
  obtain ⟨a4, ha4, _⟩ := arr_idx_ok self 4#usize (by decide)
  simp only [ha0, ha1, ha2, ha3, ha4, Aeneas.Std.lift, Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨z0, hz0, _, cz0⟩ := red1_pin9_ok _; rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_red1] at hz0; rw [hz0]; simp only [Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨z1, hz1, _, cz1⟩ := red1_pin9_ok _; rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_red1] at hz1; rw [hz1]; simp only [Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨z2, hz2, _, cz2⟩ := red1_pin9_ok _; rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_red1] at hz2; rw [hz2]; simp only [Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨z3, hz3, _, cz3⟩ := red1_pin9_ok _; rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_red1] at hz3; rw [hz3]; simp only [Bind.bind, Aeneas.Std.bind_ok]
  obtain ⟨z4, hz4, _, cz4⟩ := red1_pin9_ok _; rw [V2.NKRefine.CrateVerifierEq.eq_crate_quintic_red1] at hz4; rw [hz4]; simp only [Bind.bind, Aeneas.Std.bind_ok]
  refine ⟨Array.make 5#usize [z0, z1, z2, z3, z4], rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact cz0
  | 1, _ => exact cz1
  | 2, _ => exact cz2
  | 3, _ => exact cz3
  | 4, _ => exact cz4

private theorem m31_mul_canon (a b : AspisV2.aspis_core.field.M31) :
    ∃ z, AspisV2.aspis_core.field.M31.mul a b = Result.ok z ∧ z.val < 2147483647 := by
  have hfold : ∀ (u : Std.U64),
      (Std.U64.wrapping_add (u &&& UScalar.cast .U64 AspisV2.aspis_core.field.P)
        (Std.U64.wrapping_shr u 31#u32)).val = u.val % 2147483648 + u.val / 2147483648 ∧
      (Std.U64.wrapping_add (u &&& UScalar.cast .U64 AspisV2.aspis_core.field.P)
        (Std.U64.wrapping_shr u 31#u32)).val ≤ 10737418238 := by
    intro u
    have hu := u.hBounds; change u.val < 18446744073709551616 at hu
    have hp64 : (UScalar.cast .U64 AspisV2.aspis_core.field.P).val = 2147483647 := by
      rw [U32.cast_U64_val_eq, field_P_val]
    have hand : (u &&& UScalar.cast .U64 AspisV2.aspis_core.field.P).val = u.val % 2147483648 := by
      rw [UScalar.val_and, hp64]; change u.val &&& (2 ^ 31 - 1) = u.val % 2 ^ 31
      exact Nat.and_two_pow_sub_one_eq_mod u.val 31
    have hshr : (Std.U64.wrapping_shr u 31#u32).val = u.val / 2147483648 := by
      change (u.bv.ushiftRight (31 % 64)).toNat = _
      rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have hval : (Std.U64.wrapping_add (u &&& UScalar.cast .U64 AspisV2.aspis_core.field.P)
        (Std.U64.wrapping_shr u 31#u32)).val = u.val % 2147483648 + u.val / 2147483648 := by
      rw [u64_add_val_of_lt, hand, hshr]; rw [hand, hshr]; omega
    exact ⟨hval, by omega⟩
  unfold AspisV2.aspis_core.field.M31.mul AspisV2.aspis_core.field.reduce_u64
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  set u := Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)
  set x1 := Std.U64.wrapping_add (u &&& UScalar.cast .U64 AspisV2.aspis_core.field.P) (Std.U64.wrapping_shr u 31#u32)
  set x2 := Std.U64.wrapping_add (x1 &&& UScalar.cast .U64 AspisV2.aspis_core.field.P) (Std.U64.wrapping_shr x1 31#u32)
  have hx1 : x1.val ≤ 10737418238 := (hfold u).2
  have hx2_eq : x2.val = x1.val % 2147483648 + x1.val / 2147483648 := (hfold x1).1
  have hx2 : x2.val < 2 * 2147483647 := by omega
  have hx3 : (UScalar.cast .U32 x2).val = x2.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change x2.val < 4294967296; omega)
  have hp32 : AspisV2.aspis_core.field.P.val = 2147483647 := field_P_val
  split_ifs with hge
  · refine ⟨Std.U32.wrapping_sub (UScalar.cast .U32 x2) AspisV2.aspis_core.field.P, by simp only [Aeneas.Std.bind_ok], ?_⟩
    rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def, hx3, hp32]
    have hge' : 2147483647 ≤ x2.val := by
      have : AspisV2.aspis_core.field.P.val ≤ (UScalar.cast .U32 x2).val := hge; omega
    change (x2.val + (4294967296 - 2147483647)) % 4294967296 < 2147483647
    omega
  · refine ⟨UScalar.cast .U32 x2, by simp only [Aeneas.Std.bind_ok], ?_⟩
    have hlt' : (UScalar.cast .U32 x2).val < AspisV2.aspis_core.field.P.val := lt_of_not_ge hge
    omega

/-- Predicate: every 5-tuple in `geo.inverses` has all 5 M31 entries `< P`. -/
def InversesCanon (geo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5) : Prop :=
  ∀ a ∈ geo.inverses.val, ∀ j < 5, (a.val[j]?.getD 0#u32).val < 2147483647

theorem projected_f5_eq_of_inverses_canon
    (w : Array AspisV2.aspis_core.field.quintic.Quintic 21#usize)
    (geo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5)
    (hgeo : InversesCanon geo) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5 w geo =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.projected_f5 w geo := by
  have hquarter_eq : AspisV2Pin8.aspis_r1_cost_probe.weights.QUARTER =
      AspisV2.aspis_r1_cost_probe.weights.QUARTER := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.weights.QUARTER AspisV2.aspis_r1_cost_probe.weights.QUARTER; rfl
  have hquarter_le : AspisV2.aspis_r1_cost_probe.weights.QUARTER.val ≤ 1073741823 := by
    unfold AspisV2.aspis_r1_cost_probe.weights.QUARTER; decide
  have hm31_mul_eq : AspisV2Pin8.aspis_core.field.M31.mul = AspisV2.aspis_core.field.M31.mul :=
    eq_foldpin_M31_mul
  have hbody : ∀ iter circle line,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop.body w geo iter circle line =
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop.body w geo iter circle line := by
    intro iter circle line
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop.body
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop.body
    rw [hquarter_eq, hm31_mul_eq]
    cases hn : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter with
    | vis _ _ => exact bind_vis_eq _ _ _ _
    | div => exact bind_div_eq _ _
    | ret p =>
      rcases p with ⟨o, iter1⟩
      simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
      cases o with
      | none => rfl
      | some i =>
        dsimp only
        cases ha : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array AspisV2.aspis_core.field.M31 5#usize)) geo.inverses i with
        | vis _ _ => exact bind_vis_eq _ _ _ _
        | div => exact bind_div_eq _ _
        | ret a =>
          have ha_mem : a ∈ geo.inverses.val := by
            simp only [alloc.vec.Vec.index, Slice.index_usize] at ha
            rcases hget : geo.inverses.slice[i]? with _ | x
            · rw [hget] at ha; exact absurd ha (Ne.symm Aeneas.Std.ok_not_vis)
            · rw [hget, Result.ok.injEq] at ha; subst ha
              exact List.mem_of_getElem? (show geo.inverses.val[i.val]? = some x from hget)
          obtain ⟨ix, hix, gix⟩ := arr_idx_ok a 0#usize (by decide)
          obtain ⟨iy, hiy, giy⟩ := arr_idx_ok a 1#usize (by decide)
          obtain ⟨lz, hlz, glz⟩ := arr_idx_ok a 4#usize (by decide)
          simp only [UScalar.ofNatCore_val_eq] at gix giy glz
          have cix : ix.val < 2147483647 := by have := hgeo a ha_mem 0 (by decide); rw [gix] at this; exact this
          have ciy : iy.val < 2147483647 := by have := hgeo a ha_mem 1 (by decide); rw [giy] at this; exact this
          have clz : lz.val < 2147483647 := by have := hgeo a ha_mem 4 (by decide); rw [glz] at this; exact this
          simp only [hix, hiy, hlz, Aeneas.Std.bind_ok]
          cases hq : Array.index_usize w i with
          | vis _ _ => exact bind_vis_eq _ _ _ _
          | div => exact bind_div_eq _ _
          | ret q =>
            simp only [Aeneas.Std.bind_ok]
            obtain ⟨r, hr9, cr⟩ := Quintic_mul_m31_canon q AspisV2.aspis_r1_cost_probe.weights.QUARTER
            have hr7 : AspisV2.aspis_core.field.quintic.Quintic.mul_m31 q AspisV2.aspis_r1_cost_probe.weights.QUARTER = Result.ok r := by
              rw [← Quintic_mul_m31_eq_of_rhs_lt q _ hquarter_le]; exact hr9
            obtain ⟨ixiy, hixiy, cixiy⟩ := m31_mul_canon ix iy
            simp only [hr9, hr7, hixiy, Aeneas.Std.bind_ok]
            have hmul_c : ∀ (m : AspisV2.aspis_core.field.M31), m.val < 2147483647 →
                AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 r m =
                  AspisV2.aspis_core.field.quintic.Quintic.mul_m31 r m := fun m hm =>
              Quintic_mul_m31_eq_of_lt r m hm (fun k hk =>
                Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (cr k hk)) (Nat.le_of_lt hm)) (by decide))
            rw [hmul_c iy ciy, hmul_c ix cix, hmul_c ixiy cixiy, hmul_c lz clz]
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.projected_f5
  dsimp only
  have hloop_inst : ∀ iter c l,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop iter w geo c l =
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop iter w geo c l := by
    intro iter c l
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.projected_f5_loop
    congr 1; funext ⟨it, ci, li⟩; exact hbody it ci li
  have hq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES = AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES := by
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES; rfl
  have hz : AspisV2Pin8.aspis_core.field.quintic.Quintic.ZERO = AspisV2.aspis_core.field.quintic.Quintic.ZERO :=
    V2.NKRefine.CrateFieldBridge.eq_vercrate_Quintic_ZERO
  rw [hq, hz, hloop_inst]

private theorem checked_geometry_closure3_canon (d : AspisV2.aspis_core.field.M31) (s : Slice U8)
    (v : AspisV2.aspis_core.field.M31)
    (h : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call
      () (d, s) = Result.ok (core.result.Result.Ok v)) :
    v.val < 2147483647 := by
  unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call at h
  simp only [Aeneas.Std.uncurry] at h
  cases htf : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s with
  | vis _ _ => rw [htf] at h; simp only [Aeneas.Std.bind_vis] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
  | div => rw [htf] at h; simp only [Aeneas.Std.bind_div] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_div)
  | ret r =>
    rw [htf] at h; simp only [Aeneas.Std.bind_ok] at h
    cases r with
    | Err _ =>
      simp only [core.result.Result.map_err,
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        Bind.bind, Aeneas.Std.bind_ok, Result.ok.injEq] at h
      cases h
    | Ok arr =>
      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
      split_ifs at h with hge
      · simp only [Result.ok.injEq] at h; cases h
      · have hlt : (core.num.U32.from_le_bytes arr).val < 2147483647 := by
          rw [← field_P_val]; exact lt_of_not_ge hge
        cases hm : AspisV2.aspis_core.field.M31.mul (core.num.U32.from_le_bytes arr) d with
        | vis _ _ => rw [hm] at h; simp only [Aeneas.Std.bind_vis] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
        | div => rw [hm] at h; simp only [Aeneas.Std.bind_div] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_div)
        | ret m =>
          rw [hm] at h; simp only [Aeneas.Std.bind_ok] at h
          cases hne : core.cmp.PartialEq.ne.trait_default AspisV2.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m AspisV2.aspis_core.field.M31.ONE with
          | vis _ _ => rw [hne] at h; simp only [Aeneas.Std.bind_vis] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
          | div => rw [hne] at h; simp only [Aeneas.Std.bind_div] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_div)
          | ret b =>
            rw [hne] at h; simp only [Aeneas.Std.bind_ok] at h
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
              cases h; exact hlt
            · simp only [↓reduceIte, Result.ok.injEq] at h; cases h

theorem checked_geometry_f5_inverses_canon
    (queries : Array Std.U32 21#usize) (hints : Slice U8)
    (geo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5)
    (h : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5 queries hints =
      Result.ok (core.result.Result.Ok geo)) :
    InversesCanon geo := by
  have hpeel : ∀ {α β : Type} (m : Result α) (f : α → Result β) (b : β),
      (m >>= f) = Result.ok b → ∃ a, m = Result.ok a ∧ f a = Result.ok b := by
    intro α β m f b hmf
    cases hm : m with
    | vis _ _ => rw [hm] at hmf; simp only [Bind.bind, Aeneas.Std.bind_vis] at hmf; exact absurd hmf (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hm] at hmf; simp only [Bind.bind, Aeneas.Std.bind_div] at hmf; exact absurd hmf (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hm] at hmf; simp only [Bind.bind, Aeneas.Std.bind_ok] at hmf; exact ⟨a, rfl, hmf⟩
  have hbrk : ∀ (r : core.result.Result Never AspisV2.aspis_r1_cost_probe.verifier.Error),
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5
        (core.convert.FromSame AspisV2.aspis_r1_cost_probe.verifier.Error) r >>= Result.ok) =
        Result.ok (core.result.Result.Ok geo) → False := by
    intro r h
    cases r with
    | Ok x => exact x.casesOn
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        Bind.bind, Aeneas.Std.bind_ok, Result.ok.injEq] at h
      cases h
  have hloop : ∀ (chunks : List (Slice U8)) (rem : Slice U8) (cnt : Usize)
      (invs : alloc.vec.Vec (Array AspisV2.aspis_core.field.M31 5#usize))
      (lz : alloc.vec.Vec AspisV2.aspis_core.field.M31),
      (∀ a ∈ invs.val, ∀ j < 5, (a.val[j]?.getD 0#u32).val < 2147483647) →
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop
        { iter := { chunks, remainder := rem }, count := cnt } queries invs lz =
        Result.ok (core.result.Result.Ok geo) →
      InversesCanon geo := by
    intro chunks
    induction chunks with
    | nil =>
      intro rem cnt invs lz hinv hr
      unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop at hr
      rw [loop] at hr; dsimp only at hr
      conv at hr => lhs; arg 1; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop.body
      have hnext0 : core.iter.adapters.enumerate.IteratorEnumerate.next
          (core.iter.traits.iterator.IteratorChunksExact U8)
          { iter := { chunks := [], remainder := rem }, count := cnt } =
          Result.ok (none, { iter := { chunks := [], remainder := rem }, count := cnt }) := by
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.iter.traits.iterator.IteratorChunksExact,
          core.slice.iter.IteratorChunksExact.next]
      rw [hnext0] at hr
      simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_ok, Result.ok.injEq] at hr
      cases hr; exact hinv
    | cons chunk rest ih =>
      intro rem cnt invs lz hinv hr
      unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop at hr
      rw [loop] at hr; dsimp only at hr
      conv at hr => lhs; arg 1; unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5_loop.body
      have hnext1 : core.iter.adapters.enumerate.IteratorEnumerate.next
          (core.iter.traits.iterator.IteratorChunksExact U8)
          { iter := { chunks := chunk :: rest, remainder := rem }, count := cnt } =
          (do
            let i ← cnt + 1#usize
            Result.ok (some (cnt, chunk), { iter := { chunks := rest, remainder := rem }, count := i })) := by
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.iter.traits.iterator.IteratorChunksExact,
          core.slice.iter.IteratorChunksExact.next]
      rw [hnext1] at hr
      simp only [Aeneas.Std.bind_assoc] at hr
      obtain ⟨cnt1, _, hr⟩ := hpeel _ _ _ hr
      simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_assoc] at hr
      obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
      obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
      obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
      obtain ⟨cf0, _, hr⟩ := hpeel _ _ _ hr
      cases cf0 with
      | Break residual => simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok] at hr; exact False.elim (hbrk residual hr)
      | Continue _ =>
        simp only [Aeneas.Std.bind_assoc] at hr
        obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
        obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
        obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
        obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
        obtain ⟨cf1, _, hr⟩ := hpeel _ _ _ hr
        cases cf1 with
        | Break residual => simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok] at hr; exact False.elim (hbrk residual hr)
        | Continue _ =>
          simp only [Aeneas.Std.bind_assoc] at hr
          obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
          obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
          obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
          obtain ⟨cf2, _, hr⟩ := hpeel _ _ _ hr
          cases cf2 with
          | Break residual => simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok] at hr; exact False.elim (hbrk residual hr)
          | Continue _ =>
            simp only [Aeneas.Std.bind_assoc] at hr
            obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
            obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
            obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
            obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
            obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
            obtain ⟨r6, hr6, hr⟩ := hpeel _ _ _ hr
            obtain ⟨cf3, hcf3, hr⟩ := hpeel _ _ _ hr
            cases cf3 with
            | Break residual => simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok] at hr; exact False.elim (hbrk residual hr)
            | Continue val3 =>
              simp only [Aeneas.Std.bind_assoc] at hr
              have c3 : val3.val < 2147483647 := by
                cases r6 with
                | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3
                | Ok v => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf3; subst hcf3; exact checked_geometry_closure3_canon _ _ v hr6
              obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
              obtain ⟨r7, hr7, hr⟩ := hpeel _ _ _ hr
              obtain ⟨cf4, hcf4, hr⟩ := hpeel _ _ _ hr
              cases cf4 with
              | Break residual => simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok] at hr; exact False.elim (hbrk residual hr)
              | Continue val4 =>
                simp only [Aeneas.Std.bind_assoc] at hr
                have c4 : val4.val < 2147483647 := by
                  cases r7 with
                  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf4
                  | Ok v => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf4; subst hcf4; exact checked_geometry_closure3_canon _ _ v hr7
                obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
                obtain ⟨r8, hr8, hr⟩ := hpeel _ _ _ hr
                obtain ⟨cf5, hcf5, hr⟩ := hpeel _ _ _ hr
                cases cf5 with
                | Break residual => simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok] at hr; exact False.elim (hbrk residual hr)
                | Continue val5 =>
                  simp only [Aeneas.Std.bind_assoc] at hr
                  have c5 : val5.val < 2147483647 := by
                    cases r8 with
                    | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf5
                    | Ok v => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf5; subst hcf5; exact checked_geometry_closure3_canon _ _ v hr8
                  obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
                  obtain ⟨r9, hr9, hr⟩ := hpeel _ _ _ hr
                  obtain ⟨cf6, hcf6, hr⟩ := hpeel _ _ _ hr
                  cases cf6 with
                  | Break residual => simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok] at hr; exact False.elim (hbrk residual hr)
                  | Continue val6 =>
                    simp only [Aeneas.Std.bind_assoc] at hr
                    have c6 : val6.val < 2147483647 := by
                      cases r9 with
                      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf6
                      | Ok v => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf6; subst hcf6; exact checked_geometry_closure3_canon _ _ v hr9
                    obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
                    obtain ⟨r10, hr10, hr⟩ := hpeel _ _ _ hr
                    obtain ⟨cf7, hcf7, hr⟩ := hpeel _ _ _ hr
                    cases cf7 with
                    | Break residual => simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok] at hr; exact False.elim (hbrk residual hr)
                    | Continue val7 =>
                      simp only [Aeneas.Std.bind_assoc] at hr
                      have c7 : val7.val < 2147483647 := by
                        cases r10 with
                        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf7
                        | Ok v => simp [core.result.Result.Insts.CoreOpsTry.branch] at hcf7; subst hcf7; exact checked_geometry_closure3_canon _ _ v hr10
                      obtain ⟨invs1, hinvs1, hr⟩ := hpeel _ _ _ hr
                      obtain ⟨lz1, _, hr⟩ := hpeel _ _ _ hr
                      simp only [Aeneas.Std.bind_ok] at hr
                      have hinv1 : ∀ a ∈ invs1.val, ∀ j < 5, (a.val[j]?.getD 0#u32).val < 2147483647 := by
                        simp only [alloc.vec.Vec.push] at hinvs1
                        split at hinvs1
                        · rw [Result.ok.injEq] at hinvs1; subst hinvs1
                          intro a ha j hj
                          rw [alloc.vec.Vec.from_val, List.concat_eq_append, List.mem_append, List.mem_singleton] at ha
                          rcases ha with ha | ha
                          · exact hinv a ha j hj
                          · subst ha
                            match j, hj with
                            | 0, _ => exact c3
                            | 1, _ => exact c4
                            | 2, _ => exact c5
                            | 3, _ => exact c6
                            | 4, _ => exact c7
                        · exact absurd hinvs1 (Ne.symm Aeneas.Std.ok_not_vis)
                      exact ih rem cnt1 invs1 lz1 hinv1 hr
  unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.checked_geometry_f5 at h
  have hgb : AspisV2.aspis_r1_cost_probe.f5w24_format.GEOMETRY_BYTES = Result.ok 420#usize := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.GEOMETRY_BYTES
      AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES
    exact usize_mul_ok 21#usize 20#usize 420#usize (by decide) (by decide)
  rw [hgb] at h; simp only [Aeneas.Std.bind_ok] at h
  split_ifs at h with hne
  · simp only [Result.ok.injEq] at h; cases h
  · obtain ⟨ce, _, h⟩ := hpeel _ _ _ h
    obtain ⟨iter, _, h⟩ := hpeel _ _ _ h
    rcases iter with ⟨⟨chunks, rem⟩, cnt⟩
    exact hloop chunks rem cnt _ _ (fun a ha => by simp [alloc.vec.Vec.with_capacity] at ha) h

/-! ### 2. `line_sums_half_g` & `canonical_scan_f5` -/

/-- Predicate: every 4-byte little-endian word in each of the 21 folded-leaf slices (`160` bytes at offset `i * 928 + 736`) is `< P`. -/
def FoldedLeavesCanon (openings : Slice U8) : Prop :=
  ∀ (i : Usize), i.val < 21 →
    ∀ (s1 : Slice U8),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
        { start := Std.Usize.wrapping_add (Std.Usize.wrapping_mul i 928#usize) 736#usize,
          «end» := Std.Usize.wrapping_add (Std.Usize.wrapping_add (Std.Usize.wrapping_mul i 928#usize) 736#usize) 160#usize } = Result.ok s1 →
      ∀ (k : Usize) (v : AspisV2.aspis_core.field.quintic.Quintic),
        AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f s1 k = Result.ok v →
        ∀ l < 5, (v.val[l]?.getD 0#u32).val < 2147483647

theorem line_sums_half_g_loop0_loop0_eq_of_canon
    (lxu lyu : Std.U64) (hlx : lxu.val < 2147483647) (hly : lyu.val < 2147483647)
    (v0 v1 v2 v3 : AspisV2.aspis_core.field.quintic.Quintic)
    (hv0 : ∀ l < 5, (v0.val[l]?.getD 0#u32).val < 2147483647)
    (hv1 : ∀ l < 5, (v1.val[l]?.getD 0#u32).val < 2147483647)
    (hv2 : ∀ l < 5, (v2.val[l]?.getD 0#u32).val < 2147483647)
    (hv3 : ∀ l < 5, (v3.val[l]?.getD 0#u32).val < 2147483647)
    (o0 o1 o2 o3 : Array Std.U32 5#usize) (l : Usize) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0 v0 v1 v2 v3 lxu lyu o0 o1 o2 o3 l =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0 v0 v1 v2 v3 lxu lyu o0 o1 o2 o3 l := by
  have hbody_eq : ∀ o0' o1' o2' o3' ll,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body lxu lyu v0 v1 v2 v3 o0' o1' o2' o3' ll =
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body lxu lyu v0 v1 v2 v3 o0' o1' o2' o3' ll := by
    intro o0' o1' o2' o3' ll
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body
    rw [p_u64_eq]
    split_ifs with hlt
    · obtain ⟨x0, hx0, gx0⟩ := arr_idx_ok v0 ll hlt
      obtain ⟨x1, hx1, gx1⟩ := arr_idx_ok v1 ll hlt
      obtain ⟨x2, hx2, gx2⟩ := arr_idx_ok v2 ll hlt
      obtain ⟨x3, hx3, gx3⟩ := arr_idx_ok v3 ll hlt
      have c0 : x0.val < 2147483647 := by have := hv0 ll.val hlt; rw [gx0] at this; exact this
      have c1 : x1.val < 2147483647 := by have := hv1 ll.val hlt; rw [gx1] at this; exact this
      have c2 : x2.val < 2147483647 := by have := hv2 ll.val hlt; rw [gx2] at this; exact this
      have c3 : x3.val < 2147483647 := by have := hv3 ll.val hlt; rw [gx3] at this; exact this
      simp only [hx0, hx1, hx2, hx3, Aeneas.Std.lift, Aeneas.Std.bind_ok]
      set a0 := UScalar.cast .U64 x0; set a1 := UScalar.cast .U64 x1
      set a2 := UScalar.cast .U64 x2; set a3 := UScalar.cast .U64 x3
      have ha0 : a0.val < 2147483647 := by rw [show a0.val = x0.val from U32.cast_U64_val_eq x0]; exact c0
      have ha1 : a1.val < 2147483647 := by rw [show a1.val = x1.val from U32.cast_U64_val_eq x1]; exact c1
      have ha2 : a2.val < 2147483647 := by rw [show a2.val = x2.val from U32.cast_U64_val_eq x2]; exact c2
      have ha3 : a3.val < 2147483647 := by rw [show a3.val = x3.val from U32.cast_U64_val_eq x3]; exact c3
      set u := Std.U64.wrapping_add a0 a1
      set t := Std.U64.wrapping_add a2 a3
      have hu : u.val = a0.val + a1.val := u64_add_val_of_lt a0 a1 (by omega)
      have ht : t.val = a2.val + a3.val := u64_add_val_of_lt a2 a3 (by omega)
      have hi6 : (Std.U64.wrapping_mul (Std.U64.wrapping_sub (Std.U64.wrapping_add a0 AspisV2.aspis_core.field.quintic.P_U64) a1) lxu).val < 2 * 2147483647 * 2147483647 := by
        have h1 : (Std.U64.wrapping_add a0 AspisV2.aspis_core.field.quintic.P_U64).val = a0.val + 2147483647 := by
          rw [u64_add_val_of_lt, p_u64_val]; rw [p_u64_val]; omega
        have h2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add a0 AspisV2.aspis_core.field.quintic.P_U64) a1).val = a0.val + 2147483647 - a1.val := by
          rw [u64_sub_val_of_le, h1]; omega
        rw [u64_mul_val_of_lt, h2]
        · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (show a0.val + 2147483647 - a1.val ≤ 2 * 2147483647 - 1 by omega) (Nat.le_of_lt hlx)) (by decide)
        · rw [h2]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (show a0.val + 2147483647 - a1.val ≤ 2 * 2147483647 - 1 by omega) (Nat.le_of_lt hlx)) (by decide)
      have hi9 : (Std.U64.wrapping_mul (Std.U64.wrapping_sub (Std.U64.wrapping_add a3 AspisV2.aspis_core.field.quintic.P_U64) a2) lyu).val < 2 * 2147483647 * 2147483647 := by
        have h1 : (Std.U64.wrapping_add a3 AspisV2.aspis_core.field.quintic.P_U64).val = a3.val + 2147483647 := by
          rw [u64_add_val_of_lt, p_u64_val]; rw [p_u64_val]; omega
        have h2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add a3 AspisV2.aspis_core.field.quintic.P_U64) a2).val = a3.val + 2147483647 - a2.val := by
          rw [u64_sub_val_of_le, h1]; omega
        rw [u64_mul_val_of_lt, h2]
        · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (show a3.val + 2147483647 - a2.val ≤ 2 * 2147483647 - 1 by omega) (Nat.le_of_lt hly)) (by decide)
        · rw [h2]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (show a3.val + 2147483647 - a2.val ≤ 2 * 2147483647 - 1 by omega) (Nat.le_of_lt hly)) (by decide)
      obtain ⟨fan, fao, hfan, hfao, _, hfan_lt, _, _, hfa_mod⟩ := fold_m31_foldpin_le_old _
      rw [hfan, hfao]; simp only [Aeneas.Std.bind_ok]
      obtain ⟨fbn, fbo, hfbn, hfbo, _, hfbn_lt, _, _, hfb_mod⟩ := fold_m31_foldpin_le_old _
      rw [hfbn, hfbo]; simp only [Aeneas.Std.bind_ok]
      have hfao_val : fao.val = (Std.U64.wrapping_mul (Std.U64.wrapping_sub (Std.U64.wrapping_add a0 AspisV2.aspis_core.field.quintic.P_U64) a1) lxu).val % 2147483648 +
          (Std.U64.wrapping_mul (Std.U64.wrapping_sub (Std.U64.wrapping_add a0 AspisV2.aspis_core.field.quintic.P_U64) a1) lxu).val / 2147483648 := by
        obtain ⟨y, hy, hyv, _⟩ := fold_m31_ok (Std.U64.wrapping_mul (Std.U64.wrapping_sub (Std.U64.wrapping_add a0 AspisV2.aspis_core.field.quintic.P_U64) a1) lxu)
        rw [hy, Result.ok.injEq] at hfao; subst hfao; exact hyv
      have hfbo_val : fbo.val = (Std.U64.wrapping_mul (Std.U64.wrapping_sub (Std.U64.wrapping_add a3 AspisV2.aspis_core.field.quintic.P_U64) a2) lyu).val % 2147483648 +
          (Std.U64.wrapping_mul (Std.U64.wrapping_sub (Std.U64.wrapping_add a3 AspisV2.aspis_core.field.quintic.P_U64) a2) lyu).val / 2147483648 := by
        obtain ⟨y, hy, hyv, _⟩ := fold_m31_ok (Std.U64.wrapping_mul (Std.U64.wrapping_sub (Std.U64.wrapping_add a3 AspisV2.aspis_core.field.quintic.P_U64) a2) lyu)
        rw [hy, Result.ok.injEq] at hfbo; subst hfbo; exact hyv
      have hfa_lt : fao.val < 4 * 2147483647 := by omega
      have hfb_lt : fbo.val < 4 * 2147483647 := by omega
      have h2p : (Std.U64.wrapping_mul 2#u64 AspisV2.aspis_core.field.quintic.P_U64).val = 2 * 2147483647 := by
        rw [u64_mul_val_of_lt, p_u64_val]; rfl; rw [p_u64_val]; decide
      have h4p : (Std.U64.wrapping_mul 4#u64 AspisV2.aspis_core.field.quintic.P_U64).val = 4 * 2147483647 := by
        rw [u64_mul_val_of_lt, p_u64_val]; rfl; rw [p_u64_val]; decide
      have hab_n : (Std.U64.wrapping_add fan fbn).val = fan.val + fbn.val := u64_add_val_of_lt fan fbn (by omega)
      have hab_o : (Std.U64.wrapping_add fao fbo).val = fao.val + fbo.val := u64_add_val_of_lt fao fbo (by omega)
      have hsub_n : (Std.U64.wrapping_sub (Std.U64.wrapping_add fan (Std.U64.wrapping_mul 4#u64 AspisV2.aspis_core.field.quintic.P_U64)) fbn).val =
          fan.val + 4 * 2147483647 - fbn.val := by
        have h1 : (Std.U64.wrapping_add fan (Std.U64.wrapping_mul 4#u64 AspisV2.aspis_core.field.quintic.P_U64)).val = fan.val + 4 * 2147483647 := by
          rw [u64_add_val_of_lt, h4p]; rw [h4p]; omega
        rw [u64_sub_val_of_le, h1]; omega
      have hsub_o : (Std.U64.wrapping_sub (Std.U64.wrapping_add fao (Std.U64.wrapping_mul 4#u64 AspisV2.aspis_core.field.quintic.P_U64)) fbo).val =
          fao.val + 4 * 2147483647 - fbo.val := by
        have h1 : (Std.U64.wrapping_add fao (Std.U64.wrapping_mul 4#u64 AspisV2.aspis_core.field.quintic.P_U64)).val = fao.val + 4 * 2147483647 := by
          rw [u64_add_val_of_lt, h4p]; rw [h4p]; omega
        rw [u64_sub_val_of_le, h1]; omega
      rw [red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
          red1_eq_of_mod_lt (Std.U64.wrapping_add fan fbn) (Std.U64.wrapping_add fao fbo)
            (by rw [hab_o]; omega) (by rw [hab_n, hab_o]; exact add_mod_congr hfa_mod hfb_mod),
          red1_eq_of_lt _ (by
            have h1 : (Std.U64.wrapping_add u (Std.U64.wrapping_mul 2#u64 AspisV2.aspis_core.field.quintic.P_U64)).val = u.val + 2 * 2147483647 := by
              rw [u64_add_val_of_lt, h2p]; rw [h2p]; omega
            rw [u64_sub_val_of_le, h1] <;> omega),
          red1_eq_of_mod_lt
            (Std.U64.wrapping_sub (Std.U64.wrapping_add fan (Std.U64.wrapping_mul 4#u64 AspisV2.aspis_core.field.quintic.P_U64)) fbn)
            (Std.U64.wrapping_sub (Std.U64.wrapping_add fao (Std.U64.wrapping_mul 4#u64 AspisV2.aspis_core.field.quintic.P_U64)) fbo)
            (by rw [hsub_o]; omega)
            (by rw [hsub_n, hsub_o]; exact sub_mod_congr (by decide) (by omega) (by omega) (add_mod_congr hfa_mod rfl) hfb_mod)]
    · rfl
  have hrec : ∀ (steps : ℕ) (o0' o1' o2' o3' : Array Std.U32 5#usize) (ll : Usize),
      5 - ll.val = steps →
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0 v0 v1 v2 v3 lxu lyu o0' o1' o2' o3' ll =
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0 v0 v1 v2 v3 lxu lyu o0' o1' o2' o3' ll := by
    intro steps
    induction steps with
    | zero =>
      intro o0' o1' o2' o3' ll hll
      have hge : ¬ ll < 5#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0
      rw [loop, loop]
      simp only [AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body,
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body,
        hge, ↓reduceIte, Aeneas.Std.bind_ok]
    | succ steps ih =>
      intro o0' o1' o2' o3' ll hll
      have hll5 : ll.val < 5 := by omega
      have hlt : ll < 5#usize := hll5
      have hll1 : (Std.Usize.wrapping_add ll 1#usize).val = ll.val + 1 := usize_add_val ll 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      have hok : ∃ r0 r1 r2 r3,
          AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body lxu lyu v0 v1 v2 v3 o0' o1' o2' o3' ll =
            Result.ok (ControlFlow.cont (v0, v1, v2, v3, r0, r1, r2, r3, Std.Usize.wrapping_add ll 1#usize)) := by
        rw [← hbody_eq]
        unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0.body
        obtain ⟨x0, hx0, _⟩ := arr_idx_ok v0 ll hll5; obtain ⟨x1, hx1, _⟩ := arr_idx_ok v1 ll hll5
        obtain ⟨x2, hx2, _⟩ := arr_idx_ok v2 ll hll5; obtain ⟨x3, hx3, _⟩ := arr_idx_ok v3 ll hll5
        simp only [hlt, ↓reduceIte, hx0, hx1, hx2, hx3, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        obtain ⟨_, hfa, _, _⟩ := fold_m31_foldpin_ok _; rw [hfa]; simp only [Aeneas.Std.bind_ok]
        obtain ⟨_, hfb, _, _⟩ := fold_m31_foldpin_ok _; rw [hfb]; simp only [Aeneas.Std.bind_ok]
        obtain ⟨_, hr0, _, _⟩ := red1_pin9_ok _; rw [hr0]; simp only [Aeneas.Std.bind_ok]
        obtain ⟨r0, hu0, _, _⟩ := arr_update_ok o0' ll _ hll5; rw [hu0]; simp only [Aeneas.Std.bind_ok]
        obtain ⟨_, hr1, _, _⟩ := red1_pin9_ok _; rw [hr1]; simp only [Aeneas.Std.bind_ok]
        obtain ⟨r1, hu1, _, _⟩ := arr_update_ok o1' ll _ hll5; rw [hu1]; simp only [Aeneas.Std.bind_ok]
        obtain ⟨_, hr2, _, _⟩ := red1_pin9_ok _; rw [hr2]; simp only [Aeneas.Std.bind_ok]
        obtain ⟨r2, hu2, _, _⟩ := arr_update_ok o2' ll _ hll5; rw [hu2]; simp only [Aeneas.Std.bind_ok]
        obtain ⟨_, hr3, _, _⟩ := red1_pin9_ok _; rw [hr3]; simp only [Aeneas.Std.bind_ok]
        obtain ⟨r3, hu3, _, _⟩ := arr_update_ok o3' ll _ hll5; rw [hu3]; simp only [Aeneas.Std.bind_ok]
        exact ⟨r0, r1, r2, r3, rfl⟩
      obtain ⟨r0, r1, r2, r3, hstep⟩ := hok
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0_loop0
      rw [loop, loop]; dsimp only
      rw [hbody_eq, hstep, Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
      exact ih r0 r1 r2 r3 (Std.Usize.wrapping_add ll 1#usize) (by omega)
  exact hrec (5 - l.val) o0 o1 o2 o3 l rfl

private theorem format_consts_val :
    AspisV2.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES = Result.ok 512#usize ∧
    AspisV2.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES = Result.ok 160#usize ∧
    AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES = Result.ok 160#usize ∧
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g.FOLDED_OFF = Result.ok 736#usize ∧
    AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES = Result.ok 928#usize := by
  have hc1p : AspisV2.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES = Result.ok 128#usize := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES
      AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES
    rw [usize_mul_ok 27#usize 4#usize 108#usize (by decide) (by decide), Aeneas.Std.bind_ok]
    exact usize_add_ok 108#usize 20#usize 128#usize (by decide) (by decide)
  have hc1 : AspisV2.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES = Result.ok 512#usize := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES
    rw [hc1p, Aeneas.Std.bind_ok]
    exact usize_mul_ok 4#usize 128#usize 512#usize (by decide) (by decide)
  have hc2p : AspisV2.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES = Result.ok 40#usize := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES
    exact usize_mul_ok 2#usize 20#usize 40#usize (by decide) (by decide)
  have hc2 : AspisV2.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES = Result.ok 160#usize := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES
    rw [hc2p, Aeneas.Std.bind_ok]
    exact usize_mul_ok 4#usize 40#usize 160#usize (by decide) (by decide)
  have hfl : AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES = Result.ok 160#usize := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.G_BYTES
    exact usize_mul_ok 4#usize 40#usize 160#usize (by decide) (by decide)
  have hfo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g.FOLDED_OFF = Result.ok 736#usize := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g.FOLDED_OFF
    rw [hc1, hc2]; simp only [Aeneas.Std.bind_ok]
    rw [usize_add_ok 512#usize 160#usize 672#usize (by decide) (by decide), Aeneas.Std.bind_ok]
    exact usize_add_ok 672#usize 64#usize 736#usize (by decide) (by decide)
  have hob : AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES = Result.ok 928#usize := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES
    rw [hc1, hc2, hfl]; simp only [Aeneas.Std.bind_ok]
    rw [usize_add_ok 512#usize 160#usize 672#usize (by decide) (by decide), Aeneas.Std.bind_ok]
    rw [usize_add_ok 672#usize 32#usize 704#usize (by decide) (by decide), Aeneas.Std.bind_ok]
    rw [usize_add_ok 704#usize 32#usize 736#usize (by decide) (by decide), Aeneas.Std.bind_ok]
    rw [usize_add_ok 736#usize 160#usize 896#usize (by decide) (by decide), Aeneas.Std.bind_ok]
    exact usize_add_ok 896#usize 32#usize 928#usize (by decide) (by decide)
  exact ⟨hc1, hc2, hfl, hfo, hob⟩

theorem line_sums_half_g_loop0_eq_of_canon
    (openings : Slice U8) (queries : Array Std.U32 21#usize)
    (geo : AspisV2.aspis_r1_cost_probe.f5w24_one_tx.QueryGeometryF5) (half_idx : Usize)
    (hopen : FoldedLeavesCanon openings) (hgeo : InversesCanon geo)
    (terms : Array (Array AspisV2.aspis_core.field.quintic.Quintic 21#usize) 5#usize) (i : Usize) :
    AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0 openings queries geo half_idx terms i =
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0 openings queries geo half_idx terms i := by
  have hbody : ∀ t ii,
      AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0.body openings queries geo half_idx t ii =
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0.body openings queries geo half_idx t ii := by
    intro t ii
    unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0.body
      AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0.body
    have hq_eq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES = AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES := by
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.QUERIES AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES; rfl
    have hob_eq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES = AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES := by
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.OPENING_BYTES
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.BASE_COLS AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.F_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.G_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.G_BYTES; rfl
    have hfo_eq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g.FOLDED_OFF =
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g.FOLDED_OFF := by
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g.FOLDED_OFF
        AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g.FOLDED_OFF
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C1_LEAF_BYTES
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C2_LEAF_BYTES
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C1_POINT_BYTES
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.C2_POINT_BYTES
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.BASE_COLS AspisV2.aspis_r1_cost_probe.f5w24_format.BASE_COLS
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.F_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.F_BYTES; rfl
    have hfl_eq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES =
        AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES := by
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES
        AspisV2.aspis_r1_cost_probe.f5w24_format.FOLDED_LEAF_BYTES
        AspisV2Pin8.aspis_r1_cost_probe.f5w24_format.G_BYTES AspisV2.aspis_r1_cost_probe.f5w24_format.G_BYTES; rfl
    have hff_eq : AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.field_f = AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f := by
      unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_weights.field_f AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f; rfl
    obtain ⟨_, _, hfl_val, hfo_val, hob_val⟩ := format_consts_val
    rw [hq_eq, hob_eq, hob_val, hfo_eq, hfo_val, hfl_eq, hfl_val, hff_eq]
    split_ifs with hlt
    · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      cases hs1 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
          { start := Std.Usize.wrapping_add (Std.Usize.wrapping_mul ii 928#usize) 736#usize,
            «end» := Std.Usize.wrapping_add (Std.Usize.wrapping_add (Std.Usize.wrapping_mul ii 928#usize) 736#usize) 160#usize } with
      | vis _ _ => exact bind_vis_eq _ _ _ _
      | div => exact bind_div_eq _ _
      | ret s1 =>
        simp only [Aeneas.Std.bind_ok]
        cases hv0 : AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f s1 half_idx with
        | vis _ _ => exact bind_vis_eq _ _ _ _
        | div => exact bind_div_eq _ _
        | ret v0 =>
          simp only [Aeneas.Std.bind_ok]
          cases hv1 : AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f s1 (Std.Usize.wrapping_add 2#usize half_idx) with
          | vis _ _ => exact bind_vis_eq _ _ _ _
          | div => exact bind_div_eq _ _
          | ret v1 =>
            simp only [Aeneas.Std.bind_ok]
            cases hv2 : AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f s1 (Std.Usize.wrapping_add 4#usize half_idx) with
            | vis _ _ => exact bind_vis_eq _ _ _ _
            | div => exact bind_div_eq _ _
            | ret v2 =>
              simp only [Aeneas.Std.bind_ok]
              cases hv3 : AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f s1 (Std.Usize.wrapping_add 6#usize half_idx) with
              | vis _ _ => exact bind_vis_eq _ _ _ _
              | div => exact bind_div_eq _ _
              | ret v3 =>
                simp only [Aeneas.Std.bind_ok]
                cases ha : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array AspisV2.aspis_core.field.M31 5#usize)) geo.inverses ii with
                | vis _ _ => exact bind_vis_eq _ _ _ _
                | div => exact bind_div_eq _ _
                | ret a =>
                  have ha_mem : a ∈ geo.inverses.val := by
                    simp only [alloc.vec.Vec.index, Slice.index_usize] at ha
                    rcases hget : geo.inverses.slice[ii]? with _ | x
                    · rw [hget] at ha; exact absurd ha (Ne.symm Aeneas.Std.ok_not_vis)
                    · rw [hget, Result.ok.injEq] at ha; subst ha
                      exact List.mem_of_getElem? (show geo.inverses.val[ii.val]? = some x from hget)
                  obtain ⟨lx, hlx, glx⟩ := arr_idx_ok a 2#usize (by decide)
                  obtain ⟨ly, hly, gly⟩ := arr_idx_ok a 3#usize (by decide)
                  simp only [UScalar.ofNatCore_val_eq] at glx gly
                  have clx : (UScalar.cast .U64 lx).val < 2147483647 := by
                    rw [U32.cast_U64_val_eq]; have := hgeo a ha_mem 2 (by decide); rw [glx] at this; exact this
                  have cly : (UScalar.cast .U64 ly).val < 2147483647 := by
                    rw [U32.cast_U64_val_eq]; have := hgeo a ha_mem 3 (by decide); rw [gly] at this; exact this
                  have hlt21 : ii.val < 21 := by
                    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES at hlt; exact hlt
                  have cv0 := hopen ii hlt21 s1 hs1 half_idx v0 hv0
                  have cv1 := hopen ii hlt21 s1 hs1 (Std.Usize.wrapping_add 2#usize half_idx) v1 hv1
                  have cv2 := hopen ii hlt21 s1 hs1 (Std.Usize.wrapping_add 4#usize half_idx) v2 hv2
                  have cv3 := hopen ii hlt21 s1 hs1 (Std.Usize.wrapping_add 6#usize half_idx) v3 hv3
                  simp only [hlx, hly, Aeneas.Std.bind_ok]
                  rw [line_sums_half_g_loop0_loop0_eq_of_canon _ _ clx cly v0 v1 v2 v3 cv0 cv1 cv2 cv3]
                  rfl
    · rfl
  unfold AspisV2Pin8.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0
    AspisV2.aspis_r1_cost_probe.f5w24_one_tx.line_sums_half_g_loop0
  congr 1; funext ⟨t, ii⟩; exact hbody t ii

private theorem u64_canon_word_pair (b0 b1 b2 b3 b4 b5 b6 b7 : U8)
    (h : ((core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7]) |||
           core.num.U64.wrapping_add (core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])) 4294967297#u64) &&&
          9223372039002259456#u64) = 0#u64) :
    (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val < 2147483647 ∧
    (core.num.U32.from_le_bytes (Array.make 4#usize [b4, b5, b6, b7])).val < 2147483647 := by
  set w := core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])
  set lo32 := core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])
  set hi32 := core.num.U32.from_le_bytes (Array.make 4#usize [b4, b5, b6, b7])
  have hw_bv : w.bv = hi32.bv ++ lo32.bv := by
    apply BitVec.eq_of_getElem_eq
    intro j hj
    have h1 : w.bv[j]'hj = (BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv])[j]! := by
      have h' : w.bv = BitVec.cast rfl (BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv, b4.bv, b5.bv, b6.bv, b7.bv]) := rfl
      rw [h', BitVec.getElem_cast, getElem!_pos (h := by change j < 8 * 8; omega)]
    rw [h1, BitVec.fromLEBytes_getElem!, BitVec.getElem_append]
    split_ifs with hlt
    · have h2 : lo32.bv[j]'hlt = (BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv])[j]! := by
        have h' : lo32.bv = BitVec.cast rfl (BitVec.fromLEBytes [b0.bv, b1.bv, b2.bv, b3.bv]) := rfl
        rw [h', BitVec.getElem_cast, getElem!_pos (h := by change j < 4 * 8; omega)]
      rw [h2, BitVec.fromLEBytes_getElem!]
      have hd : j / 8 < 4 := by omega
      match hj8 : j / 8, hd with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    · have hlt2 : j - 32 < 32 := by omega
      have h2 : hi32.bv[j - 32]'hlt2 = (BitVec.fromLEBytes [b4.bv, b5.bv, b6.bv, b7.bv])[j - 32]! := by
        have h' : hi32.bv = BitVec.cast rfl (BitVec.fromLEBytes [b4.bv, b5.bv, b6.bv, b7.bv]) := rfl
        rw [h', BitVec.getElem_cast, getElem!_pos (h := by change j - 32 < 4 * 8; omega)]
      rw [h2, BitVec.fromLEBytes_getElem!]
      have hm : (j - 32) % 8 = j % 8 := by omega
      rw [hm]
      have hd : j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 ∨ j / 8 = 7 := by omega
      rcases hd with h4 | h5 | h6 | h7
      · rw [h4, show (j - 32) / 8 = 0 by omega]; rfl
      · rw [h5, show (j - 32) / 8 = 1 by omega]; rfl
      · rw [h6, show (j - 32) / 8 = 2 by omega]; rfl
      · rw [h7, show (j - 32) / 8 = 3 by omega]; rfl
  have hlo_lt : lo32.val < 4294967296 := lo32.hBounds
  have hhi_lt : hi32.val < 4294967296 := hi32.hBounds
  have hw_toNat : w.bv.toNat = lo32.val + 4294967296 * hi32.val := by
    rw [hw_bv, BitVec.toNat_append]
    change hi32.val <<< 32 ||| lo32.val = lo32.val + 4294967296 * hi32.val
    rw [Nat.shiftLeft_eq]
    have hdisj : hi32.val * 2 ^ 32 ||| lo32.val = hi32.val * 2 ^ 32 + lo32.val := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
      by_cases hi32' : i < 32
      · have hpow : 2 ^ 32 = 2 ^ i * 2 ^ (32 - i) := by rw [← Nat.pow_add]; congr 1; omega
        have h2d : 2 ∣ 2 ^ (32 - i) := by
          have : 32 - i = (31 - i) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        obtain ⟨q, hq⟩ := h2d
        have hd1 : hi32.val * 2 ^ 32 / 2 ^ i = hi32.val * (2 * q) := by
          rw [hpow, ← Nat.mul_assoc, Nat.mul_comm hi32.val (2 ^ i), Nat.mul_assoc,
            Nat.mul_div_right _ (Nat.two_pow_pos i), hq]
        have hd2 : (hi32.val * 2 ^ 32 + lo32.val) / 2 ^ i = hi32.val * (2 * q) + lo32.val / 2 ^ i := by
          have hmul : hi32.val * 2 ^ 32 = 2 ^ i * (hi32.val * (2 * q)) := by
            rw [hpow, hq, ← Nat.mul_assoc, Nat.mul_comm hi32.val (2 ^ i), Nat.mul_assoc]
          rw [hmul, Nat.mul_add_div (Nat.two_pow_pos i)]
        rw [hd1, hd2]
        have h2q : hi32.val * (2 * q) = 2 * (hi32.val * q) := by rw [← Nat.mul_assoc, Nat.mul_comm hi32.val 2, Nat.mul_assoc]
        have hm1 : hi32.val * (2 * q) % 2 = 0 := by rw [h2q]; omega
        have hm2 : (hi32.val * (2 * q) + lo32.val / 2 ^ i) % 2 = lo32.val / 2 ^ i % 2 := by rw [h2q]; omega
        rw [hm1, hm2]; simp
      · have hpow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by rw [← Nat.pow_add]; congr 1; omega
        have hlo0 : lo32.val / 2 ^ i = 0 := by
          have h32 : lo32.val < 2 ^ 32 := hlo_lt
          exact Nat.div_eq_of_lt (lt_of_lt_of_le h32 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)))
        have hd1 : hi32.val * 2 ^ 32 / 2 ^ i = hi32.val / 2 ^ (i - 32) := by
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm hi32.val (2 ^ 32), Nat.mul_div_cancel_left hi32.val (n := 2 ^ 32) (by decide)]
        have hd2 : (hi32.val * 2 ^ 32 + lo32.val) / 2 ^ i = hi32.val / 2 ^ (i - 32) := by
          rw [hpow, ← Nat.div_div_eq_div_mul]
          have hq : (hi32.val * 4294967296 + lo32.val) / 4294967296 = hi32.val := by
            rw [Nat.mul_comm, @Nat.mul_add_div 4294967296 (by decide) hi32.val lo32.val, Nat.div_eq_of_lt hlo_lt, Nat.add_zero]
          exact congrArg (· / 2 ^ (i - 32)) hq
        rw [hlo0, hd1, hd2]; simp
    rw [hdisj]; omega
  have hbv : ((w.bv ||| (w.bv + 4294967297#64)) &&& 9223372039002259456#64) = 0#64 := congrArg UScalar.bv h
  have hbit31 : (((w.bv ||| (w.bv + 4294967297#64)) &&& 9223372039002259456#64).getLsbD 31) = false := by rw [hbv]; rfl
  have hbit63 : (((w.bv ||| (w.bv + 4294967297#64)) &&& 9223372039002259456#64).getLsbD 63) = false := by rw [hbv]; rfl
  have h31 : w.bv.getLsbD 31 = false ∧ (w.bv + 4294967297#64).getLsbD 31 = false := by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hbit31
    have hm31 : (9223372039002259456#64).getLsbD 31 = true := by decide
    rw [hm31, Bool.and_true, Bool.or_eq_false_iff] at hbit31; exact hbit31
  have h63 : w.bv.getLsbD 63 = false ∧ (w.bv + 4294967297#64).getLsbD 63 = false := by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hbit63
    have hm63 : (9223372039002259456#64).getLsbD 63 = true := by decide
    rw [hm63, Bool.and_true, Bool.or_eq_false_iff] at hbit63; exact hbit63
  have hbit_to_mod : ∀ (bv : BitVec 64) (k : ℕ), k < 64 → bv.getLsbD k = false → (bv.toNat / 2 ^ k) % 2 = 0 := by
    intro bv k hk hb
    rw [BitVec.getLsbD_eq_getElem, BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.and_comm, Nat.and_one_is_mod, bne_eq_false_iff_eq] at hb
    exact hb
    exact hk
  have h31_a : (w.bv.toNat / 2147483648) % 2 = 0 := hbit_to_mod w.bv 31 (by decide) h31.1
  have h31_b : ((w.bv.toNat + 4294967297) % 18446744073709551616 / 2147483648) % 2 = 0 := by
    have := hbit_to_mod (w.bv + 4294967297#64) 31 (by decide) h31.2
    rw [BitVec.toNat_add] at this; exact this
  have h63_a : (w.bv.toNat / 9223372036854775808) % 2 = 0 := hbit_to_mod w.bv 63 (by decide) h63.1
  have h63_b : ((w.bv.toNat + 4294967297) % 18446744073709551616 / 9223372036854775808) % 2 = 0 := by
    have := hbit_to_mod (w.bv + 4294967297#64) 63 (by decide) h63.2
    rw [BitVec.toNat_add] at this; exact this
  rw [hw_toNat] at h31_a h31_b h63_a h63_b
  omega

private theorem toChunksExact_32_mem (l : List U8) (n : ℕ) (hlen : l.length = 32 * n) :
    ∀ k < n, ∃ c ∈ (List.toChunksExact 32 (by decide) l).1,
      c.length = 32 ∧ ∀ m < 32, c[m]? = l[32 * k + m]? := by
  induction n generalizing l with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    unfold List.toChunksExact
    have hnot : ¬ l.length < 32 := by omega
    simp only [hnot, ↓reduceDIte]
    cases k with
    | zero =>
      refine ⟨l.take 32, List.mem_cons_self, by simp [hlen], fun m hm => by simp [List.getElem?_take_of_lt hm]⟩
    | succ k' =>
      obtain ⟨c, hmem, hclen, hget⟩ := ih (l.drop 32) (by simp [hlen]; omega) k' (by omega)
      refine ⟨c, List.mem_cons_of_mem _ hmem, hclen, fun m hm => ?_⟩
      rw [hget m hm, List.getElem?_drop]
      congr 1; omega

/-- Generalization of `scan_words_canonical` to any `32 * n`-byte slice: every 4-byte little-endian word is `< P`. -/
theorem scan_words_canonical_mul32_ok (s : Slice U8) (n : ℕ) (hlen : s.val.length = 32 * n)
    (hscan : AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical s = Result.ok true) :
    ∀ j < 8 * n, ∀ b0 b1 b2 b3,
      s.val[4 * j]? = some b0 → s.val[4 * j + 1]? = some b1 →
      s.val[4 * j + 2]? = some b2 → s.val[4 * j + 3]? = some b3 →
      (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val < 2147483647 := by
  have hor_zero : ∀ (a b : Std.U64), ((a ||| b) &&& 9223372039002259456#u64) = 0#u64 →
      (a &&& 9223372039002259456#u64) = 0#u64 ∧ (b &&& 9223372039002259456#u64) = 0#u64 := by
    intro a b h
    have hbv := congrArg UScalar.bv h
    constructor <;> {
      apply UScalar.val_eq_imp; apply congrArg BitVec.toNat; apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi' := congrArg (fun x => x.getLsbD i) hbv
      change ((a.bv ||| b.bv) &&& (9223372039002259456#64 : BitVec 64)).getLsbD i = (0#64 : BitVec 64).getLsbD i at hi'
      rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi'
      change (_ &&& (9223372039002259456#64 : BitVec 64)).getLsbD i = (0#64 : BitVec 64).getLsbD i
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      cases hm : (9223372039002259456#64 : BitVec 64).getLsbD i
      · simp [hm]
      · simp [hm] at hi' ⊢
        cases ha : a.bv.getLsbD i <;> cases hb : b.bv.getLsbD i <;> simp [ha, hb] at hi' ⊢
    }
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_ok] at hxy; exact ⟨a, rfl, hxy⟩
  have hmono : ∀ (chunks : List (Slice U8)) (rem : Slice U8) (b b' : Std.U64),
      AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0 { chunks, remainder := rem } b = Result.ok b' →
      (b' &&& 9223372039002259456#u64) = 0#u64 → (b &&& 9223372039002259456#u64) = 0#u64 := by
    intro chunks
    induction chunks with
    | nil =>
      intro rem b b' hr0 hb0
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0 at hr0
      rw [loop] at hr0; dsimp only at hr0
      conv at hr0 => lhs; arg 1; unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0.body
      have hn0 : core.slice.iter.IteratorChunksExact.next { chunks := ([] : List (Slice U8)), remainder := rem } =
          Result.ok (none, { chunks := [], remainder := rem }) := rfl
      rw [hn0] at hr0
      simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_ok, Result.ok.injEq] at hr0
      subst hr0; exact hb0
    | cons blk rest ih =>
      intro rem b b' hr0 hb0
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0 at hr0
      rw [loop] at hr0; dsimp only at hr0
      conv at hr0 => lhs; arg 1; unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0.body
      have hn1 : core.slice.iter.IteratorChunksExact.next { chunks := blk :: rest, remainder := rem } =
          Result.ok (some blk, { chunks := rest, remainder := rem }) := rfl
      rw [hn1] at hr0
      simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_assoc] at hr0
      iterate 32 obtain ⟨_, _, hr0⟩ := hpeel _ _ _ hr0
      exact (hor_zero b _ (ih rem _ b' hr0 hb0)).1
  have hchunks_ok : ∀ (chunks : List (Slice U8)) (rem : Slice U8) (bad bad' : Std.U64),
      AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0 { chunks, remainder := rem } bad = Result.ok bad' →
      (bad' &&& 9223372039002259456#u64) = 0#u64 →
      ∀ blk ∈ chunks, blk.val.length = 32 →
        ∀ j < 8, ∀ b0 b1 b2 b3,
          blk.val[4 * j]? = some b0 → blk.val[4 * j + 1]? = some b1 →
          blk.val[4 * j + 2]? = some b2 → blk.val[4 * j + 3]? = some b3 →
          (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val < 2147483647 := by
    intro chunks
    induction chunks with
    | nil => intro _ _ _ _ _ _ hmem; cases hmem
    | cons blk rest ih =>
      intro rem bad bad' hr hbad' blk' hmem hblen
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0 at hr
      rw [loop] at hr; dsimp only at hr
      conv at hr => lhs; arg 1; unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop0.body
      have hn1 : core.slice.iter.IteratorChunksExact.next { chunks := blk :: rest, remainder := rem } =
          Result.ok (some blk, { chunks := rest, remainder := rem }) := rfl
      rw [hn1] at hr
      simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_ok] at hr
      rcases List.mem_cons.mp hmem with hbeq | hrest
      · subst hbeq
        have hidx : ∀ (m : Usize), m.val < 32 → ∃ b, Slice.index_usize blk' m = Result.ok b ∧ blk'.val[m.val]? = some b := by
          intro m hm
          have hlt : m.val < blk'.val.length := by omega
          exact ⟨blk'.val[m.val], by simp [Slice.index_usize, List.getElem?_eq_getElem hlt], List.getElem?_eq_getElem hlt⟩
        obtain ⟨c0, hc0, gc0⟩ := hidx 0#usize (by decide); obtain ⟨c1, hc1, gc1⟩ := hidx 1#usize (by decide)
        obtain ⟨c2, hc2, gc2⟩ := hidx 2#usize (by decide); obtain ⟨c3, hc3, gc3⟩ := hidx 3#usize (by decide)
        obtain ⟨c4, hc4, gc4⟩ := hidx 4#usize (by decide); obtain ⟨c5, hc5, gc5⟩ := hidx 5#usize (by decide)
        obtain ⟨c6, hc6, gc6⟩ := hidx 6#usize (by decide); obtain ⟨c7, hc7, gc7⟩ := hidx 7#usize (by decide)
        obtain ⟨c8, hc8, gc8⟩ := hidx 8#usize (by decide); obtain ⟨c9, hc9, gc9⟩ := hidx 9#usize (by decide)
        obtain ⟨c10, hc10, gc10⟩ := hidx 10#usize (by decide); obtain ⟨c11, hc11, gc11⟩ := hidx 11#usize (by decide)
        obtain ⟨c12, hc12, gc12⟩ := hidx 12#usize (by decide); obtain ⟨c13, hc13, gc13⟩ := hidx 13#usize (by decide)
        obtain ⟨c14, hc14, gc14⟩ := hidx 14#usize (by decide); obtain ⟨c15, hc15, gc15⟩ := hidx 15#usize (by decide)
        obtain ⟨c16, hc16, gc16⟩ := hidx 16#usize (by decide); obtain ⟨c17, hc17, gc17⟩ := hidx 17#usize (by decide)
        obtain ⟨c18, hc18, gc18⟩ := hidx 18#usize (by decide); obtain ⟨c19, hc19, gc19⟩ := hidx 19#usize (by decide)
        obtain ⟨c20, hc20, gc20⟩ := hidx 20#usize (by decide); obtain ⟨c21, hc21, gc21⟩ := hidx 21#usize (by decide)
        obtain ⟨c22, hc22, gc22⟩ := hidx 22#usize (by decide); obtain ⟨c23, hc23, gc23⟩ := hidx 23#usize (by decide)
        obtain ⟨c24, hc24, gc24⟩ := hidx 24#usize (by decide); obtain ⟨c25, hc25, gc25⟩ := hidx 25#usize (by decide)
        obtain ⟨c26, hc26, gc26⟩ := hidx 26#usize (by decide); obtain ⟨c27, hc27, gc27⟩ := hidx 27#usize (by decide)
        obtain ⟨c28, hc28, gc28⟩ := hidx 28#usize (by decide); obtain ⟨c29, hc29, gc29⟩ := hidx 29#usize (by decide)
        obtain ⟨c30, hc30, gc30⟩ := hidx 30#usize (by decide); obtain ⟨c31, hc31, gc31⟩ := hidx 31#usize (by decide)
        simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15,
          hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31,
          Aeneas.Std.lift, Aeneas.Std.bind_ok] at hr
        have hbad1_zero := hmono rest rem _ bad' hr hbad'
        have hchunk_zero := (hor_zero bad _ hbad1_zero).2
        have hones : AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.ONES = 4294967297#u64 := by
          unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.ONES; rfl
        rw [hones] at hchunk_zero
        have h1 := hor_zero _ _ hchunk_zero; have h2 := hor_zero _ _ h1.1
        have h3 := hor_zero _ _ h2.1; have h4 := hor_zero _ _ h3.1
        have h5 := hor_zero _ _ h4.1; have h6 := hor_zero _ _ h5.1
        have hw_join : ∀ (u v : Std.U64),
            (u &&& 9223372039002259456#u64) = 0#u64 → (v &&& 9223372039002259456#u64) = 0#u64 →
            ((u ||| v) &&& 9223372039002259456#u64) = 0#u64 := by
          intro u v hu hv
          apply UScalar.val_eq_imp; apply congrArg BitVec.toNat; apply BitVec.eq_of_getLsbD_eq; intro i _
          have hia := congrArg (fun x => x.getLsbD i) (congrArg UScalar.bv hu)
          have hib := congrArg (fun x => x.getLsbD i) (congrArg UScalar.bv hv)
          change (u.bv &&& (9223372039002259456#64 : BitVec 64)).getLsbD i = (0#64 : BitVec 64).getLsbD i at hia
          change (v.bv &&& (9223372039002259456#64 : BitVec 64)).getLsbD i = (0#64 : BitVec 64).getLsbD i at hib
          change ((u.bv ||| v.bv) &&& (9223372039002259456#64 : BitVec 64)).getLsbD i = (0#64 : BitVec 64).getLsbD i
          rw [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hia hib
          rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero]
          cases hm : (9223372039002259456#64 : BitVec 64).getLsbD i
          · simp [hm]
          · simp [hm] at hia hib ⊢; exact ⟨hia, hib⟩
        have p0 := u64_canon_word_pair c0 c1 c2 c3 c4 c5 c6 c7 h6.1
        have p1 := u64_canon_word_pair c8 c9 c10 c11 c12 c13 c14 c15 (hw_join _ _ h6.2 h5.2)
        have p2 := u64_canon_word_pair c16 c17 c18 c19 c20 c21 c22 c23 (hw_join _ _ h4.2 h3.2)
        have p3 := u64_canon_word_pair c24 c25 c26 c27 c28 c29 c30 c31 (hw_join _ _ h2.2 h1.2)
        intro j hj b0 b1 b2 b3 hb0 hb1 hb2 hb3
        simp only [UScalar.ofNatCore_val_eq] at gc0 gc1 gc2 gc3 gc4 gc5 gc6 gc7 gc8 gc9 gc10 gc11 gc12 gc13 gc14 gc15 gc16 gc17 gc18 gc19 gc20 gc21 gc22 gc23 gc24 gc25 gc26 gc27 gc28 gc29 gc30 gc31
        match j, hj with
        | 0, _ => rw [gc0] at hb0; rw [gc1] at hb1; rw [gc2] at hb2; rw [gc3] at hb3; cases hb0; cases hb1; cases hb2; cases hb3; exact p0.1
        | 1, _ => rw [gc4] at hb0; rw [gc5] at hb1; rw [gc6] at hb2; rw [gc7] at hb3; cases hb0; cases hb1; cases hb2; cases hb3; exact p0.2
        | 2, _ => rw [gc8] at hb0; rw [gc9] at hb1; rw [gc10] at hb2; rw [gc11] at hb3; cases hb0; cases hb1; cases hb2; cases hb3; exact p1.1
        | 3, _ => rw [gc12] at hb0; rw [gc13] at hb1; rw [gc14] at hb2; rw [gc15] at hb3; cases hb0; cases hb1; cases hb2; cases hb3; exact p1.2
        | 4, _ => rw [gc16] at hb0; rw [gc17] at hb1; rw [gc18] at hb2; rw [gc19] at hb3; cases hb0; cases hb1; cases hb2; cases hb3; exact p2.1
        | 5, _ => rw [gc20] at hb0; rw [gc21] at hb1; rw [gc22] at hb2; rw [gc23] at hb3; cases hb0; cases hb1; cases hb2; cases hb3; exact p2.2
        | 6, _ => rw [gc24] at hb0; rw [gc25] at hb1; rw [gc26] at hb2; rw [gc27] at hb3; cases hb0; cases hb1; cases hb2; cases hb3; exact p3.1
        | 7, _ => rw [gc28] at hb0; rw [gc29] at hb1; rw [gc30] at hb2; rw [gc31] at hb3; cases hb0; cases hb1; cases hb2; cases hb3; exact p3.2
      · simp only [Aeneas.Std.bind_assoc, Aeneas.Std.lift, Aeneas.Std.bind_ok] at hr
        iterate 32 obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
        exact ih rem _ bad' hr hbad' blk' hrest hblen
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical at hscan
  obtain ⟨ce, hce, hscan⟩ := hpeel _ _ _ hscan
  obtain ⟨bad, hbad, hscan⟩ := hpeel _ _ _ hscan
  obtain ⟨qdiv, hqdiv, hscan⟩ := hpeel _ _ _ hscan
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hscan
  obtain ⟨tail, htail, hscan⟩ := hpeel _ _ _ hscan
  obtain ⟨ce1, hce1, hscan⟩ := hpeel _ _ _ hscan
  obtain ⟨bad1, hbad1, hscan⟩ := hpeel _ _ _ hscan
  have hhighs : AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.HIGHS = 9223372039002259456#u64 := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical.HIGHS; rfl
  rw [hhighs] at hscan
  split_ifs at hscan with hne
  · simp only [Result.ok.injEq, Bool.false_eq_true] at hscan
  · have hzero1 : (bad1 &&& 9223372039002259456#u64) = 0#u64 := by
      apply UScalar.val_eq_imp; simpa [bne_iff_ne] using hne
    -- Monotonicity of `scan_words_canonical_loop1` implies `(bad &&& HIGHS) = 0`!
    have hmono1 : ∀ (chs : List (Slice U8)) (rem : Slice U8) (b b' : Std.U64),
        AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1 { chunks := chs, remainder := rem } b = Result.ok b' →
        (b' &&& 9223372039002259456#u64) = 0#u64 → (b &&& 9223372039002259456#u64) = 0#u64 := by
      intro chs
      induction chs with
      | nil =>
        intro rem b b' hr0 hb0
        unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1 at hr0
        rw [loop] at hr0; dsimp only at hr0
        conv at hr0 => lhs; arg 1; unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1.body
        have hn0 : core.slice.iter.IteratorChunksExact.next { chunks := ([] : List (Slice U8)), remainder := rem } =
            Result.ok (none, { chunks := [], remainder := rem }) := rfl
        rw [hn0] at hr0
        simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_ok, Result.ok.injEq] at hr0
        subst hr0; exact hb0
      | cons blk rest ih1 =>
        intro rem b b' hr0 hb0
        unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1 at hr0
        rw [loop] at hr0; dsimp only at hr0
        conv at hr0 => lhs; arg 1; unfold AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical_loop1.body
        have hn1 : core.slice.iter.IteratorChunksExact.next { chunks := blk :: rest, remainder := rem } =
            Result.ok (some blk, { chunks := rest, remainder := rem }) := rfl
        rw [hn1] at hr0
        simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_ok, Aeneas.Std.lift, Aeneas.Std.bind_assoc] at hr0
        iterate 8 obtain ⟨_, _, hr0⟩ := hpeel _ _ _ hr0
        exact (hor_zero b _ (ih1 rem _ b' hr0 hb0)).1
    rcases ce1 with ⟨chs1, rem1⟩
    have hzero : (bad &&& 9223372039002259456#u64) = 0#u64 := hmono1 chs1 rem1 bad bad1 hbad1 hzero1
    rcases ce with ⟨chs, rem⟩
    have hall_chunks := hchunks_ok chs rem 0#u64 bad hbad hzero
    have hchs_eq : ∀ c ∈ (List.toChunksExact 32 (by decide) s.val).1, ∃ blk ∈ chs, blk.val = c := by
      simp only [core.slice.Slice.chunks_exact] at hce
      split_ifs at hce with h0
      · rw [Result.ok.injEq] at hce
        have hch : chs = List.map (fun x => Slice.from x.val (by
            have hle := List.toChunksExact_chunk_length (by decide : 0 < 32) s.val x.val x.property
            exact le_trans hle (le_trans (by decide : 32 ≤ 4294967295) (UScalar.max_USize_eq ▸ usize_max_ge))))
          (List.toChunksExact 32 (by decide) s.val).1.attach := by
          have := congrArg core.slice.iter.ChunksExact.chunks hce; exact this.symm
        intro c hc
        rw [hch]
        refine ⟨Slice.from c (by
            have hle := List.toChunksExact_chunk_length (by decide : 0 < 32) s.val c hc
            exact le_trans hle (le_trans (by decide : 32 ≤ 4294967295) (UScalar.max_USize_eq ▸ usize_max_ge))),
          List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩, Slice.from_val _ _⟩
      · exact absurd hce (Ne.symm Aeneas.Std.ok_not_vis)
    intro j hj b0 b1 b2 b3 hb0 hb1 hb2 hb3
    obtain ⟨c, hc_mem, hc_len, hc_get⟩ := toChunksExact_32_mem s.val n hlen (j / 8) (by omega)
    obtain ⟨blk, hblk_mem, hblk_val⟩ := hchs_eq c hc_mem
    have hblk_len : blk.val.length = 32 := by rw [hblk_val]; exact hc_len
    apply hall_chunks blk hblk_mem hblk_len (j % 8) (by omega) b0 b1 b2 b3
    · rw [hblk_val, hc_get _ (by omega)]; convert hb0 using 2; omega
    · rw [hblk_val, hc_get _ (by omega)]; convert hb1 using 2; omega
    · rw [hblk_val, hc_get _ (by omega)]; convert hb2 using 2; omega
    · rw [hblk_val, hc_get _ (by omega)]; convert hb3 using 2; omega

private theorem scan_words_canonical_160_ok (s : Slice U8) (hlen : s.val.length = 160)
    (hscan : AspisV2.aspis_r1_cost_probe.f5w24_format.scan_words_canonical s = Result.ok true) :
    ∀ (k : Usize) (v : AspisV2.aspis_core.field.quintic.Quintic),
      AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f s k = Result.ok v →
      ∀ l < 5, (v.val[l]?.getD 0#u32).val < 2147483647 := by
    have hall := scan_words_canonical_mul32_ok s 5 hlen hscan
    intro k v hv l hl
    unfold AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f at hv
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hv
    cases hsub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := Std.Usize.wrapping_mul 20#usize k,
          «end» := Std.Usize.wrapping_add (Std.Usize.wrapping_mul 20#usize k) 20#usize } with
    | vis _ _ => rw [hsub] at hv; simp only [Aeneas.Std.bind_vis] at hv; exact absurd hv (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hsub] at hv; simp only [Aeneas.Std.bind_div] at hv; exact absurd hv (Ne.symm Aeneas.Std.ok_not_div)
    | ret b =>
      rw [hsub] at hv; simp only [Aeneas.Std.bind_ok] at hv
      have hb_spec : (Std.Usize.wrapping_mul 20#usize k).val + 20 ≤ 160 ∧
          ∀ m < 20, b.val[m]? = s.val[(Std.Usize.wrapping_mul 20#usize k).val + m]? := by
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
          core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.subslice, hlen] at hsub
        split at hsub
        · rename_i hcond
          rw [Result.ok.injEq] at hsub; subst hsub
          have hle1 : (Std.Usize.wrapping_mul 20#usize k).val ≤ (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 20#usize k) 20#usize).val := hcond.1
          have hle2 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 20#usize k) 20#usize).val ≤ 160 := hcond.2
          have hadd : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 20#usize k) 20#usize).val =
              (Std.Usize.wrapping_mul 20#usize k).val + 20 := by
            have hlt : (Std.Usize.wrapping_mul 20#usize k).val ≤ 160 := le_trans hle1 hle2
            exact usize_add_val _ 20#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
          refine ⟨by omega, fun m hm => ?_⟩
          rw [Slice.from_val, List.slice, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        · exact absurd hsub (Ne.symm Aeneas.Std.ok_not_vis)
      have hst_mod4 : (Std.Usize.wrapping_mul 20#usize k).val % 4 = 0 := by
        rw [Std.Usize.wrapping_mul_val_eq, UScalar.size_def]
        have h4div : 4 ∣ 2 ^ UScalarTy.Usize.numBits :=
          dvd_trans (by decide : 4 ∣ 2 ^ 32) (Nat.pow_dvd_pow 2 usize_numBits_ge32)
        obtain ⟨q, hq⟩ := h4div
        rw [hq, show (20#usize).val * k.val = 4 * (5 * k.val) by simp only [UScalar.ofNatCore_val_eq]; omega,
            Nat.mul_mod_mul_left]; omega
      have hst_div : (Std.Usize.wrapping_mul 20#usize k).val / 4 + 5 ≤ 40 := by omega
      have hidx_b : ∀ (m : Usize), m.val < 20 →
          ∃ x, Slice.index_usize b m = Result.ok x ∧ s.val[(Std.Usize.wrapping_mul 20#usize k).val + m.val]? = some x := by
        intro m hm
        have hlt : m.val < b.val.length := by
          have := hb_spec.2 m hm
          have hslt : (Std.Usize.wrapping_mul 20#usize k).val + m.val < s.val.length := by rw [hlen]; omega
          have hne : b.val[m.val]? ≠ none := by rw [this, List.getElem?_eq_getElem hslt]; simp
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hne; exact hne rfl
        refine ⟨b.val[m.val], by simp [Slice.index_usize, List.getElem?_eq_getElem hlt], ?_⟩
        rw [← hb_spec.2 m hm]; exact List.getElem?_eq_getElem hlt
      obtain ⟨x0, hx0, gx0⟩ := hidx_b 0#usize (by decide); obtain ⟨x1, hx1, gx1⟩ := hidx_b 1#usize (by decide)
      obtain ⟨x2, hx2, gx2⟩ := hidx_b 2#usize (by decide); obtain ⟨x3, hx3, gx3⟩ := hidx_b 3#usize (by decide)
      obtain ⟨x4, hx4, gx4⟩ := hidx_b 4#usize (by decide); obtain ⟨x5, hx5, gx5⟩ := hidx_b 5#usize (by decide)
      obtain ⟨x6, hx6, gx6⟩ := hidx_b 6#usize (by decide); obtain ⟨x7, hx7, gx7⟩ := hidx_b 7#usize (by decide)
      obtain ⟨x8, hx8, gx8⟩ := hidx_b 8#usize (by decide); obtain ⟨x9, hx9, gx9⟩ := hidx_b 9#usize (by decide)
      obtain ⟨x10, hx10, gx10⟩ := hidx_b 10#usize (by decide); obtain ⟨x11, hx11, gx11⟩ := hidx_b 11#usize (by decide)
      obtain ⟨x12, hx12, gx12⟩ := hidx_b 12#usize (by decide); obtain ⟨x13, hx13, gx13⟩ := hidx_b 13#usize (by decide)
      obtain ⟨x14, hx14, gx14⟩ := hidx_b 14#usize (by decide); obtain ⟨x15, hx15, gx15⟩ := hidx_b 15#usize (by decide)
      obtain ⟨x16, hx16, gx16⟩ := hidx_b 16#usize (by decide); obtain ⟨x17, hx17, gx17⟩ := hidx_b 17#usize (by decide)
      obtain ⟨x18, hx18, gx18⟩ := hidx_b 18#usize (by decide); obtain ⟨x19, hx19, gx19⟩ := hidx_b 19#usize (by decide)
      simp only [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9,
        hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hx19,
        Aeneas.Std.lift, Aeneas.Std.bind_ok, Result.ok.injEq] at hv
      subst hv
      set base := (Std.Usize.wrapping_mul 20#usize k).val / 4
      simp only [UScalar.ofNatCore_val_eq] at gx0 gx1 gx2 gx3 gx4 gx5 gx6 gx7 gx8 gx9 gx10 gx11 gx12 gx13 gx14 gx15 gx16 gx17 gx18 gx19
      match l, hl with
      | 0, _ => exact hall base (by omega) x0 x1 x2 x3 (by convert gx0 using 2; omega) (by convert gx1 using 2; omega) (by convert gx2 using 2; omega) (by convert gx3 using 2; omega)
      | 1, _ => exact hall (base + 1) (by omega) x4 x5 x6 x7 (by convert gx4 using 2; omega) (by convert gx5 using 2; omega) (by convert gx6 using 2; omega) (by convert gx7 using 2; omega)
      | 2, _ => exact hall (base + 2) (by omega) x8 x9 x10 x11 (by convert gx8 using 2; omega) (by convert gx9 using 2; omega) (by convert gx10 using 2; omega) (by convert gx11 using 2; omega)
      | 3, _ => exact hall (base + 3) (by omega) x12 x13 x14 x15 (by convert gx12 using 2; omega) (by convert gx13 using 2; omega) (by convert gx14 using 2; omega) (by convert gx15 using 2; omega)
      | 4, _ => exact hall (base + 4) (by omega) x16 x17 x18 x19 (by convert gx16 using 2; omega) (by convert gx17 using 2; omega) (by convert gx18 using 2; omega) (by convert gx19 using 2; omega)

theorem canonical_scan_f5_loop_folded_canon (openings : Slice U8)
    (hscan : AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop
      { start := 0#usize, «end» := AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES } openings =
      Result.ok (core.result.Result.Ok ())) :
    FoldedLeavesCanon openings := by
  obtain ⟨hc1_val, hc2_val, hfl_val, _, hob_val⟩ := format_consts_val
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_ok] at hxy; exact ⟨a, rfl, hxy⟩
  have hloop : ∀ (steps : ℕ) (st : Usize), st.val ≤ 21 → 21 - st.val = steps →
      AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop { start := st, «end» := 21#usize } openings =
        Result.ok (core.result.Result.Ok ()) →
      ∀ (i : Usize), st.val ≤ i.val → i.val < 21 →
        ∀ (s1 : Slice U8),
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
            { start := Std.Usize.wrapping_add (Std.Usize.wrapping_mul i 928#usize) 736#usize,
              «end» := Std.Usize.wrapping_add (Std.Usize.wrapping_add (Std.Usize.wrapping_mul i 928#usize) 736#usize) 160#usize } = Result.ok s1 →
          ∀ (k : Usize) (v : AspisV2.aspis_core.field.quintic.Quintic),
            AspisV2.aspis_r1_cost_probe.f5w24_weights.field_f s1 k = Result.ok v →
            ∀ l < 5, (v.val[l]?.getD 0#u32).val < 2147483647 := by
    intro steps
    induction steps with
    | zero => intro st _ hst _ i hi1 hi2; omega
    | succ steps ih =>
      intro st hst_le hst hr
      have hst_lt : st.val < 21 := by omega
      have hst1 : (Std.Usize.wrapping_add st 1#usize).val = st.val + 1 := usize_add_val st 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop at hr
      rw [loop] at hr
      conv at hr => lhs; arg 1; unfold AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop.body
      have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := st, «end» := 21#usize } =
          Result.ok (some st, { start := Std.Usize.wrapping_add st 1#usize, «end» := 21#usize }) := by
        have hfwd : st.val + (1#usize).val ≤ UScalar.max .Usize :=
          le_trans (by simp only [UScalar.ofNatCore_val_eq]; omega) usize_max_ge
        have hlt_eq : core.cmp.impls.PartialOrdUsize.lt st 21#usize = true := by
          simp [core.cmp.impls.PartialOrdUsize.lt, hst_lt]
        have hcl_eq : core.clone.impls.CloneUsize.clone st = st := rfl
        simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
          core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
          core.cmp.PartialOrdUsize, core.clone.CloneUsize,
          hlt_eq, hcl_eq, ↓reduceIte, hfwd, ↓reduceDIte, Aeneas.Std.bind_ok, Result.ok.injEq,
          Prod.mk.injEq, true_and]
        congr 1; apply UScalar.val_eq_imp; rw [hst1]; simp [UScalar.ofNatCore_val_eq]
      rw [hnext, hob_val, hc1_val, hc2_val, hfl_val] at hr
      simp only [Aeneas.Std.uncurry, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc] at hr
      obtain ⟨q, hq, hr⟩ := hpeel _ _ _ hr
      obtain ⟨s0, hs0, hr⟩ := hpeel _ _ _ hr
      obtain ⟨b0, hb0, hr⟩ := hpeel _ _ _ hr
      cases b0
      · simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok, Result.ok.injEq] at hr; cases hr
      · simp only [↓reduceIte, Aeneas.Std.bind_assoc] at hr
        obtain ⟨s1, hs1, hr⟩ := hpeel _ _ _ hr
        obtain ⟨b1, hb1, hr⟩ := hpeel _ _ _ hr
        cases b1
        · simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok, Result.ok.injEq] at hr; cases hr
        · simp only [↓reduceIte, Aeneas.Std.bind_ok] at hr
          intro i hi1 hi2 s1' hs1'
          by_cases heq : i.val = st.val
          · have hi_eq : i = st := UScalar.val_eq_imp i st heq
            subst hi_eq
            have hs1_eq : s1' = s1 ∧ s1.val.length = 160 := by
              have hmul0 : (Std.Usize.wrapping_mul i 928#usize).val = i.val * 928 := usize_mul_val i 928#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
              have hmul1 : (Std.Usize.wrapping_mul (Std.Usize.wrapping_add i 1#usize) 928#usize).val = (i.val + 1) * 928 := by
                have := usize_mul_val (Std.Usize.wrapping_add i 1#usize) 928#usize (by rw [hst1]; simp only [UScalar.ofNatCore_val_eq]; omega)
                rw [this, hst1]; rfl
              have h736 : Std.Usize.wrapping_add (Std.Usize.wrapping_add 512#usize 160#usize) 64#usize = 736#usize := by
                apply UScalar.val_eq_imp; rw [usize_add_val, usize_add_val]; rfl; decide; rw [usize_add_val]; decide; decide
              have h896 : Std.Usize.wrapping_add 736#usize 160#usize = 896#usize := by
                apply UScalar.val_eq_imp; rw [usize_add_val]; rfl; decide
              have hs_st : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul i 928#usize) 736#usize).val = i.val * 928 + 736 := by
                have := usize_add_val (Std.Usize.wrapping_mul i 928#usize) 736#usize (by rw [hmul0]; simp only [UScalar.ofNatCore_val_eq]; omega)
                rw [this, hmul0]; rfl
              have hs_en : (Std.Usize.wrapping_add (Std.Usize.wrapping_add (Std.Usize.wrapping_mul i 928#usize) 736#usize) 160#usize).val = i.val * 928 + 896 := by
                have := usize_add_val (Std.Usize.wrapping_add (Std.Usize.wrapping_mul i 928#usize) 736#usize) 160#usize (by rw [hs_st]; simp only [UScalar.ofNatCore_val_eq]; omega)
                rw [this, hs_st]; rfl
              rw [h736, h896] at hs1
              simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
                core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.subslice] at hq hs1 hs1'
              split at hq
              · rename_i hq_cond
                rw [Result.ok.injEq] at hq; subst hq
                split at hs1
                · rw [Result.ok.injEq] at hs1; subst hs1
                  split at hs1'
                  · rw [Result.ok.injEq] at hs1'; subst hs1'
                    refine ⟨?_, ?_⟩
                    · congr 1
                      rw [Slice.from_val]
                      simp only [List.slice, UScalar.ofNatCore_val_eq, hmul0, hmul1, hs_st, hs_en]
                      apply List.ext_getElem?
                      intro m
                      by_cases hm : m < 160
                      · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
                          List.getElem?_take_of_lt (by omega), List.getElem?_drop,
                          List.getElem?_take_of_lt (by omega), List.getElem?_drop]
                        congr 1; omega
                      · simp only [List.getElem?_take, (show ¬ m < (i.val * 928 + 896) - (i.val * 928 + 736) by omega),
                          (show ¬ m < 896 - 736 by omega), ↓reduceIte]
                    · rw [Slice.from_val, Slice.from_val]
                      simp only [List.slice, UScalar.ofNatCore_val_eq, List.length_take, List.length_drop, hmul0, hmul1]
                      have hlen_op : (i.val + 1) * 928 ≤ openings.val.length := by
                        rw [← hmul1]; exact hq_cond.2
                      omega
                  · exact absurd hs1' (Ne.symm Aeneas.Std.ok_not_vis)
                · exact absurd hs1 (Ne.symm Aeneas.Std.ok_not_vis)
              · exact absurd hq (Ne.symm Aeneas.Std.ok_not_vis)
            rw [hs1_eq.1]
            exact scan_words_canonical_160_ok s1 hs1_eq.2 hb1
          · exact ih (Std.Usize.wrapping_add st 1#usize) (by omega) (by omega) hr i (by omega) hi2 s1' hs1'
  have hq21 : AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES = 21#usize := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES; rfl
  rw [hq21] at hscan
  intro i hi
  exact hloop 21 0#usize (by decide) (by simp) hscan i (by simp) hi

theorem canonical_scan_f5_folded_canon (proof openings : Slice U8) (off_op off_nd : Usize)
    (ho : AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS = Result.ok off_op)
    (hn : AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_NODES = Result.ok off_nd)
    (hsub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
      { start := off_op, «end» := off_nd } = Result.ok openings)
    (hscan : AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 proof =
      Result.ok (core.result.Result.Ok ())) :
    FoldedLeavesCanon openings := by
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_ok] at hxy; exact ⟨a, rfl, hxy⟩
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 at hscan
  obtain ⟨_, _, hscan⟩ := hpeel _ _ _ hscan
  obtain ⟨_, _, hscan⟩ := hpeel _ _ _ hscan
  obtain ⟨_, _, hscan⟩ := hpeel _ _ _ hscan
  obtain ⟨b, _, hscan⟩ := hpeel _ _ _ hscan
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hscan; cases hscan
  · simp only [↓reduceIte] at hscan
    obtain ⟨_, _, hscan⟩ := hpeel _ _ _ hscan
    rw [ho] at hscan; simp only [Aeneas.Std.bind_ok] at hscan
    obtain ⟨_, _, hscan⟩ := hpeel _ _ _ hscan
    obtain ⟨b1, _, hscan⟩ := hpeel _ _ _ hscan
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hscan; cases hscan
    · simp only [↓reduceIte] at hscan
      rw [hn] at hscan; simp only [Aeneas.Std.bind_ok] at hscan
      rw [hsub] at hscan; simp only [Aeneas.Std.bind_ok] at hscan
      exact canonical_scan_f5_loop_folded_canon openings hscan

/-- Predicate: for every `i < 21`, every 4-byte aligned word in the 672-byte C1+C2 opening
slice `openings[i * 928 .. i * 928 + 672]` is `< P`. -/
def C1C2LeavesCanon (openings : Slice U8) : Prop :=
  ∀ (i : Usize), i.val < 21 →
    ∀ (q : Slice U8),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
        { start := Std.Usize.wrapping_mul i 928#usize,
          «end» := Std.Usize.wrapping_mul (Std.Usize.wrapping_add i 1#usize) 928#usize } = Result.ok q →
      ∀ j < 168, ∀ b0 b1 b2 b3,
        q.val[4 * j]? = some b0 → q.val[4 * j + 1]? = some b1 →
        q.val[4 * j + 2]? = some b2 → q.val[4 * j + 3]? = some b3 →
        (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val < 2147483647

theorem canonical_scan_f5_loop_c1c2_canon (openings : Slice U8)
    (hscan : AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop
      { start := 0#usize, «end» := AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES } openings =
      Result.ok (core.result.Result.Ok ())) :
    C1C2LeavesCanon openings := by
  obtain ⟨hc1_val, hc2_val, hfl_val, _, hob_val⟩ := format_consts_val
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_ok] at hxy; exact ⟨a, rfl, hxy⟩
  have hloop : ∀ (steps : ℕ) (st : Usize), st.val ≤ 21 → 21 - st.val = steps →
      AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop { start := st, «end» := 21#usize } openings =
        Result.ok (core.result.Result.Ok ()) →
      ∀ (i : Usize), st.val ≤ i.val → i.val < 21 →
        ∀ (q : Slice U8),
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) openings
            { start := Std.Usize.wrapping_mul i 928#usize,
              «end» := Std.Usize.wrapping_mul (Std.Usize.wrapping_add i 1#usize) 928#usize } = Result.ok q →
          ∀ j < 168, ∀ b0 b1 b2 b3,
            q.val[4 * j]? = some b0 → q.val[4 * j + 1]? = some b1 →
            q.val[4 * j + 2]? = some b2 → q.val[4 * j + 3]? = some b3 →
            (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val < 2147483647 := by
    intro steps
    induction steps with
    | zero => intro st _ hst _ i hi1 hi2; omega
    | succ steps ih =>
      intro st hst_le hst hr
      have hst_lt : st.val < 21 := by omega
      have hst1 : (Std.Usize.wrapping_add st 1#usize).val = st.val + 1 := usize_add_val st 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      unfold AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop at hr
      rw [loop] at hr
      conv at hr => lhs; arg 1; unfold AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5_loop.body
      have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := st, «end» := 21#usize } =
          Result.ok (some st, { start := Std.Usize.wrapping_add st 1#usize, «end» := 21#usize }) := by
        have hfwd : st.val + (1#usize).val ≤ UScalar.max .Usize :=
          le_trans (by simp only [UScalar.ofNatCore_val_eq]; omega) usize_max_ge
        have hlt_eq : core.cmp.impls.PartialOrdUsize.lt st 21#usize = true := by
          simp [core.cmp.impls.PartialOrdUsize.lt, hst_lt]
        have hcl_eq : core.clone.impls.CloneUsize.clone st = st := rfl
        simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
          core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
          core.cmp.PartialOrdUsize, core.clone.CloneUsize,
          hlt_eq, hcl_eq, ↓reduceIte, hfwd, ↓reduceDIte, Aeneas.Std.bind_ok, Result.ok.injEq,
          Prod.mk.injEq, true_and]
        congr 1; apply UScalar.val_eq_imp; rw [hst1]; simp [UScalar.ofNatCore_val_eq]
      rw [hnext, hob_val, hc1_val, hc2_val, hfl_val] at hr
      simp only [Aeneas.Std.uncurry, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc] at hr
      obtain ⟨q, hq, hr⟩ := hpeel _ _ _ hr
      obtain ⟨s0, hs0, hr⟩ := hpeel _ _ _ hr
      obtain ⟨b0, hb0, hr⟩ := hpeel _ _ _ hr
      cases b0
      · simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok, Result.ok.injEq] at hr; cases hr
      · simp only [↓reduceIte, Aeneas.Std.bind_assoc] at hr
        obtain ⟨_, _, hr⟩ := hpeel _ _ _ hr
        obtain ⟨b1, _, hr⟩ := hpeel _ _ _ hr
        cases b1
        · simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok, Result.ok.injEq] at hr; cases hr
        · simp only [↓reduceIte, Aeneas.Std.bind_ok] at hr
          intro i hi1 hi2 q' hq'
          by_cases heq : i.val = st.val
          · have hi_eq : i = st := UScalar.val_eq_imp i st heq
            subst hi_eq
            rw [hq, Result.ok.injEq] at hq'; subst hq'
            have h672 : Std.Usize.wrapping_add 512#usize 160#usize = 672#usize := by
              apply UScalar.val_eq_imp; rw [usize_add_val]; rfl; decide
            rw [h672] at hs0
            have hs0_spec : s0.val.length = 32 * 21 ∧ ∀ m < 672, s0.val[m]? = q.val[m]? := by
              simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice,
                core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.subslice] at hs0
              split at hs0
              · rename_i hcond
                rw [Result.ok.injEq] at hs0; subst hs0
                have hqlen : 672 ≤ q.val.length := hcond
                refine ⟨by simp [Slice.from_val, List.slice, UScalar.ofNatCore_val_eq]; omega,
                  fun m hm => by simp [Slice.from_val, List.slice, UScalar.ofNatCore_val_eq, List.getElem?_take_of_lt hm]⟩
              · exact absurd hs0 (Ne.symm Aeneas.Std.ok_not_vis)
            have hall := scan_words_canonical_mul32_ok s0 21 hs0_spec.1 hb0
            intro j hj x0 x1 x2 x3 hx0 hx1 hx2 hx3
            exact hall j (by omega) x0 x1 x2 x3
              (by rw [hs0_spec.2 _ (by omega)]; exact hx0)
              (by rw [hs0_spec.2 _ (by omega)]; exact hx1)
              (by rw [hs0_spec.2 _ (by omega)]; exact hx2)
              (by rw [hs0_spec.2 _ (by omega)]; exact hx3)
          · exact ih (Std.Usize.wrapping_add st 1#usize) (by omega) (by omega) hr i (by omega) hi2 q' hq'
  have hq21 : AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES = 21#usize := by
    unfold AspisV2.aspis_r1_cost_probe.f5w24_format.QUERIES; rfl
  rw [hq21] at hscan
  intro i hi
  exact hloop 21 0#usize (by decide) (by simp) hscan i (by simp) hi

theorem canonical_scan_f5_c1c2_canon (proof openings : Slice U8) (off_op off_nd : Usize)
    (ho : AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_OPENINGS = Result.ok off_op)
    (hn : AspisV2.aspis_r1_cost_probe.f5w24_format.OFF_NODES = Result.ok off_nd)
    (hsub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) proof
      { start := off_op, «end» := off_nd } = Result.ok openings)
    (hscan : AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 proof =
      Result.ok (core.result.Result.Ok ())) :
    C1C2LeavesCanon openings := by
  have hpeel : ∀ {α β : Type} (x : Result α) (f : α → Result β) (y : β),
      (x >>= f) = Result.ok y → ∃ a, x = Result.ok a ∧ f a = Result.ok y := by
    intro α β x f y hxy
    cases hx : x with
    | vis _ _ => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_vis] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_div] at hxy; exact absurd hxy (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hx] at hxy; simp only [Bind.bind, Aeneas.Std.bind_ok] at hxy; exact ⟨a, rfl, hxy⟩
  unfold AspisV2.aspis_r1_cost_probe.f5w24_format.canonical_scan_f5 at hscan
  obtain ⟨_, _, hscan⟩ := hpeel _ _ _ hscan
  obtain ⟨_, _, hscan⟩ := hpeel _ _ _ hscan
  obtain ⟨_, _, hscan⟩ := hpeel _ _ _ hscan
  obtain ⟨b, _, hscan⟩ := hpeel _ _ _ hscan
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hscan; cases hscan
  · simp only [↓reduceIte] at hscan
    obtain ⟨_, _, hscan⟩ := hpeel _ _ _ hscan
    rw [ho] at hscan; simp only [Aeneas.Std.bind_ok] at hscan
    obtain ⟨_, _, hscan⟩ := hpeel _ _ _ hscan
    obtain ⟨b1, _, hscan⟩ := hpeel _ _ _ hscan
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hscan; cases hscan
    · simp only [↓reduceIte] at hscan
      rw [hn] at hscan; simp only [Aeneas.Std.bind_ok] at hscan
      rw [hsub] at hscan; simp only [Aeneas.Std.bind_ok] at hscan
      exact canonical_scan_f5_loop_c1c2_canon openings hscan

#print axioms projected_f5_eq_of_inverses_canon
#print axioms checked_geometry_f5_inverses_canon
#print axioms line_sums_half_g_loop0_eq_of_canon
#print axioms canonical_scan_f5_folded_canon
#print axioms canonical_scan_f5_c1c2_canon

end V2.NKRefine.Pin9VerifierScan
