import nkwallet.arith.Pin9ProverArith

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

namespace V2.NKWallet.Arith.Pin9ProverScan
open Aeneas Aeneas.Std V2.NKWallet.Arith.Pin9ProverArith
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem p_u64_eq :
    AspisV2ProverPin8.aspis_core.field.quintic.P_U64 = AspisV2Prover.aspis_core.field.quintic.P_U64 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.P_U64 AspisV2Prover.aspis_core.field.quintic.P_U64; rfl

private theorem p_u64_val : AspisV2Prover.aspis_core.field.quintic.P_U64.val = 2147483647 := by
  unfold AspisV2Prover.aspis_core.field.quintic.P_U64; rfl

private theorem fold_eq :
    AspisV2ProverPin8.aspis_core.field.quintic.fold_m31 = AspisV2Prover.aspis_core.field.quintic.fold_m31 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.fold_m31 AspisV2Prover.aspis_core.field.quintic.fold_m31
  rw [p_u64_eq]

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

private theorem field_P_val : AspisV2Prover.aspis_core.field.P.val = 2147483647 := by
  unfold AspisV2Prover.aspis_core.field.P; rfl

/-! ### 1. `projected_f5` & `checked_geometry_f5` canonicality -/

theorem Quintic_mul_m31_canon
    (self : AspisV2Prover.aspis_core.field.quintic.Quintic) (rhs : AspisV2Prover.aspis_core.field.M31) :
    ∃ q, AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_m31 self rhs = Result.ok q ∧
      ∀ i < 5, (q.val[i]?.getD 0#u32).val < 2147483647 := by
  unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_m31
  obtain ⟨a0, ha0, _⟩ := arr_idx_ok self 0#usize (by decide)
  obtain ⟨a1, ha1, _⟩ := arr_idx_ok self 1#usize (by decide)
  obtain ⟨a2, ha2, _⟩ := arr_idx_ok self 2#usize (by decide)
  obtain ⟨a3, ha3, _⟩ := arr_idx_ok self 3#usize (by decide)
  obtain ⟨a4, ha4, _⟩ := arr_idx_ok self 4#usize (by decide)
  simp only [ha0, ha1, ha2, ha3, ha4, Aeneas.Std.lift, Aeneas.Std.bind_ok]
  obtain ⟨z0, hz0, _, cz0⟩ := red1_pin9_ok _; rw [hz0]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨z1, hz1, _, cz1⟩ := red1_pin9_ok _; rw [hz1]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨z2, hz2, _, cz2⟩ := red1_pin9_ok _; rw [hz2]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨z3, hz3, _, cz3⟩ := red1_pin9_ok _; rw [hz3]; simp only [Aeneas.Std.bind_ok]
  obtain ⟨z4, hz4, _, cz4⟩ := red1_pin9_ok _; rw [hz4]; simp only [Aeneas.Std.bind_ok]
  refine ⟨Array.make 5#usize [z0, z1, z2, z3, z4], rfl, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact cz0
  | 1, _ => exact cz1
  | 2, _ => exact cz2
  | 3, _ => exact cz3
  | 4, _ => exact cz4

private theorem m31_mul_canon (a b : AspisV2Prover.aspis_core.field.M31) :
    ∃ z, AspisV2Prover.aspis_core.field.M31.mul a b = Result.ok z ∧ z.val < 2147483647 := by
  have hfold : ∀ (u : Std.U64),
      (Std.U64.wrapping_add (u &&& UScalar.cast .U64 AspisV2Prover.aspis_core.field.P)
        (Std.U64.wrapping_shr u 31#u32)).val = u.val % 2147483648 + u.val / 2147483648 ∧
      (Std.U64.wrapping_add (u &&& UScalar.cast .U64 AspisV2Prover.aspis_core.field.P)
        (Std.U64.wrapping_shr u 31#u32)).val ≤ 10737418238 := by
    intro u
    have hu := u.hBounds; change u.val < 18446744073709551616 at hu
    have hp64 : (UScalar.cast .U64 AspisV2Prover.aspis_core.field.P).val = 2147483647 := by
      rw [U32.cast_U64_val_eq, field_P_val]
    have hand : (u &&& UScalar.cast .U64 AspisV2Prover.aspis_core.field.P).val = u.val % 2147483648 := by
      rw [UScalar.val_and, hp64]; change u.val &&& (2 ^ 31 - 1) = u.val % 2 ^ 31
      exact Nat.and_two_pow_sub_one_eq_mod u.val 31
    have hshr : (Std.U64.wrapping_shr u 31#u32).val = u.val / 2147483648 := by
      change (u.bv.ushiftRight (31 % 64)).toNat = _
      rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have hval : (Std.U64.wrapping_add (u &&& UScalar.cast .U64 AspisV2Prover.aspis_core.field.P)
        (Std.U64.wrapping_shr u 31#u32)).val = u.val % 2147483648 + u.val / 2147483648 := by
      rw [u64_add_val_of_lt, hand, hshr]; rw [hand, hshr]; omega
    exact ⟨hval, by omega⟩
  unfold AspisV2Prover.aspis_core.field.M31.mul AspisV2Prover.aspis_core.field.reduce_u64
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  set u := Std.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)
  set x1 := Std.U64.wrapping_add (u &&& UScalar.cast .U64 AspisV2Prover.aspis_core.field.P) (Std.U64.wrapping_shr u 31#u32)
  set x2 := Std.U64.wrapping_add (x1 &&& UScalar.cast .U64 AspisV2Prover.aspis_core.field.P) (Std.U64.wrapping_shr x1 31#u32)
  have hx1 : x1.val ≤ 10737418238 := (hfold u).2
  have hx2_eq : x2.val = x1.val % 2147483648 + x1.val / 2147483648 := (hfold x1).1
  have hx2 : x2.val < 2 * 2147483647 := by omega
  have hx3 : (UScalar.cast .U32 x2).val = x2.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change x2.val < 4294967296; omega)
  have hp32 : AspisV2Prover.aspis_core.field.P.val = 2147483647 := field_P_val
  split_ifs with hge
  · refine ⟨Std.U32.wrapping_sub (UScalar.cast .U32 x2) AspisV2Prover.aspis_core.field.P, by simp only [Aeneas.Std.bind_ok], ?_⟩
    rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def, hx3, hp32]
    have hge' : 2147483647 ≤ x2.val := by
      have : AspisV2Prover.aspis_core.field.P.val ≤ (UScalar.cast .U32 x2).val := hge; omega
    change (x2.val + (4294967296 - 2147483647)) % 4294967296 < 2147483647
    omega
  · refine ⟨UScalar.cast .U32 x2, by simp only [Aeneas.Std.bind_ok], ?_⟩
    have hlt' : (UScalar.cast .U32 x2).val < AspisV2Prover.aspis_core.field.P.val := lt_of_not_ge hge
    omega

/-- Predicate: every 5-tuple in `geo.inverses` has all 5 M31 entries `< P`. -/
def InversesCanon (geo : AspisV2Prover.f5w24_one_tx.QueryGeometryF5) : Prop :=
  ∀ a ∈ geo.inverses.val, ∀ j < 5, (a.val[j]?.getD 0#u32).val < 2147483647

theorem projected_f5_eq_of_inverses_canon
    (w : Array AspisV2Prover.aspis_core.field.quintic.Quintic 21#usize)
    (geo : AspisV2Prover.f5w24_one_tx.QueryGeometryF5)
    (hgeo : InversesCanon geo) :
    AspisV2ProverPin8.f5w24_one_tx.projected_f5 w geo =
      AspisV2Prover.f5w24_one_tx.projected_f5 w geo := by
  have hquarter_eq : AspisV2ProverPin8.weights.QUARTER =
      AspisV2Prover.weights.QUARTER := by
    unfold AspisV2ProverPin8.weights.QUARTER AspisV2Prover.weights.QUARTER; rfl
  have hquarter_le : AspisV2Prover.weights.QUARTER.val ≤ 1073741823 := by
    unfold AspisV2Prover.weights.QUARTER; decide
  have hm31_mul_eq : AspisV2ProverPin8.aspis_core.field.M31.mul = AspisV2Prover.aspis_core.field.M31.mul := by
    have hr : AspisV2ProverPin8.aspis_core.field.reduce_u64 = AspisV2Prover.aspis_core.field.reduce_u64 := by
      have hp : AspisV2ProverPin8.aspis_core.field.P = AspisV2Prover.aspis_core.field.P := by
        unfold AspisV2ProverPin8.aspis_core.field.P AspisV2Prover.aspis_core.field.P; rfl
      unfold AspisV2ProverPin8.aspis_core.field.reduce_u64 AspisV2Prover.aspis_core.field.reduce_u64; rw [hp]
    unfold AspisV2ProverPin8.aspis_core.field.M31.mul AspisV2Prover.aspis_core.field.M31.mul; rw [hr]
  have hbody : ∀ iter circle line,
      AspisV2ProverPin8.f5w24_one_tx.projected_f5_loop.body w geo iter circle line =
        AspisV2Prover.f5w24_one_tx.projected_f5_loop.body w geo iter circle line := by
    intro iter circle line
    unfold AspisV2ProverPin8.f5w24_one_tx.projected_f5_loop.body
      AspisV2Prover.f5w24_one_tx.projected_f5_loop.body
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
        cases ha : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array AspisV2Prover.aspis_core.field.M31 5#usize)) geo.inverses i with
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
            obtain ⟨r, hr9, cr⟩ := Quintic_mul_m31_canon q AspisV2Prover.weights.QUARTER
            have hr7 : AspisV2Prover.aspis_core.field.quintic.Quintic.mul_m31 q AspisV2Prover.weights.QUARTER = Result.ok r := by
              rw [← Quintic_mul_m31_eq_of_rhs_lt q _ hquarter_le]; exact hr9
            obtain ⟨ixiy, hixiy, cixiy⟩ := m31_mul_canon ix iy
            simp only [hr9, hr7, hixiy, Aeneas.Std.bind_ok]
            have hmul_c : ∀ (m : AspisV2Prover.aspis_core.field.M31), m.val < 2147483647 →
                AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_m31 r m =
                  AspisV2Prover.aspis_core.field.quintic.Quintic.mul_m31 r m := fun m hm =>
              Quintic_mul_m31_eq_of_lt r m (fun k hk =>
                Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (cr k hk)) (Nat.le_of_lt hm)) (by decide))
            rw [hmul_c iy ciy, hmul_c ix cix, hmul_c ixiy cixiy, hmul_c lz clz]
  unfold AspisV2ProverPin8.f5w24_one_tx.projected_f5
    AspisV2Prover.f5w24_one_tx.projected_f5
  dsimp only
  have hloop_inst : ∀ iter c l,
      AspisV2ProverPin8.f5w24_one_tx.projected_f5_loop iter w geo c l =
        AspisV2Prover.f5w24_one_tx.projected_f5_loop iter w geo c l := by
    intro iter c l
    unfold AspisV2ProverPin8.f5w24_one_tx.projected_f5_loop
      AspisV2Prover.f5w24_one_tx.projected_f5_loop
    congr 1; funext ⟨it, ci, li⟩; exact hbody it ci li
  have hq : AspisV2ProverPin8.f5w24_format.QUERIES = AspisV2Prover.f5w24_format.QUERIES := by
    unfold AspisV2ProverPin8.f5w24_format.QUERIES AspisV2Prover.f5w24_format.QUERIES; rfl
  have hz : AspisV2ProverPin8.aspis_core.field.quintic.Quintic.ZERO = AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO := by
    unfold AspisV2ProverPin8.aspis_core.field.quintic.Quintic.ZERO AspisV2Prover.aspis_core.field.quintic.Quintic.ZERO; rfl
  rw [hq, hz, hloop_inst]

private theorem checked_geometry_closure3_canon (d : AspisV2Prover.aspis_core.field.M31) (s : Slice U8)
    (v : AspisV2Prover.aspis_core.field.M31)
    (h : AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call
      () (d, s) = Result.ok (core.result.Result.Ok v)) :
    v.val < 2147483647 := by
  unfold AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_3.Insts.CoreOpsFunctionFnPairM31Shared0SliceU8ResultM31Error.call at h
  simp only [Aeneas.Std.uncurry] at h
  cases htf : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s with
  | vis _ _ => rw [htf] at h; simp only [Aeneas.Std.bind_vis] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
  | div => rw [htf] at h; simp only [Aeneas.Std.bind_div] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_div)
  | ret r =>
    rw [htf] at h; simp only [Aeneas.Std.bind_ok] at h
    cases r with
    | Err _ =>
      simp only [core.result.Result.map_err,
        AspisV2Prover.f5w24_one_tx.checked_geometry_f5.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once,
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
        cases hm : AspisV2Prover.aspis_core.field.M31.mul (core.num.U32.from_le_bytes arr) d with
        | vis _ _ => rw [hm] at h; simp only [Aeneas.Std.bind_vis] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_vis)
        | div => rw [hm] at h; simp only [Aeneas.Std.bind_div] at h; exact absurd h (Ne.symm Aeneas.Std.ok_not_div)
        | ret m =>
          rw [hm] at h; simp only [Aeneas.Std.bind_ok] at h
          cases hne : core.cmp.PartialEq.ne.trait_default AspisV2Prover.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m AspisV2Prover.aspis_core.field.M31.ONE with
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
    (geo : AspisV2Prover.f5w24_one_tx.QueryGeometryF5)
    (h : AspisV2Prover.f5w24_one_tx.checked_geometry_f5 queries hints =
      Result.ok (core.result.Result.Ok geo)) :
    InversesCanon geo := by
  have hpeel : ∀ {α β : Type} (m : Result α) (f : α → Result β) (b : β),
      (m >>= f) = Result.ok b → ∃ a, m = Result.ok a ∧ f a = Result.ok b := by
    intro α β m f b hmf
    cases hm : m with
    | vis _ _ => rw [hm] at hmf; simp only [Bind.bind, Aeneas.Std.bind_vis] at hmf; exact absurd hmf (Ne.symm Aeneas.Std.ok_not_vis)
    | div => rw [hm] at hmf; simp only [Bind.bind, Aeneas.Std.bind_div] at hmf; exact absurd hmf (Ne.symm Aeneas.Std.ok_not_div)
    | ret a => rw [hm] at hmf; simp only [Bind.bind, Aeneas.Std.bind_ok] at hmf; exact ⟨a, rfl, hmf⟩
  have hbrk : ∀ (r : core.result.Result Never AspisV2Prover.verifier.Error),
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        AspisV2Prover.f5w24_one_tx.QueryGeometryF5
        (core.convert.FromSame AspisV2Prover.verifier.Error) r >>= Result.ok) =
        Result.ok (core.result.Result.Ok geo) → False := by
    intro r h
    cases r with
    | Ok x => exact x.casesOn
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        Bind.bind, Aeneas.Std.bind_ok, Result.ok.injEq] at h
      cases h
  have hloop : ∀ (chunks : List (Slice U8)) (rem : Slice U8) (cnt : Usize)
      (invs : alloc.vec.Vec (Array AspisV2Prover.aspis_core.field.M31 5#usize))
      (lz : alloc.vec.Vec AspisV2Prover.aspis_core.field.M31),
      (∀ a ∈ invs.val, ∀ j < 5, (a.val[j]?.getD 0#u32).val < 2147483647) →
      AspisV2Prover.f5w24_one_tx.checked_geometry_f5_loop
        { iter := { chunks, remainder := rem }, count := cnt } queries invs lz =
        Result.ok (core.result.Result.Ok geo) →
      InversesCanon geo := by
    intro chunks
    induction chunks with
    | nil =>
      intro rem cnt invs lz hinv hr
      unfold AspisV2Prover.f5w24_one_tx.checked_geometry_f5_loop at hr
      rw [loop] at hr; dsimp only at hr
      conv at hr => lhs; arg 1; unfold AspisV2Prover.f5w24_one_tx.checked_geometry_f5_loop.body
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
      unfold AspisV2Prover.f5w24_one_tx.checked_geometry_f5_loop at hr
      rw [loop] at hr; dsimp only at hr
      conv at hr => lhs; arg 1; unfold AspisV2Prover.f5w24_one_tx.checked_geometry_f5_loop.body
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
  unfold AspisV2Prover.f5w24_one_tx.checked_geometry_f5 at h
  have hgb : AspisV2Prover.f5w24_format.GEOMETRY_BYTES = Result.ok 420#usize := by
    unfold AspisV2Prover.f5w24_format.GEOMETRY_BYTES
      AspisV2Prover.f5w24_format.QUERIES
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
      ∀ (k : Usize) (v : AspisV2Prover.aspis_core.field.quintic.Quintic),
        AspisV2Prover.f5w24_weights.field_f s1 k = Result.ok v →
        ∀ l < 5, (v.val[l]?.getD 0#u32).val < 2147483647

theorem line_sums_half_g_loop0_loop0_eq_of_canon
    (lxu lyu : Std.U64) (hlx : lxu.val < 2147483647) (hly : lyu.val < 2147483647)
    (v0 v1 v2 v3 : AspisV2Prover.aspis_core.field.quintic.Quintic)
    (hv0 : ∀ l < 5, (v0.val[l]?.getD 0#u32).val < 2147483647)
    (hv1 : ∀ l < 5, (v1.val[l]?.getD 0#u32).val < 2147483647)
    (hv2 : ∀ l < 5, (v2.val[l]?.getD 0#u32).val < 2147483647)
    (hv3 : ∀ l < 5, (v3.val[l]?.getD 0#u32).val < 2147483647)
    (o0 o1 o2 o3 : Array Std.U32 5#usize) (l : Usize) :
    AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0_loop0 v0 v1 v2 v3 lxu lyu o0 o1 o2 o3 l =
      AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0_loop0 v0 v1 v2 v3 lxu lyu o0 o1 o2 o3 l := by
  have hbody_eq : ∀ o0' o1' o2' o3' ll,
      AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0_loop0.body lxu lyu v0 v1 v2 v3 o0' o1' o2' o3' ll =
        AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0_loop0.body lxu lyu v0 v1 v2 v3 o0' o1' o2' o3' ll := by
    intro o0' o1' o2' o3' ll
    unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0_loop0.body
      AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0_loop0.body
    rw [p_u64_eq, fold_eq]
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
      have hi6 : (Std.U64.wrapping_mul (Std.U64.wrapping_sub (Std.U64.wrapping_add a0 AspisV2Prover.aspis_core.field.quintic.P_U64) a1) lxu).val < 2 * 2147483647 * 2147483647 := by
        have h1 : (Std.U64.wrapping_add a0 AspisV2Prover.aspis_core.field.quintic.P_U64).val = a0.val + 2147483647 := by
          rw [u64_add_val_of_lt, p_u64_val]; rw [p_u64_val]; omega
        have h2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add a0 AspisV2Prover.aspis_core.field.quintic.P_U64) a1).val = a0.val + 2147483647 - a1.val := by
          rw [u64_sub_val_of_le, h1]; omega
        rw [u64_mul_val_of_lt, h2]
        · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (show a0.val + 2147483647 - a1.val ≤ 2 * 2147483647 - 1 by omega) (Nat.le_of_lt hlx)) (by decide)
        · rw [h2]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (show a0.val + 2147483647 - a1.val ≤ 2 * 2147483647 - 1 by omega) (Nat.le_of_lt hlx)) (by decide)
      have hi9 : (Std.U64.wrapping_mul (Std.U64.wrapping_sub (Std.U64.wrapping_add a3 AspisV2Prover.aspis_core.field.quintic.P_U64) a2) lyu).val < 2 * 2147483647 * 2147483647 := by
        have h1 : (Std.U64.wrapping_add a3 AspisV2Prover.aspis_core.field.quintic.P_U64).val = a3.val + 2147483647 := by
          rw [u64_add_val_of_lt, p_u64_val]; rw [p_u64_val]; omega
        have h2 : (Std.U64.wrapping_sub (Std.U64.wrapping_add a3 AspisV2Prover.aspis_core.field.quintic.P_U64) a2).val = a3.val + 2147483647 - a2.val := by
          rw [u64_sub_val_of_le, h1]; omega
        rw [u64_mul_val_of_lt, h2]
        · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (show a3.val + 2147483647 - a2.val ≤ 2 * 2147483647 - 1 by omega) (Nat.le_of_lt hly)) (by decide)
        · rw [h2]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (show a3.val + 2147483647 - a2.val ≤ 2 * 2147483647 - 1 by omega) (Nat.le_of_lt hly)) (by decide)
      obtain ⟨fa, hfa, hfa_val, _⟩ := fold_m31_ok _
      rw [hfa]; simp only [Aeneas.Std.bind_ok]
      obtain ⟨fb, hfb, hfb_val, _⟩ := fold_m31_ok _
      rw [hfb]; simp only [Aeneas.Std.bind_ok]
      have hfa_lt : fa.val < 4 * 2147483647 := by omega
      have hfb_lt : fb.val < 4 * 2147483647 := by omega
      have h2p : (Std.U64.wrapping_mul 2#u64 AspisV2Prover.aspis_core.field.quintic.P_U64).val = 2 * 2147483647 := by
        rw [u64_mul_val_of_lt, p_u64_val]; rfl; rw [p_u64_val]; decide
      have h4p : (Std.U64.wrapping_mul 4#u64 AspisV2Prover.aspis_core.field.quintic.P_U64).val = 4 * 2147483647 := by
        rw [u64_mul_val_of_lt, p_u64_val]; rfl; rw [p_u64_val]; decide
      rw [red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
          red1_eq_of_lt _ (by rw [u64_add_val_of_lt] <;> omega),
          red1_eq_of_lt _ (by
            have h1 : (Std.U64.wrapping_add u (Std.U64.wrapping_mul 2#u64 AspisV2Prover.aspis_core.field.quintic.P_U64)).val = u.val + 2 * 2147483647 := by
              rw [u64_add_val_of_lt, h2p]; rw [h2p]; omega
            rw [u64_sub_val_of_le, h1] <;> omega),
          red1_eq_of_lt _ (by
            have h1 : (Std.U64.wrapping_add fa (Std.U64.wrapping_mul 4#u64 AspisV2Prover.aspis_core.field.quintic.P_U64)).val = fa.val + 4 * 2147483647 := by
              rw [u64_add_val_of_lt, h4p]; rw [h4p]; omega
            rw [u64_sub_val_of_le, h1] <;> omega)]
    · rfl
  have hrec : ∀ (steps : ℕ) (o0' o1' o2' o3' : Array Std.U32 5#usize) (ll : Usize),
      5 - ll.val = steps →
      AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0_loop0 v0 v1 v2 v3 lxu lyu o0' o1' o2' o3' ll =
        AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0_loop0 v0 v1 v2 v3 lxu lyu o0' o1' o2' o3' ll := by
    intro steps
    induction steps with
    | zero =>
      intro o0' o1' o2' o3' ll hll
      have hge : ¬ ll < 5#usize := Nat.not_lt.mpr (by simp only [UScalar.ofNatCore_val_eq]; omega)
      unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0_loop0
        AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0_loop0
      rw [loop, loop]
      simp only [AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0_loop0.body,
        AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0_loop0.body,
        hge, ↓reduceIte, Aeneas.Std.bind_ok]
    | succ steps ih =>
      intro o0' o1' o2' o3' ll hll
      have hll5 : ll.val < 5 := by omega
      have hlt : ll < 5#usize := hll5
      have hll1 : (Std.Usize.wrapping_add ll 1#usize).val = ll.val + 1 := usize_add_val ll 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      have hok : ∃ r0 r1 r2 r3,
          AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0_loop0.body lxu lyu v0 v1 v2 v3 o0' o1' o2' o3' ll =
            Result.ok (ControlFlow.cont (v0, v1, v2, v3, r0, r1, r2, r3, Std.Usize.wrapping_add ll 1#usize)) := by
        rw [← hbody_eq]
        unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0_loop0.body
        rw [fold_eq]
        obtain ⟨x0, hx0, _⟩ := arr_idx_ok v0 ll hll5; obtain ⟨x1, hx1, _⟩ := arr_idx_ok v1 ll hll5
        obtain ⟨x2, hx2, _⟩ := arr_idx_ok v2 ll hll5; obtain ⟨x3, hx3, _⟩ := arr_idx_ok v3 ll hll5
        simp only [hlt, ↓reduceIte, hx0, hx1, hx2, hx3, Aeneas.Std.lift, Aeneas.Std.bind_ok]
        obtain ⟨_, hfa, _, _⟩ := fold_m31_ok _; rw [hfa]; simp only [Aeneas.Std.bind_ok]
        obtain ⟨_, hfb, _, _⟩ := fold_m31_ok _; rw [hfb]; simp only [Aeneas.Std.bind_ok]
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
      unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0_loop0
        AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0_loop0
      rw [loop, loop]; dsimp only
      rw [hbody_eq, hstep, Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
      exact ih r0 r1 r2 r3 (Std.Usize.wrapping_add ll 1#usize) (by omega)
  exact hrec (5 - l.val) o0 o1 o2 o3 l rfl

private theorem format_consts_val :
    AspisV2Prover.f5w24_format.C1_LEAF_BYTES = Result.ok 512#usize ∧
    AspisV2Prover.f5w24_format.C2_LEAF_BYTES = Result.ok 160#usize ∧
    AspisV2Prover.f5w24_format.FOLDED_LEAF_BYTES = Result.ok 160#usize ∧
    AspisV2Prover.f5w24_one_tx.line_sums_half_g.FOLDED_OFF = Result.ok 736#usize ∧
    AspisV2Prover.f5w24_format.OPENING_BYTES = Result.ok 928#usize := by
  have hc1p : AspisV2Prover.f5w24_format.C1_POINT_BYTES = Result.ok 128#usize := by
    unfold AspisV2Prover.f5w24_format.C1_POINT_BYTES
      AspisV2Prover.f5w24_format.BASE_COLS AspisV2Prover.f5w24_format.F_BYTES
    rw [usize_mul_ok 27#usize 4#usize 108#usize (by decide) (by decide), Aeneas.Std.bind_ok]
    exact usize_add_ok 108#usize 20#usize 128#usize (by decide) (by decide)
  have hc1 : AspisV2Prover.f5w24_format.C1_LEAF_BYTES = Result.ok 512#usize := by
    unfold AspisV2Prover.f5w24_format.C1_LEAF_BYTES
    rw [hc1p, Aeneas.Std.bind_ok]
    exact usize_mul_ok 4#usize 128#usize 512#usize (by decide) (by decide)
  have hc2p : AspisV2Prover.f5w24_format.C2_POINT_BYTES = Result.ok 40#usize := by
    unfold AspisV2Prover.f5w24_format.C2_POINT_BYTES AspisV2Prover.f5w24_format.F_BYTES
    exact usize_mul_ok 2#usize 20#usize 40#usize (by decide) (by decide)
  have hc2 : AspisV2Prover.f5w24_format.C2_LEAF_BYTES = Result.ok 160#usize := by
    unfold AspisV2Prover.f5w24_format.C2_LEAF_BYTES
    rw [hc2p, Aeneas.Std.bind_ok]
    exact usize_mul_ok 4#usize 40#usize 160#usize (by decide) (by decide)
  have hfl : AspisV2Prover.f5w24_format.FOLDED_LEAF_BYTES = Result.ok 160#usize := by
    unfold AspisV2Prover.f5w24_format.FOLDED_LEAF_BYTES AspisV2Prover.f5w24_format.G_BYTES
    exact usize_mul_ok 4#usize 40#usize 160#usize (by decide) (by decide)
  have hfo : AspisV2Prover.f5w24_one_tx.line_sums_half_g.FOLDED_OFF = Result.ok 736#usize := by
    unfold AspisV2Prover.f5w24_one_tx.line_sums_half_g.FOLDED_OFF
    rw [hc1, hc2]; simp only [Aeneas.Std.bind_ok]
    rw [usize_add_ok 512#usize 160#usize 672#usize (by decide) (by decide), Aeneas.Std.bind_ok]
    exact usize_add_ok 672#usize 64#usize 736#usize (by decide) (by decide)
  have hob : AspisV2Prover.f5w24_format.OPENING_BYTES = Result.ok 928#usize := by
    unfold AspisV2Prover.f5w24_format.OPENING_BYTES
    rw [hc1, hc2, hfl]; simp only [Aeneas.Std.bind_ok]
    rw [usize_add_ok 512#usize 160#usize 672#usize (by decide) (by decide), Aeneas.Std.bind_ok]
    rw [usize_add_ok 672#usize 32#usize 704#usize (by decide) (by decide), Aeneas.Std.bind_ok]
    rw [usize_add_ok 704#usize 32#usize 736#usize (by decide) (by decide), Aeneas.Std.bind_ok]
    rw [usize_add_ok 736#usize 160#usize 896#usize (by decide) (by decide), Aeneas.Std.bind_ok]
    exact usize_add_ok 896#usize 32#usize 928#usize (by decide) (by decide)
  exact ⟨hc1, hc2, hfl, hfo, hob⟩

theorem line_sums_half_g_loop0_eq_of_canon
    (openings : Slice U8) (queries : Array Std.U32 21#usize)
    (geo : AspisV2Prover.f5w24_one_tx.QueryGeometryF5) (half_idx : Usize)
    (hopen : FoldedLeavesCanon openings) (hgeo : InversesCanon geo)
    (terms : Array (Array AspisV2Prover.aspis_core.field.quintic.Quintic 21#usize) 5#usize) (i : Usize) :
    AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0 openings queries geo half_idx terms i =
      AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0 openings queries geo half_idx terms i := by
  have hbody : ∀ t ii,
      AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0.body openings queries geo half_idx t ii =
        AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0.body openings queries geo half_idx t ii := by
    intro t ii
    unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0.body
      AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0.body
    have hq_eq : AspisV2ProverPin8.f5w24_format.QUERIES = AspisV2Prover.f5w24_format.QUERIES := by
      unfold AspisV2ProverPin8.f5w24_format.QUERIES AspisV2Prover.f5w24_format.QUERIES; rfl
    have hob_eq : AspisV2ProverPin8.f5w24_format.OPENING_BYTES = AspisV2Prover.f5w24_format.OPENING_BYTES := by
      unfold AspisV2ProverPin8.f5w24_format.OPENING_BYTES AspisV2Prover.f5w24_format.OPENING_BYTES
        AspisV2ProverPin8.f5w24_format.C1_LEAF_BYTES AspisV2Prover.f5w24_format.C1_LEAF_BYTES
        AspisV2ProverPin8.f5w24_format.C2_LEAF_BYTES AspisV2Prover.f5w24_format.C2_LEAF_BYTES
        AspisV2ProverPin8.f5w24_format.C1_POINT_BYTES AspisV2Prover.f5w24_format.C1_POINT_BYTES
        AspisV2ProverPin8.f5w24_format.C2_POINT_BYTES AspisV2Prover.f5w24_format.C2_POINT_BYTES
        AspisV2ProverPin8.f5w24_format.FOLDED_LEAF_BYTES AspisV2Prover.f5w24_format.FOLDED_LEAF_BYTES
        AspisV2ProverPin8.f5w24_format.BASE_COLS AspisV2Prover.f5w24_format.BASE_COLS
        AspisV2ProverPin8.f5w24_format.F_BYTES AspisV2Prover.f5w24_format.F_BYTES
        AspisV2ProverPin8.f5w24_format.G_BYTES AspisV2Prover.f5w24_format.G_BYTES; rfl
    have hfo_eq : AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g.FOLDED_OFF =
        AspisV2Prover.f5w24_one_tx.line_sums_half_g.FOLDED_OFF := by
      unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g.FOLDED_OFF
        AspisV2Prover.f5w24_one_tx.line_sums_half_g.FOLDED_OFF
        AspisV2ProverPin8.f5w24_format.C1_LEAF_BYTES AspisV2Prover.f5w24_format.C1_LEAF_BYTES
        AspisV2ProverPin8.f5w24_format.C2_LEAF_BYTES AspisV2Prover.f5w24_format.C2_LEAF_BYTES
        AspisV2ProverPin8.f5w24_format.C1_POINT_BYTES AspisV2Prover.f5w24_format.C1_POINT_BYTES
        AspisV2ProverPin8.f5w24_format.C2_POINT_BYTES AspisV2Prover.f5w24_format.C2_POINT_BYTES
        AspisV2ProverPin8.f5w24_format.BASE_COLS AspisV2Prover.f5w24_format.BASE_COLS
        AspisV2ProverPin8.f5w24_format.F_BYTES AspisV2Prover.f5w24_format.F_BYTES; rfl
    have hfl_eq : AspisV2ProverPin8.f5w24_format.FOLDED_LEAF_BYTES =
        AspisV2Prover.f5w24_format.FOLDED_LEAF_BYTES := by
      unfold AspisV2ProverPin8.f5w24_format.FOLDED_LEAF_BYTES
        AspisV2Prover.f5w24_format.FOLDED_LEAF_BYTES
        AspisV2ProverPin8.f5w24_format.G_BYTES AspisV2Prover.f5w24_format.G_BYTES; rfl
    have hff_eq : AspisV2ProverPin8.f5w24_weights.field_f = AspisV2Prover.f5w24_weights.field_f := by
      unfold AspisV2ProverPin8.f5w24_weights.field_f AspisV2Prover.f5w24_weights.field_f; rfl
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
        cases hv0 : AspisV2Prover.f5w24_weights.field_f s1 half_idx with
        | vis _ _ => exact bind_vis_eq _ _ _ _
        | div => exact bind_div_eq _ _
        | ret v0 =>
          simp only [Aeneas.Std.bind_ok]
          cases hv1 : AspisV2Prover.f5w24_weights.field_f s1 (Std.Usize.wrapping_add 2#usize half_idx) with
          | vis _ _ => exact bind_vis_eq _ _ _ _
          | div => exact bind_div_eq _ _
          | ret v1 =>
            simp only [Aeneas.Std.bind_ok]
            cases hv2 : AspisV2Prover.f5w24_weights.field_f s1 (Std.Usize.wrapping_add 4#usize half_idx) with
            | vis _ _ => exact bind_vis_eq _ _ _ _
            | div => exact bind_div_eq _ _
            | ret v2 =>
              simp only [Aeneas.Std.bind_ok]
              cases hv3 : AspisV2Prover.f5w24_weights.field_f s1 (Std.Usize.wrapping_add 6#usize half_idx) with
              | vis _ _ => exact bind_vis_eq _ _ _ _
              | div => exact bind_div_eq _ _
              | ret v3 =>
                simp only [Aeneas.Std.bind_ok]
                cases ha : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array AspisV2Prover.aspis_core.field.M31 5#usize)) geo.inverses ii with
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
                    unfold AspisV2Prover.f5w24_format.QUERIES at hlt; exact hlt
                  have cv0 := hopen ii hlt21 s1 hs1 half_idx v0 hv0
                  have cv1 := hopen ii hlt21 s1 hs1 (Std.Usize.wrapping_add 2#usize half_idx) v1 hv1
                  have cv2 := hopen ii hlt21 s1 hs1 (Std.Usize.wrapping_add 4#usize half_idx) v2 hv2
                  have cv3 := hopen ii hlt21 s1 hs1 (Std.Usize.wrapping_add 6#usize half_idx) v3 hv3
                  simp only [hlx, hly, Aeneas.Std.bind_ok]
                  rw [line_sums_half_g_loop0_loop0_eq_of_canon _ _ clx cly v0 v1 v2 v3 cv0 cv1 cv2 cv3]
                  rfl
    · rfl
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g_loop0
    AspisV2Prover.f5w24_one_tx.line_sums_half_g_loop0
  congr 1; funext ⟨t, ii⟩; exact hbody t ii


#print axioms projected_f5_eq_of_inverses_canon
#print axioms checked_geometry_f5_inverses_canon
#print axioms line_sums_half_g_loop0_eq_of_canon

end V2.NKWallet.Arith.Pin9ProverScan
