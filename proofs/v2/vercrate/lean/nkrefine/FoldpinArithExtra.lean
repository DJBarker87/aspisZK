import nkrefine.Pin9VerifierArith

/-!
# VERCRATE-FULL Extra Field-Layer Lemmas (`FoldpinArithExtra`)

Re-exports the crate-discharged `Quintic`, `Decic`, `M31`, `DenseDot`, `ScalarDot`, and
`DenseDotGF` refinement lemmas in `namespace V2.NKRefine.Pin9VerifierArith`, preserving
FOLDPIN's downstream interface wherever signatures remain compatible and recording the
crate-backed accumulator relations (`PreparedRel`, `DenseDotRel`, `ScalarDotRel`,
`DenseDotGFRel`).
-/

namespace V2.NKRefine.Pin9VerifierArith
open Aeneas Aeneas.Std
open V2.NKRefine.CrateVerifierEq V2.NKRefine.CrateFieldBridge
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-! ### `Quintic` additive, scalar, power, packing, and circle-map lemmas -/

theorem Quintic_add_eq_of_canon (a b : AspisV2.aspis_core.field.quintic.Quintic)
    (ha : CanonF a) (hb : CanonF b) :
    ∃ z : AspisV2.aspis_core.field.quintic.Quintic,
      AspisV2Pin8.aspis_core.field.quintic.Quintic.add a b = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.Quintic.add a b = Result.ok z ∧
      CanonF z := by
  obtain ⟨heq, z, hz, hc⟩ := CrateFieldBridge.Quintic_add_eq_of_canon a b
    ((canonF_iff_canon5 a).mp ha) ((canonF_iff_canon5 b).mp hb)
  exact ⟨z, hz, by rw [← heq, hz], (canonF_iff_canon5 z).mpr hc⟩

theorem Quintic_add_canon (a b : AspisV2.aspis_core.field.quintic.Quintic)
    (ha : CanonF a) (hb : CanonF b) :
    ∃ z : AspisV2.aspis_core.field.quintic.Quintic,
      AspisV2.aspis_core.field.quintic.Quintic.add a b = Result.ok z ∧ CanonF z := by
  obtain ⟨z, _, h5, hc⟩ := Quintic_add_eq_of_canon a b ha hb
  exact ⟨z, h5, hc⟩

theorem Quintic_sub_eq_of_canon (a b : AspisV2.aspis_core.field.quintic.Quintic)
    (ha : CanonF a) (hb : CanonF b) :
    ∃ z : AspisV2.aspis_core.field.quintic.Quintic,
      AspisV2Pin8.aspis_core.field.quintic.Quintic.sub a b = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.Quintic.sub a b = Result.ok z ∧
      CanonF z := by
  obtain ⟨heq, z, hz, hc⟩ := CrateFieldBridge.Quintic_sub_eq_of_canon a b
    ((canonF_iff_canon5 a).mp ha) ((canonF_iff_canon5 b).mp hb)
  exact ⟨z, hz, by rw [← heq, hz], (canonF_iff_canon5 z).mpr hc⟩

theorem Quintic_add_m31_eq_of_canon (a : AspisV2.aspis_core.field.quintic.Quintic)
    (c : Std.U32) (ha : CanonF a) (hc : c.val < 2147483647) :
    ∃ z : AspisV2.aspis_core.field.quintic.Quintic,
      AspisV2Pin8.aspis_core.field.quintic.Quintic.add_m31 a c = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.Quintic.add_m31 a c = Result.ok z ∧
      CanonF z := by
  obtain ⟨heq, z, hz, hcz⟩ := CrateFieldBridge.Quintic_add_m31_eq_of_canon a c
    ((canonF_iff_canon5 a).mp ha) hc
  exact ⟨z, hz, by rw [← heq, hz], (canonF_iff_canon5 z).mpr hcz⟩

theorem Quintic_from_m31_eq_of_canon (v : AspisV2.aspis_core.field.M31)
    (hv : v.val < 2147483647) :
    ∃ z : AspisV2.aspis_core.field.quintic.Quintic,
      AspisV2Pin8.aspis_core.field.quintic.Quintic.from_m31 v = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.Quintic.from_m31 v = Result.ok z ∧
      CanonF z := by
  obtain ⟨heq, z, hz, hcz⟩ := CrateFieldBridge.Quintic_from_m31_eq_of_canon v hv
  exact ⟨z, hz, by rw [← heq, hz], (canonF_iff_canon5 z).mpr hcz⟩

theorem Quintic_pow5_eq_of_canon (a : AspisV2.aspis_core.field.quintic.Quintic) (ha : CanonF a) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5 a =
      AspisV2.aspis_core.field.quintic.Quintic.pow5 a :=
  (CrateFieldBridge.Quintic_pow5_eq_of_canon a ((canonF_iff_canon5 a).mp ha)).1

theorem Quintic_pow5_canon (a : AspisV2.aspis_core.field.quintic.Quintic) (ha : CanonF a) :
    ∃ z : AspisV2.aspis_core.field.quintic.Quintic,
      AspisV2Pin8.aspis_core.field.quintic.Quintic.pow5 a = Result.ok z ∧ CanonF z := by
  obtain ⟨_, z, hz, hcz⟩ := CrateFieldBridge.Quintic_pow5_eq_of_canon a ((canonF_iff_canon5 a).mp ha)
  exact ⟨z, hz, (canonF_iff_canon5 z).mpr hcz⟩

/-! ### `Quintic.mul_m31` and `Decic.mul_m31` (including relaxed-input bound for `projected_f5`) -/

private theorem reduce_u32_eq_of_lt (x : Std.U32) (hx : x.val < 2147483647) :
    SolmathFields.m31.M31.reduce (UScalar.cast .U64 x) = Result.ok x := by
  obtain ⟨r, hr, hlt, hmod⟩ := SolmathFields.Correct.reduce_correct (UScalar.cast .U64 x)
  have h1 := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast, U32.cast_U64_val_eq, Nat.mod_eq_of_lt hx] at h1
  have heq : r = x := by apply UScalar.val_eq_imp; exact h1
  rw [hr, heq]

theorem Quintic_mul_m31_eq_of_lt
    (self : AspisV2.aspis_core.field.quintic.Quintic) (rhs : AspisV2.aspis_core.field.M31)
    (hrhs : rhs.val < 2147483647)
    (h : ∀ i < 5, (self.val[i]?.getD 0#u32).val * rhs.val < 2147483647 * 2147483648) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 self rhs =
      AspisV2.aspis_core.field.quintic.Quintic.mul_m31 self rhs := by
  unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31
    AspisV2.aspis_core.field.quintic.Quintic.mul_m31
  rw [eq_crate_m31_M31_reduce, eq_crate_quintic_Quintic_mul_m31]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  rw [reduce_u32_eq_of_lt rhs hrhs]
  unfold SolmathFields.quintic.Quintic.mul_m31
  obtain ⟨a0, ha0, ga0⟩ := arr5_idx_ok self 0#usize (by decide)
  obtain ⟨a1, ha1, ga1⟩ := arr5_idx_ok self 1#usize (by decide)
  obtain ⟨a2, ha2, ga2⟩ := arr5_idx_ok self 2#usize (by decide)
  obtain ⟨a3, ha3, ga3⟩ := arr5_idx_ok self 3#usize (by decide)
  obtain ⟨a4, ha4, ga4⟩ := arr5_idx_ok self 4#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at ga0 ga1 ga2 ga3 ga4
  simp only [ha0, ha1, ha2, ha3, ha4, Aeneas.Std.lift, Aeneas.Std.bind_ok,
    SolmathFields.Correct.cn_mul64]
  have hr : ∀ (ai : Std.U32), ai.val * rhs.val < 2147483647 * 2147483648 →
      SolmathFields.quintic.red1 (Std.U64.wrapping_mul (UScalar.cast .U64 ai) (UScalar.cast .U64 rhs)) =
        AspisV2.aspis_core.field.quintic.red1 (Std.U64.wrapping_mul (UScalar.cast .U64 ai) (UScalar.cast .U64 rhs)) := by
    intro ai hai
    rw [← eq_crate_quintic_red1]
    apply red1_eq_of_lt
    rw [u64_mul_val_of_lt, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
    · exact hai
    · rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]; omega
  have h0 := hr a0 (by have := h 0 (by decide); rw [ga0] at this; exact this)
  have h1 := hr a1 (by have := h 1 (by decide); rw [ga1] at this; exact this)
  have h2 := hr a2 (by have := h 2 (by decide); rw [ga2] at this; exact this)
  have h3 := hr a3 (by have := h 3 (by decide); rw [ga3] at this; exact this)
  have h4 := hr a4 (by have := h 4 (by decide); rw [ga4] at this; exact this)
  rw [h0, h1, h2, h3, h4]
  obtain ⟨z0, hz0, _, _⟩ := red1_pin9_ok (Std.U64.wrapping_mul (UScalar.cast .U64 a0) (UScalar.cast .U64 rhs))
  obtain ⟨z1, hz1, _, _⟩ := red1_pin9_ok (Std.U64.wrapping_mul (UScalar.cast .U64 a1) (UScalar.cast .U64 rhs))
  obtain ⟨z2, hz2, _, _⟩ := red1_pin9_ok (Std.U64.wrapping_mul (UScalar.cast .U64 a2) (UScalar.cast .U64 rhs))
  obtain ⟨z3, hz3, _, _⟩ := red1_pin9_ok (Std.U64.wrapping_mul (UScalar.cast .U64 a3) (UScalar.cast .U64 rhs))
  obtain ⟨z4, hz4, _, _⟩ := red1_pin9_ok (Std.U64.wrapping_mul (UScalar.cast .U64 a4) (UScalar.cast .U64 rhs))
  rw [eq_crate_quintic_red1] at hz0 hz1 hz2 hz3 hz4
  rw [h0] at hz0; rw [h1] at hz1; rw [h2] at hz2; rw [h3] at hz3; rw [h4] at hz4
  simp only [hz0, hz1, hz2, hz3, hz4, Aeneas.Std.bind_ok]

theorem Quintic_mul_m31_eq_of_rhs_lt
    (self : AspisV2.aspis_core.field.quintic.Quintic) (rhs : AspisV2.aspis_core.field.M31)
    (hrhs : rhs.val ≤ 1073741823) :
    AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 self rhs =
      AspisV2.aspis_core.field.quintic.Quintic.mul_m31 self rhs := by
  apply Quintic_mul_m31_eq_of_lt self rhs (by omega)
  intro i _
  have h1 := (self.val[i]?.getD 0#u32).hBounds
  change (self.val[i]?.getD 0#u32).val < 4294967296 at h1
  nlinarith

theorem Decic_mul_m31_eq_of_lt
    (self : AspisV2.aspis_core.field.decic.Decic) (rhs : AspisV2.aspis_core.field.M31)
    (hrhs : rhs.val < 2147483647)
    (hlo : ∀ i < 5, (self.lo.val[i]?.getD 0#u32).val * rhs.val < 2147483647 * 2147483648)
    (hhi : ∀ i < 5, (self.hi.val[i]?.getD 0#u32).val * rhs.val < 2147483647 * 2147483648) :
    AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31 self rhs =
      AspisV2.aspis_core.field.decic.Decic.mul_m31 self rhs := by
  unfold AspisV2Pin8.aspis_core.field.decic.Decic.mul_m31
    AspisV2.aspis_core.field.decic.Decic.mul_m31
  rw [eq_crate_decic_Decic_new, eq_crate_m31_M31_reduce, eq_crate_decic_Decic_mul_m31]
  unfold SolmathFields.decic.Decic.new SolmathFields.decic.Decic.mul_m31
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  rw [reduce_u32_eq_of_lt rhs hrhs]
  have hlo' : SolmathFields.quintic.Quintic.mul_m31 self.lo rhs =
      AspisV2.aspis_core.field.quintic.Quintic.mul_m31 self.lo rhs := by
    have he := Quintic_mul_m31_eq_of_lt self.lo rhs hrhs hlo
    unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 at he
    rw [eq_crate_m31_M31_reduce, eq_crate_quintic_Quintic_mul_m31] at he
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, reduce_u32_eq_of_lt rhs hrhs] at he
    cases hm : SolmathFields.quintic.Quintic.mul_m31 self.lo rhs with
    | ret q => rw [hm, Aeneas.Std.bind_ok] at he; exact he
    | vis e k => rw [hm] at he; cases e; simp [Bind.bind, Aeneas.Std.bind_vis] at he; exact he
    | div => rw [hm] at he; simp [Bind.bind, Aeneas.Std.bind_div] at he; exact he
  have hhi' : SolmathFields.quintic.Quintic.mul_m31 self.hi rhs =
      AspisV2.aspis_core.field.quintic.Quintic.mul_m31 self.hi rhs := by
    have he := Quintic_mul_m31_eq_of_lt self.hi rhs hrhs hhi
    unfold AspisV2Pin8.aspis_core.field.quintic.Quintic.mul_m31 at he
    rw [eq_crate_m31_M31_reduce, eq_crate_quintic_Quintic_mul_m31] at he
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, reduce_u32_eq_of_lt rhs hrhs] at he
    cases hm : SolmathFields.quintic.Quintic.mul_m31 self.hi rhs with
    | ret q => rw [hm, Aeneas.Std.bind_ok] at he; exact he
    | vis e k => rw [hm] at he; cases e; simp [Bind.bind, Aeneas.Std.bind_vis] at he; exact he
    | div => rw [hm] at he; simp [Bind.bind, Aeneas.Std.bind_div] at he; exact he
  simp only [Aeneas.Std.bind_ok, hlo', hhi']
  cases AspisV2.aspis_core.field.quintic.Quintic.mul_m31 self.lo rhs with
  | ret qlo =>
    simp only [Aeneas.Std.bind_ok]
    cases AspisV2.aspis_core.field.quintic.Quintic.mul_m31 self.hi rhs with
    | ret qhi => simp [Aeneas.Std.bind_ok]
    | vis e k => cases e; simp [Bind.bind, Aeneas.Std.bind_vis]
    | div => simp [Bind.bind, Aeneas.Std.bind_div]
  | vis e k => cases e; simp [Bind.bind, Aeneas.Std.bind_vis]
  | div => simp [Bind.bind, Aeneas.Std.bind_div]

/-! ### `Decic` arithmetic lemmas -/

theorem Decic_add_eq_of_canon (self rhs : AspisV2.aspis_core.field.decic.Decic)
    (h1 : CanonG self) (h2 : CanonG rhs) :
    ∃ z : AspisV2.aspis_core.field.decic.Decic,
      AspisV2Pin8.aspis_core.field.decic.Decic.add self rhs = Result.ok z ∧
      AspisV2.aspis_core.field.decic.Decic.add self rhs = Result.ok z ∧
      CanonG z := by
  obtain ⟨heq, z, hz, hc⟩ := CrateFieldBridge.Decic_add_eq_of_canon self rhs
    ((canonG_iff_refine_canonG self).mp h1) ((canonG_iff_refine_canonG rhs).mp h2)
  exact ⟨z, hz, by rw [← heq, hz], (canonG_iff_refine_canonG z).mpr hc⟩

theorem Decic_sub_eq_of_canon (self rhs : AspisV2.aspis_core.field.decic.Decic)
    (h1 : CanonG self) (h2 : CanonG rhs) :
    ∃ z : AspisV2.aspis_core.field.decic.Decic,
      AspisV2Pin8.aspis_core.field.decic.Decic.sub self rhs = Result.ok z ∧
      AspisV2.aspis_core.field.decic.Decic.sub self rhs = Result.ok z ∧
      CanonG z := by
  obtain ⟨heq, z, hz, hc⟩ := CrateFieldBridge.Decic_sub_eq_of_canon self rhs
    ((canonG_iff_refine_canonG self).mp h1) ((canonG_iff_refine_canonG rhs).mp h2)
  exact ⟨z, hz, by rw [← heq, hz], (canonG_iff_refine_canonG z).mpr hc⟩

theorem Decic_add_f_eq_of_canon (self : AspisV2.aspis_core.field.decic.Decic)
    (rhs : AspisV2.aspis_core.field.quintic.Quintic)
    (h1 : CanonG self) (h2 : CanonF rhs) :
    ∃ z : AspisV2.aspis_core.field.decic.Decic,
      AspisV2Pin8.aspis_core.field.decic.Decic.add_f self rhs = Result.ok z ∧
      AspisV2.aspis_core.field.decic.Decic.add_f self rhs = Result.ok z ∧
      CanonG z := by
  obtain ⟨heq, z, hz, hc⟩ := CrateFieldBridge.Decic_add_f_eq_of_canon self rhs
    ((canonG_iff_refine_canonG self).mp h1) ((canonF_iff_canon5 rhs).mp h2)
  exact ⟨z, hz, by rw [← heq, hz], (canonG_iff_refine_canonG z).mpr hc⟩

theorem Decic_sub_f_eq_of_canon (self : AspisV2.aspis_core.field.decic.Decic)
    (rhs : AspisV2.aspis_core.field.quintic.Quintic)
    (h1 : CanonG self) (h2 : CanonF rhs) :
    ∃ z : AspisV2.aspis_core.field.decic.Decic,
      AspisV2Pin8.aspis_core.field.decic.Decic.sub_f self rhs = Result.ok z ∧
      AspisV2.aspis_core.field.decic.Decic.sub_f self rhs = Result.ok z ∧
      CanonG z := by
  obtain ⟨heq, z, hz, hc⟩ := CrateFieldBridge.Decic_sub_f_eq_of_canon self rhs
    ((canonG_iff_refine_canonG self).mp h1) ((canonF_iff_canon5 rhs).mp h2)
  exact ⟨z, hz, by rw [← heq, hz], (canonG_iff_refine_canonG z).mpr hc⟩

theorem Decic_mul_eq_of_canon (self rhs : AspisV2.aspis_core.field.decic.Decic)
    (h1 : CanonG self) (h2 : CanonG rhs) :
    ∃ z : AspisV2.aspis_core.field.decic.Decic,
      AspisV2Pin8.aspis_core.field.decic.Decic.mul self rhs = Result.ok z ∧
      AspisV2.aspis_core.field.decic.Decic.mul self rhs = Result.ok z ∧
      CanonG z := by
  obtain ⟨heq, z, hz, hc⟩ := CrateFieldBridge.Decic_mul_eq_of_canon self rhs
    ((canonG_iff_refine_canonG self).mp h1) ((canonG_iff_refine_canonG rhs).mp h2)
  exact ⟨z, hz, by rw [← heq, hz], (canonG_iff_refine_canonG z).mpr hc⟩

theorem Decic_mul_add_eq_of_canon (self rhs add : AspisV2.aspis_core.field.decic.Decic)
    (h1 : CanonG self) (h2 : CanonG rhs) (h3 : CanonG add) :
    ∃ z : AspisV2.aspis_core.field.decic.Decic,
      AspisV2Pin8.aspis_core.field.decic.Decic.mul_add self rhs add = Result.ok z ∧
      AspisV2.aspis_core.field.decic.Decic.mul_add self rhs add = Result.ok z ∧
      CanonG z := by
  obtain ⟨heq, z, hz, hc⟩ := CrateFieldBridge.Decic_mul_add_eq_of_canon self rhs add
    ((canonG_iff_refine_canonG self).mp h1) ((canonG_iff_refine_canonG rhs).mp h2)
    ((canonG_iff_refine_canonG add).mp h3)
  exact ⟨z, hz, by rw [← heq, hz], (canonG_iff_refine_canonG z).mpr hc⟩

theorem Decic_mul_f_eq_of_canon (self : AspisV2.aspis_core.field.decic.Decic)
    (rhs : AspisV2.aspis_core.field.quintic.Quintic)
    (h1 : CanonG self) (h2 : CanonF rhs) :
    ∃ z : AspisV2.aspis_core.field.decic.Decic,
      AspisV2Pin8.aspis_core.field.decic.Decic.mul_f self rhs = Result.ok z ∧
      AspisV2.aspis_core.field.decic.Decic.mul_f self rhs = Result.ok z ∧
      CanonG z := by
  obtain ⟨heq, z, hz, hc⟩ := CrateFieldBridge.Decic_mul_f_eq_of_canon self rhs
    ((canonG_iff_refine_canonG self).mp h1) ((canonF_iff_canon5 rhs).mp h2)
  exact ⟨z, hz, by rw [← heq, hz], (canonG_iff_refine_canonG z).mpr hc⟩

theorem Decic_mul_f_add_eq_of_canon (self : AspisV2.aspis_core.field.decic.Decic)
    (rhs : AspisV2.aspis_core.field.quintic.Quintic)
    (add : AspisV2.aspis_core.field.decic.Decic)
    (h1 : CanonG self) (h2 : CanonF rhs) (h3 : CanonG add) :
    ∃ z : AspisV2.aspis_core.field.decic.Decic,
      AspisV2Pin8.aspis_core.field.decic.Decic.mul_f_add self rhs add = Result.ok z ∧
      AspisV2.aspis_core.field.decic.Decic.mul_f_add self rhs add = Result.ok z ∧
      CanonG z := by
  obtain ⟨heq, z, hz, hc⟩ := CrateFieldBridge.Decic_mul_f_add_eq_of_canon self add rhs
    ((canonG_iff_refine_canonG self).mp h1) ((canonF_iff_canon5 rhs).mp h2)
    ((canonG_iff_refine_canonG add).mp h3)
  exact ⟨z, hz, by rw [← heq, hz], (canonG_iff_refine_canonG z).mpr hc⟩

/-! ### `DenseDot`, `ScalarDot`, and `DenseDotGF` relations -/

def DenseDotRel (n : ℕ) (d9 : AspisV2Pin8.aspis_core.field.quintic.DenseDot)
    (d5 : AspisV2.aspis_core.field.quintic.DenseDot) : Prop :=
  DenseDotRelC n d9 d5

theorem DenseDot_new_rel :
    ∃ d9 d5,
      AspisV2Pin8.aspis_core.field.quintic.DenseDot.new = Result.ok d9 ∧
      AspisV2.aspis_core.field.quintic.DenseDot.new = Result.ok d5 ∧
      DenseDotRel 0 d9 d5 :=
  DenseDot_new_relC

theorem DenseDot_push_rel {n : ℕ} (hn : n < 1000000)
    {d9 : AspisV2Pin8.aspis_core.field.quintic.DenseDot}
    {d5 : AspisV2.aspis_core.field.quintic.DenseDot}
    (hrel : DenseDotRel n d9 d5)
    {x y : AspisV2.aspis_core.field.quintic.Quintic} (hx : CanonF x) (hy : CanonF y) :
    ∃ d9' d5',
      AspisV2Pin8.aspis_core.field.quintic.DenseDot.push d9 x y = Result.ok d9' ∧
      AspisV2.aspis_core.field.quintic.DenseDot.push d5 x y = Result.ok d5' ∧
      DenseDotRel (n + 1) d9' d5' :=
  DenseDot_push_relC hn hrel x y ((canonF_iff_canon5 x).mp hx) ((canonF_iff_canon5 y).mp hy)

theorem DenseDot_finish_eq {n : ℕ}
    {d9 : AspisV2Pin8.aspis_core.field.quintic.DenseDot}
    {d5 : AspisV2.aspis_core.field.quintic.DenseDot}
    (hrel : DenseDotRel n d9 d5) :
    ∃ z : AspisV2.aspis_core.field.quintic.Quintic,
      AspisV2Pin8.aspis_core.field.quintic.DenseDot.finish d9 = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.DenseDot.finish d5 = Result.ok z ∧
      CanonF z := by
  obtain ⟨heq, z, hz, hc⟩ := DenseDot_finish_eqC hrel
  exact ⟨z, hz, by rw [← heq, hz], (canonF_iff_canon5 z).mpr hc⟩

def ScalarDotRel (d9 : AspisV2Pin8.aspis_core.field.quintic.ScalarDot)
    (d5 : AspisV2.aspis_core.field.quintic.ScalarDot) : Prop :=
  d9.count = d5.count ∧ ScalarDotRelC d9.count.val d9 d5

theorem ScalarDot_new_rel :
    ∃ d9 d5,
      AspisV2Pin8.aspis_core.field.quintic.ScalarDot.new = Result.ok d9 ∧
      AspisV2.aspis_core.field.quintic.ScalarDot.new = Result.ok d5 ∧
      d9.count = 0#usize ∧
      ScalarDotRel d9 d5 := by
  obtain ⟨d9, d5, h9, h5, v, inv9, inv5⟩ := ScalarDot_new_relC
  have hc9 : d9.count = 0#usize := by apply UScalar.val_eq_imp; exact inv9.1
  have hc5 : d5.count = 0#usize := by apply UScalar.val_eq_imp; exact inv5.1
  refine ⟨d9, d5, h9, h5, hc9, by rw [hc9, hc5], v, ?_, ?_⟩
  · rw [hc9]; exact inv9
  · rw [hc9]; exact inv5

theorem ScalarDot_push_rel
    {d9 : AspisV2Pin8.aspis_core.field.quintic.ScalarDot}
    {d5 : AspisV2.aspis_core.field.quintic.ScalarDot}
    (hrel : ScalarDotRel d9 d5)
    (hcnt : d9.count.val + 1 < 4294967296)
    {x : AspisV2.aspis_core.field.quintic.Quintic} {y : AspisV2.aspis_core.field.M31}
    (hx : CanonF x) (hy : y.val < 2147483647) :
    ∃ d9' d5',
      AspisV2Pin8.aspis_core.field.quintic.ScalarDot.push d9 x y = Result.ok d9' ∧
      AspisV2.aspis_core.field.quintic.ScalarDot.push d5 x y = Result.ok d5' ∧
      d9'.count.val = d9.count.val + 1 ∧
      ScalarDotRel d9' d5' := by
  obtain ⟨d9', d5', h9', h5', v', inv9', inv5'⟩ :=
    ScalarDot_push_relC hcnt hrel.2 x y ((canonF_iff_canon5 x).mp hx) hy
  have hc9' : d9'.count.val = d9.count.val + 1 := inv9'.1
  have hc5' : d5'.count.val = d9.count.val + 1 := inv5'.1
  have hce : d9'.count = d5'.count := by apply UScalar.val_eq_imp; omega
  refine ⟨d9', d5', h9', h5', hc9', hce, v', ?_, ?_⟩
  · rw [hc9']; exact inv9'
  · rw [hc9']; exact inv5'

theorem ScalarDot_finish_eq
    {d9 : AspisV2Pin8.aspis_core.field.quintic.ScalarDot}
    {d5 : AspisV2.aspis_core.field.quintic.ScalarDot}
    (hrel : ScalarDotRel d9 d5) :
    ∃ z : AspisV2.aspis_core.field.quintic.Quintic,
      AspisV2Pin8.aspis_core.field.quintic.ScalarDot.finish d9 = Result.ok z ∧
      AspisV2.aspis_core.field.quintic.ScalarDot.finish d5 = Result.ok z ∧
      CanonF z := by
  obtain ⟨heq, z, hz, hc⟩ := ScalarDot_finish_eqC hrel.2
  exact ⟨z, hz, by rw [← heq, hz], (canonF_iff_canon5 z).mpr hc⟩

end V2.NKRefine.Pin9VerifierArith
