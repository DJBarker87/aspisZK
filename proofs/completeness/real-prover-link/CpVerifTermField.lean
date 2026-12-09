import PlatformWord
import CpLinkVerifyFieldBridge
import CpLinkVerifySemantic
import AspisSemanticModelInputs
import AspisSemanticPublicScanCalls
import AspisSemanticPublicCanonical
import AspisSemanticPublicFrontierCanonical

/-! # Cross-Emission Terminal Field & Canonical-Public Foundation (`CpVerifTermField`)

Foundation module for proving `hTerminal` (and its reverse direction) between `ProverAspis`
(native `*_literal` build) and `AspisX1` (`solana-sbf` `*_factored`/`*_windowed`/`*_mask_basis`
build):

1. Exact field abstraction / injectivity connecting `PVQM31.absQM31` and
   `AspisRefine.absQM31` across `trQM31`, plus totality + exact-tower homomorphisms for
   `ProverAspis` `M31`/`QM31` operations (`add`, `sub`, `mul`, `square`, `mul_m31`, `lift_m31`).
2. `trSelectors`, `trOpenings`, `trCopyResult`, `trCopyVariant` and their exact inverses.
3. `CanonSemanticPublic` / `CanonPublic`: canonicality of all `M31` fields of `r0.Public.semantic`,
   extracted unconditionally from `r0.Public.public_bytes pub = ok (.Ok out)` (both PA and X1).

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace CpVerif

open Aeneas Aeneas.Std Result
open AspisV8R15.ExactTowerBase
open CpLink.VerifyBridge

/-! ## 1. Field Abstraction, Injectivity, and `ProverAspis` Totality -/

theorem canonM31_iff (x : U32) :
    PVQM31.CanonM31 x ↔ AspisRefine.CanonM31 x := Iff.rfl

theorem canonCM31_iff (x : ProverAspis.aspis_core.field.CM31) :
    PVQM31.CanonCM31 x ↔ AspisRefine.CanonCM31 (trCM31 x) := Iff.rfl

theorem canonQM31_iff (x : ProverAspis.aspis_core.field.QM31) :
    PVQM31.CanonQM31 x ↔ AspisRefine.CanonQM31 (trQM31 x) := Iff.rfl

theorem absQM31_inj_x1 (x y : AspisX1.aspis_core.field.QM31)
    (hx : AspisRefine.CanonQM31 x) (hy : AspisRefine.CanonQM31 y)
    (heq : AspisRefine.absQM31 x = AspisRefine.absQM31 y) : x = y := by
  have h1 : x.c0.a = y.c0.a := AspisRefine.absM31_injective_on x.c0.a y.c0.a hx.1.1 hy.1.1 (by
    have := congrArg (fun q : QM31Exact => q.1.1) heq; exact this)
  have h2 : x.c0.b = y.c0.b := AspisRefine.absM31_injective_on x.c0.b y.c0.b hx.1.2 hy.1.2 (by
    have := congrArg (fun q : QM31Exact => q.1.2) heq; exact this)
  have h3 : x.c1.a = y.c1.a := AspisRefine.absM31_injective_on x.c1.a y.c1.a hx.2.1 hy.2.1 (by
    have := congrArg (fun q : QM31Exact => q.2.1) heq; exact this)
  have h4 : x.c1.b = y.c1.b := AspisRefine.absM31_injective_on x.c1.b y.c1.b hx.2.2 hy.2.2 (by
    have := congrArg (fun q : QM31Exact => q.2.2) heq; exact this)
  cases x with | mk xc0 xc1 =>
  cases y with | mk yc0 yc1 =>
  cases xc0; cases yc0; cases xc1; cases yc1
  simp only at h1 h2 h3 h4
  subst h1; subst h2; subst h3; subst h4; rfl

theorem trQM31_eq_of_abs (x : ProverAspis.aspis_core.field.QM31)
    (y : AspisX1.aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x) (hy : AspisRefine.CanonQM31 y)
    (heq : PVQM31.absQM31 x = AspisRefine.absQM31 y) : trQM31 x = y :=
  absQM31_inj_x1 (trQM31 x) y (canonQM31_tr x hx) hy (by rw [absQM31_tr, heq])

theorem pa_qm31_eq_of_abs (x y : ProverAspis.aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x) (hy : PVQM31.CanonQM31 y)
    (heq : PVQM31.absQM31 x = PVQM31.absQM31 y) : x = y :=
  trQM31_inj (absQM31_inj_x1 (trQM31 x) (trQM31 y) (canonQM31_tr x hx) (canonQM31_tr y hy)
    (by rw [absQM31_tr, absQM31_tr, heq]))

def untrCM31 (x : AspisX1.aspis_core.field.CM31) : ProverAspis.aspis_core.field.CM31 :=
  ⟨x.a, x.b⟩

def untrQM31 (x : AspisX1.aspis_core.field.QM31) : ProverAspis.aspis_core.field.QM31 :=
  ⟨untrCM31 x.c0, untrCM31 x.c1⟩

theorem trQM31_untrQM31 (x : AspisX1.aspis_core.field.QM31) : trQM31 (untrQM31 x) = x := by
  cases x with | mk c0 c1 => cases c0; cases c1; rfl

theorem untrQM31_trQM31 (x : ProverAspis.aspis_core.field.QM31) : untrQM31 (trQM31 x) = x := by
  cases x with | mk c0 c1 => cases c0; cases c1; rfl

theorem array_ext_v {α : Type _} {n : Usize} {a b : Array α n}
    (h : ∀ j : Fin n.val, a.val[j.val]'(by rw [a.property]; exact j.isLt) =
      b.val[j.val]'(by rw [b.property]; exact j.isLt)) : a = b :=
  array_eq_of_val_eq_l (List.ext_getElem (by rw [a.property, b.property]) fun i hi1 _ =>
    h ⟨i, by rw [← a.property]; exact hi1⟩)

theorem mapArray_eq_of_abs {n : Usize}
    (a : Array ProverAspis.aspis_core.field.QM31 n)
    (b : Array AspisX1.aspis_core.field.QM31 n)
    (ha : ∀ j : Fin n.val, PVQM31.CanonQM31 (a.val[j.val]'(by rw [a.property]; exact j.isLt)))
    (hb : ∀ j : Fin n.val, AspisRefine.CanonQM31 (b.val[j.val]'(by rw [b.property]; exact j.isLt)))
    (heq : ∀ j : Fin n.val,
      PVQM31.absQM31 (a.val[j.val]'(by rw [a.property]; exact j.isLt)) =
      AspisRefine.absQM31 (b.val[j.val]'(by rw [b.property]; exact j.isLt))) :
    mapArray trQM31 a = b := by
  apply array_ext_v
  intro j
  simp only [mapArray_val, List.getElem_map]
  exact trQM31_eq_of_abs _ _ (ha j) (hb j) (heq j)

theorem arrayAt_eq_getElem {α : Type _} {n : Usize} (a : Array α n) (j : Fin n.val) :
    AspisRefine.Semantic.arrayAt a j = a.val[j.val]'(by rw [a.property]; exact j.isLt) := rfl

theorem arrayAt_mapArray {α β : Type _} {n : Usize} (f : α → β) (a : Array α n) (j : Fin n.val) :
    AspisRefine.Semantic.arrayAt (mapArray f a) j = f (AspisRefine.Semantic.arrayAt a j) := by
  simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]

theorem array_index_usize_eq {α : Type _} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  simp [Array.index_usize, hi]

theorem array_update_eq {α : Type _} {n : Usize} (a : Array α n) (i : Usize) (v : α) (hi : i.val < n.val) :
    ∃ a', Array.update a i v = ok a' ∧
      ∀ j : Fin n.val,
        a'.val[j.val]'(by rw [a'.property]; exact j.isLt) =
          if j.val = i.val then v else a.val[j.val]'(by rw [a.property]; exact j.isLt) := by
  obtain ⟨a', ha', ha'v⟩ := wp_to_ok_l (Array.update_spec a i v (by simpa [a.property] using hi))
  refine ⟨a', ha', fun j => ?_⟩
  have hval : a'.val = a.val.set i.val v := by simpa [Array.set] using congrArg Array.val ha'v
  have hilen : i.val < a.val.length := by rw [a.property]; exact hi
  by_cases hji : j.val = i.val
  · simp [hval, hji, hilen]
  · simp [hval, hji]

theorem pa_m31_add_refines (a b : U32) (ha : PVQM31.CanonM31 a) (hb : PVQM31.CanonM31 b) :
    ∃ c : U32, ProverAspis.aspis_core.field.M31.add a b = ok c ∧
      PVQM31.CanonM31 c ∧ AspisRefine.absM31 c = AspisRefine.absM31 a + AspisRefine.absM31 b := by
  obtain ⟨c, hc, cc, ec⟩ := AspisRefine.m31_add_refines a b ha hb
  rw [← pa_m31_add_eq_x1] at hc
  exact ⟨c, hc, cc, ec⟩

theorem pa_qm31_add_refines (x y : ProverAspis.aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x) (hy : PVQM31.CanonQM31 y) :
    ∃ z : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_core.field.QM31.add x y = ok z ∧
      PVQM31.CanonQM31 z ∧
      PVQM31.absQM31 z = PVQM31.absQM31 x + PVQM31.absQM31 y := by
  obtain ⟨z, hz, cz, ez⟩ := PVQM31.qm31_add_refines x y hx hy
  exact ⟨z, hz, cz, ez⟩

theorem pa_qm31_sub_refines (x y : ProverAspis.aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x) (hy : PVQM31.CanonQM31 y) :
    ∃ z : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_core.field.QM31.sub x y = ok z ∧
      PVQM31.CanonQM31 z ∧
      PVQM31.absQM31 z = PVQM31.absQM31 x - PVQM31.absQM31 y := by
  obtain ⟨z, hz, cz, ez⟩ := PVQM31.qm31_sub_refines x y hx hy
  exact ⟨z, hz, cz, ez⟩

theorem pa_qm31_mul_refines (x y : ProverAspis.aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x) (hy : PVQM31.CanonQM31 y) :
    ∃ z : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_core.field.QM31.mul x y = ok z ∧
      PVQM31.CanonQM31 z ∧
      PVQM31.absQM31 z = PVQM31.absQM31 x * PVQM31.absQM31 y := by
  obtain ⟨z, hz, cz, ez⟩ := PVQM31.qm31_mul_refines x y hx hy
  exact ⟨z, hz, cz, ez⟩

theorem pa_qm31_square_refines (x : ProverAspis.aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x) :
    ∃ z : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_core.field.QM31.square x = ok z ∧
      PVQM31.CanonQM31 z ∧
      PVQM31.absQM31 z = PVQM31.absQM31 x * PVQM31.absQM31 x := by
  obtain ⟨z, hz, cz, ez⟩ := PVQM31.qm31_square_refines x hx
  exact ⟨z, hz, cz, by simpa [sq] using ez⟩

theorem pa_qm31_mul_m31_refines (x : ProverAspis.aspis_core.field.QM31) (s : U32)
    (hx : PVQM31.CanonQM31 x) (hs : PVQM31.CanonM31 s) :
    ∃ z : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_core.field.QM31.mul_m31 x s = ok z ∧
      PVQM31.CanonQM31 z ∧
      PVQM31.absQM31 z = PVQM31.absQM31 x * AspisRefine.Semantic.semanticBase s := by
  obtain ⟨z2, hz2, cz2, ez2⟩ := AspisRefine.qm31_mul_m31_refines (trQM31 x) s (canonQM31_tr x hx) hs
  rw [pa_qm31_mul_m31_eq_x1] at hz2
  cases hpa : ProverAspis.aspis_core.field.QM31.mul_m31 x s with
  | vis e k => rw [hpa] at hz2; simp [mapRes] at hz2
  | div => rw [hpa] at hz2; simp [mapRes] at hz2
  | ret z1 =>
    rw [hpa, mapRes_ok] at hz2
    have hzeq := ok_inj_l hz2
    subst hzeq
    refine ⟨z1, rfl, cz2, ?_⟩
    rw [← absQM31_tr, ez2, absQM31_tr]
    rfl

theorem pa_copy_lift_m31_refines (v : U32) (hv : PVQM31.CanonM31 v) :
    ∃ z : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.lift_m31 v = ok z ∧
      PVQM31.CanonQM31 z ∧
      PVQM31.absQM31 z = AspisRefine.Semantic.semanticBase v := by
  refine ⟨⟨⟨v, 0#u32⟩, ⟨0#u32, 0#u32⟩⟩, ?_, ?_, ?_⟩
  · simp [ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.lift_m31,
      ProverAspis.aspis_core.field.CM31.from_m31, ProverAspis.aspis_core.field.QM31.from_cm31,
      ProverAspis.aspis_core.field.M31.ZERO, ProverAspis.aspis_core.field.CM31.ZERO]
  · refine ⟨⟨hv, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
  · change (⟨⟨(v.val : M31Exact), (0 : M31Exact)⟩, ⟨(0 : M31Exact), (0 : M31Exact)⟩⟩ : QM31Exact) =
      AspisRefine.Semantic.semanticBase v
    rfl

theorem pa_sem_lift_m31_refines (v : U32) (hv : PVQM31.CanonM31 v) :
    ∃ z : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 v = ok z ∧
      PVQM31.CanonQM31 z ∧
      PVQM31.absQM31 z = AspisRefine.Semantic.semanticBase v := by
  refine ⟨⟨⟨v, 0#u32⟩, ⟨0#u32, 0#u32⟩⟩, ?_, ?_, ?_⟩
  · simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31,
      ProverAspis.aspis_core.field.CM31.from_m31, ProverAspis.aspis_core.field.QM31.from_cm31,
      ProverAspis.aspis_core.field.M31.ZERO, ProverAspis.aspis_core.field.CM31.ZERO]
  · refine ⟨⟨hv, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
  · change (⟨⟨(v.val : M31Exact), (0 : M31Exact)⟩, ⟨(0 : M31Exact), (0 : M31Exact)⟩⟩ : QM31Exact) =
      AspisRefine.Semantic.semanticBase v
    rfl

theorem semanticBase_eq_natCast (v : U32) :
    AspisRefine.Semantic.semanticBase v = (v.val : QM31Exact) := by
  change (⟨⟨(v.val : M31Exact), 0⟩, 0⟩ : QM31Exact) = (v.val : QM31Exact)
  induction v.val with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.cast_succ]
    rw [← ih]
    rfl

/-! ## 2. Cross-Emission Translations for Selectors, Openings, and Copy Outputs -/

def trSelectors
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) :
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors :=
  { high := mapArray trQM31 s.high, low := mapArray trQM31 s.low }

def trOpenings
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) :
    AspisX1.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings :=
  { z := mapArray trQM31 o.z
    succ_z := mapArray trQM31 o.succ_z
    xor12_z := mapArray trQM31 o.xor12_z }

def trCopyVariant :
    ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1 →
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledVariantV1
  | .PrivateTransfer => .PrivateTransfer
  | .Withdrawal => .Withdrawal

def trCopyResult
    (c : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledCopyTerminalV1) :
    AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.PoolV1PairForestCompiledCopyTerminalV1 :=
  { residual := trQM31 c.residual, active := trQM31 c.active }

def CanonSelectors
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) : Prop :=
  (∀ j : Fin 64, PVQM31.CanonQM31 (s.high.val[j.val]'(by rw [s.high.property]; exact j.isLt))) ∧
  (∀ j : Fin 16, PVQM31.CanonQM31 (s.low.val[j.val]'(by rw [s.low.property]; exact j.isLt)))

def CanonOpenings
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) : Prop :=
  (∀ j : Fin 16, PVQM31.CanonQM31 (o.z.val[j.val]'(by rw [o.z.property]; exact j.isLt))) ∧
  (∀ j : Fin 16, PVQM31.CanonQM31 (o.succ_z.val[j.val]'(by rw [o.succ_z.property]; exact j.isLt))) ∧
  (∀ j : Fin 16, PVQM31.CanonQM31 (o.xor12_z.val[j.val]'(by rw [o.xor12_z.property]; exact j.isLt)))

theorem absSelectors_tr_high
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) (j : Fin 64) :
    (AspisRefine.Semantic.absSelectors (trSelectors s)).high j =
      PVQM31.absQM31 (s.high.val[j.val]'(by rw [s.high.property]; exact j.isLt)) := by
  simp only [AspisRefine.Semantic.absSelectors, trSelectors, AspisRefine.Semantic.arrayAt,
    mapArray_val, List.getElem_map, absQM31_tr]

theorem absSelectors_tr_low
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) (j : Fin 16) :
    (AspisRefine.Semantic.absSelectors (trSelectors s)).low j =
      PVQM31.absQM31 (s.low.val[j.val]'(by rw [s.low.property]; exact j.isLt)) := by
  simp only [AspisRefine.Semantic.absSelectors, trSelectors, AspisRefine.Semantic.arrayAt,
    mapArray_val, List.getElem_map, absQM31_tr]

theorem pa_selectors_row_refines
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (hs : CanonSelectors s) (row : Usize) (hrow : row.val < 1024) :
    ∃ q : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s row = ok q ∧
      PVQM31.CanonQM31 q ∧
      PVQM31.absQM31 q = R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) ⟨row.val, hrow⟩ := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row
  have hshr : (Usize.wrapping_shr row 4#u32).val = row.val / 16 := by
    have := PlatformWord.usize_wrapping_shr_val row 4#u32 (by decide)
    simpa using this
  have hand : (row &&& 15#usize).val = row.val % 16 := by
    let fifteen : Usize := 15#usize
    change (row.bv &&& fifteen.bv).toNat = row.bv.toNat % 16
    rw [BitVec.toNat_and]
    have h15 : fifteen.bv.toNat = 15 := rfl
    change row.bv.toNat &&& fifteen.bv.toNat = row.bv.toNat % 16
    rw [h15]
    simpa using Nat.and_two_pow_sub_one_eq_mod row.bv.toNat 4
  have hhi_lt : row.val / 16 < 64 := by omega
  have hlo_lt : row.val % 16 < 16 := by omega
  have hidx_hi : Array.index_usize s.high (Usize.wrapping_shr row 4#u32) =
      ok (s.high.val[row.val / 16]'(by rw [s.high.property]; simpa using hhi_lt)) := by
    simp [Array.index_usize, hshr, hhi_lt]
  have hidx_lo : Array.index_usize s.low (row &&& 15#usize) =
      ok (s.low.val[row.val % 16]'(by rw [s.low.property]; simpa using hlo_lt)) := by
    simp [Array.index_usize, hand, hlo_lt]
  simp only [lift, bind_ok, hidx_hi, hidx_lo]
  obtain ⟨q, hq, cq, eq⟩ := pa_qm31_mul_refines _ _
    (hs.1 ⟨row.val / 16, hhi_lt⟩) (hs.2 ⟨row.val % 16, hlo_lt⟩)
  refine ⟨q, hq, cq, ?_⟩
  rw [eq]
  unfold R0P.copySelectorRow
  rw [absSelectors_tr_high s ⟨row.val / 16, hhi_lt⟩,
      absSelectors_tr_low s ⟨row.val % 16, hlo_lt⟩]

/-! ## 3. Canonicality of `r0.Public` Extracted from `r0.Public.public_bytes` -/

/-- All `M31` fields of a `SemanticPublic` are canonical (`< P`). -/
structure CanonSemanticPublic
    (p : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic) : Prop where
  anchor : ∀ j : Fin 8, PVQM31.CanonM31 (p.anchor.val[j.val]'(by rw [p.anchor.property]; exact j.isLt))
  nullifier : ∀ j : Fin 8, PVQM31.CanonM31 (p.nullifier.val[j.val]'(by rw [p.nullifier.property]; exact j.isLt))
  asset_id : PVQM31.CanonM31 p.asset_id
  recipient : ∀ r, p.recipient = some r →
    ∀ j : Fin 8, PVQM31.CanonM31 (r.val[j.val]'(by rw [r.property]; exact j.isLt))
  change : ∀ j : Fin 8, PVQM31.CanonM31 (p.change.val[j.val]'(by rw [p.change.property]; exact j.isLt))
  withdrawal_amount : PVQM31.CanonM31 (core.option.Option.unwrap_or p.withdrawal_amount 0#u32)
  frontier : ∀ k : Fin 20, ∀ j : Fin 8,
    PVQM31.CanonM31 ((p.transition.live_snapshot.frontier.val[k.val]'(by rw [p.transition.live_snapshot.frontier.property]; exact k.isLt)).val[j.val]'(by rw [(p.transition.live_snapshot.frontier.val[k.val]'(by rw [p.transition.live_snapshot.frontier.property]; exact k.isLt)).property]; exact j.isLt))
  next_root : ∀ j : Fin 8, PVQM31.CanonM31 (p.transition.candidate_afterstate.next_root.val[j.val]'(by rw [p.transition.candidate_afterstate.next_root.property]; exact j.isLt))
  next_frontier : ∀ k : Fin 20, ∀ j : Fin 8,
    PVQM31.CanonM31 ((p.transition.candidate_afterstate.next_frontier.val[k.val]'(by rw [p.transition.candidate_afterstate.next_frontier.property]; exact k.isLt)).val[j.val]'(by rw [(p.transition.candidate_afterstate.next_frontier.val[k.val]'(by rw [p.transition.candidate_afterstate.next_frontier.property]; exact k.isLt)).property]; exact j.isLt))

/-- `r0.Public.semantic` is identical across `ProverAspis` and `AspisX1`. -/
theorem pa_public_semantic_eq_x1
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) :
    ∃ sp,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub = ok sp ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic (trPublic pub) =
        ok (trSemanticPublic sp) := by
  cases pub with
  | Transfer p t =>
    exact ⟨_, rfl, rfl⟩
  | Withdrawal p t =>
    exact ⟨_, rfl, rfl⟩

/-- `CanonPublic pub` means the semantic projection of `pub` has all `M31` fields `< P`. -/
def CanonPublic
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) : Prop :=
  ∀ sp, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub = ok sp →
    CanonSemanticPublic sp

/-- Any `pub` accepted by `AspisX1...r0.Public.public_bytes` satisfies `CanonPublic pub`. -/
theorem canonPublic_of_x1_public_bytes
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (out : alloc.vec.Vec U8)
    (h : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes (trPublic pub) =
      ok (.Ok out)) :
    CanonPublic pub := by
  intro sp hsp
  cases pub with
  | Transfer p t =>
    have hsp_eq : sp = {
        variant := .PrivateTransfer
        pool := p.pool
        deployment_domain := p.deployment_domain
        anchor := p.anchor_root
        nullifier := p.nullifier
        asset_id := p.asset_id
        recipient := some p.recipient_commitment
        change := p.change_commitment
        withdrawal_amount := none
        fee_amount := p.fee_amount
        fee_payout_token_account := p.fee_payout_token_account
        delivery_digest := p.delivery_digest
        anchor_sequence := p.anchor_sequence
        destination := none
        transition := t } := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.private_public at hsp
      exact (ok_inj_l hsp).symm
    subst hsp_eq
    obtain ⟨⟨_, _, _, hanc⟩, ⟨_, _, _, hnul⟩, ⟨_, _, _, hass⟩, ⟨_, _, _, hrec⟩,
      ⟨_, _, _, hchg⟩, ⟨_, _, _, hfr⟩, ⟨_, _, _, hnr⟩, ⟨_, _, _, hnf⟩⟩ :=
      AspisRefine.Semantic.public_transfer_scan_calls (trTransferPublic p) (trLatePublic t) out h
    have hanc' := AspisRefine.Semantic.public_fields_canonical _ _ _ hanc
    have hnul' := AspisRefine.Semantic.public_fields_canonical _ _ _ hnul
    have hass' := AspisRefine.Semantic.public_fields_canonical _ _ _ hass
    have hrec' := AspisRefine.Semantic.public_fields_canonical _ _ _ hrec
    have hchg' := AspisRefine.Semantic.public_fields_canonical _ _ _ hchg
    have hfr' := AspisRefine.Semantic.public_frontier_canonical _ _ _ hfr
    have hnr' := AspisRefine.Semantic.public_fields_canonical _ _ _ hnr
    have hnf' := AspisRefine.Semantic.public_frontier_canonical _ _ _ hnf
    simp only [Array.to_slice, Slice.from_val, trTransferPublic, trLatePublic, trLiveSnapshot, trAfterstate] at hanc' hnul' hass' hrec' hchg' hfr' hnr' hnf'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; exact hanc' _ (List.getElem_mem _)
    · intro j; exact hnul' _ (List.getElem_mem _)
    · exact hass' p.asset_id (by simp [Array.make])
    · intro r hr j; cases hr; exact hrec' _ (List.getElem_mem _)
    · intro j; exact hchg' _ (List.getElem_mem _)
    · simp [core.option.Option.unwrap_or, PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
    · intro k j; exact hfr' ⟨k.val, k.isLt⟩ _ (List.getElem_mem _)
    · intro j; exact hnr' _ (List.getElem_mem _)
    · intro k j; exact hnf' ⟨k.val, k.isLt⟩ _ (List.getElem_mem _)
  | Withdrawal p t =>
    have hsp_eq : sp = {
        variant := .Withdrawal
        pool := p.pool
        deployment_domain := p.deployment_domain
        anchor := p.anchor_root
        nullifier := p.nullifier
        asset_id := p.asset_id
        recipient := none
        change := p.change_commitment
        withdrawal_amount := some p.amount
        fee_amount := p.fee_amount
        fee_payout_token_account := p.fee_payout_token_account
        delivery_digest := p.delivery_digest
        anchor_sequence := p.anchor_sequence
        destination := some p.destination_token_account
        transition := t } := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.withdrawal_public at hsp
      exact (ok_inj_l hsp).symm
    subst hsp_eq
    obtain ⟨⟨_, _, _, hanc⟩, ⟨_, _, _, hnul⟩, ⟨_, _, _, hass⟩, ⟨_, _, _, hchg⟩,
      ⟨_, _, _, hamt⟩, ⟨_, _, _, hfr⟩, ⟨_, _, _, hnr⟩, ⟨_, _, _, hnf⟩⟩ :=
      AspisRefine.Semantic.public_withdrawal_scan_calls (trWithdrawalPublic p) (trLatePublic t) out h
    have hanc' := AspisRefine.Semantic.public_fields_canonical _ _ _ hanc
    have hnul' := AspisRefine.Semantic.public_fields_canonical _ _ _ hnul
    have hass' := AspisRefine.Semantic.public_fields_canonical _ _ _ hass
    have hchg' := AspisRefine.Semantic.public_fields_canonical _ _ _ hchg
    have hamt' := AspisRefine.Semantic.public_fields_canonical _ _ _ hamt
    have hfr' := AspisRefine.Semantic.public_frontier_canonical _ _ _ hfr
    have hnr' := AspisRefine.Semantic.public_fields_canonical _ _ _ hnr
    have hnf' := AspisRefine.Semantic.public_frontier_canonical _ _ _ hnf
    simp only [Array.to_slice, Slice.from_val, trWithdrawalPublic, trLatePublic, trLiveSnapshot, trAfterstate] at hanc' hnul' hass' hchg' hamt' hfr' hnr' hnf'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; exact hanc' _ (List.getElem_mem _)
    · intro j; exact hnul' _ (List.getElem_mem _)
    · exact hass' p.asset_id (by simp [Array.make])
    · intro r hr; cases hr
    · intro j; exact hchg' _ (List.getElem_mem _)
    · exact hamt' p.amount (by simp [Array.make])
    · intro k j; exact hfr' ⟨k.val, k.isLt⟩ _ (List.getElem_mem _)
    · intro j; exact hnr' _ (List.getElem_mem _)
    · intro k j; exact hnf' ⟨k.val, k.isLt⟩ _ (List.getElem_mem _)

/-- Any `pub` accepted by `ProverAspis...r0.Public.public_bytes` satisfies `CanonPublic pub`. -/
theorem canonPublic_of_pa_public_bytes
    (pub : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (out : alloc.vec.Vec U8)
    (h : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub =
      ok (.Ok out)) :
    CanonPublic pub := by
  have hx1 : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes (trPublic pub) =
      ok (.Ok out) := by
    have := (pa_public_bytes_lift pub (.Ok out) h).1
    simpa [HasTr.tr, mapCoreResult, mapVec_id_eq] using this
  exact canonPublic_of_x1_public_bytes pub out hx1
where
  mapVec_id_eq (v : alloc.vec.Vec U8) : mapVec id v = v := by
    cases v with | mk s => cases s; simp [mapVec]

#print axioms trQM31_eq_of_abs
#print axioms canonPublic_of_x1_public_bytes
#print axioms canonPublic_of_pa_public_bytes

end CpVerif
