import PlatformWord
import CpLinkVerifyBridge
import ClientQM31MulRefine
import ClientQM31SquareRefine
import AspisQM31MulRefine
import AspisQM31SquareRefine
import AspisPreparedMulRefine
import I3PreparedQM
import AspisCodecWide
import R2LS8BatchFold

/-!
# Round 2 (C1) Cross-Emission Field, `decode_k`, and `finish_relation_round` Bridge (`CpLinkVerifyFieldBridge`)

Discharges Clusters 1 & 3 and Stage 3 (`hFinishRound`) of the `ProverAspis` ↔ `AspisX1`
cross-emission verifier bridge (100% 32-bit unconditional, zero `I1.PlatformWord64`, zero `sorry`,
zero `native_decide`, zero new axioms):

1. **Cluster 1 — Full `M31` / `CM31` / `QM31` / `WideExact` cross-emission equivalence**:
   - `pa_qm31_mul_eq_x1`: `ProverAspis...QM31.mul` (Karatsuba over `CM31`) =
     `AspisX1...QM31.mul` (fused `U64`/`PP` arithmetic) on all canonical inputs (preserving `CanonQM31`).
   - `pa_qm31_square_eq_x1`: `ProverAspis...QM31.square` = `AspisX1...QM31.square` on all canonical inputs.
   - `pa_prepared_qm31_mul_eq_x1`: `ProverAspis...PreparedQm31Multiplier.{new,mul}` =
     `AspisX1...PreparedQm31Multiplier.{new,mul}` on all canonical inputs.
   - `pa_wide_add_eq_x1`, `pa_wide_sub_eq_x1`, `pa_wide_mul_m31_eq_x1`, `pa_wide_mul_u_eq_x1`,
     `pa_wide_mul_eq_x1`, `pa_wide_mul_qm31_eq_x1`, `pa_wide_from_qm31_eq_x1`,
     `pa_wide_from_le_bytes_canon`.
2. **Stage 3 (`verifier.finish_relation_round`) — COMPLETELY DISCHARGES `hFinishRound`**:
   - `pa_weights_field_eq_x1` & `pa_weights_field_canon`.
   - `pa_verifier_polynomial_iff_x1`: exact two-way equivalence of `verifier.polynomial` on canonical `x`.
   - **`pa_finish_relation_round_iff_x1`**: exact two-way equivalence of `verifier.finish_relation_round`
     on canonical `(alpha, claim)` (preserving `CanonWide out`) — discharges `hFinishRound` in `CpLinkSafetyX1`!
3. **Cluster 3 (`r1_wire.ValidatedRecord.decode_k`)**:
   - **`pa_decode_k_ok_implies_x1`**: whenever `ProverAspis.r1_wire.ValidatedRecord.decode_k N self off`
     returns `ok (.Ok arr)`, `AspisX1...r1_wire.ValidatedRecord.decode_k N (trValidatedRecord self) off`
     returns `ok (.Ok (mapArray trQM31 arr))` and every entry of `arr` is `CanonQM31`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section
namespace CpLink.VerifyBridge

open Aeneas Aeneas.Std Result
open PTOP.R2L.S8 PVQM31

/-! ## 0. Small Helpers -/

private theorem wp_to_ok_f {α : Type _} {m : Result α} {p : α → Prop}
    (h : m ⦃ p ⦄) : ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (Aeneas.Std.WP.spec_ok v).mp h⟩
  | div => exact (Aeneas.Std.WP.spec_div.mp h).elim
  | vis e k => exact ((Aeneas.Std.WP.spec_vis e k).mp h).elim

private theorem ok_inj {α : Type _} {a b : α} (h : (ok a : Result α) = ok b) : a = b :=
  (Aeneas.Std.WP.spec_ok b).mp (h ▸ (Aeneas.Std.WP.spec_ok a).mpr rfl)

private theorem fail_ne_ok {α : Type _} (e : Error) (a : α) :
    (fail e : Result α) ≠ ok a := by
  intro h
  have hwp : (fail e : Result α) ⦃ fun _ => True ⦄ := h ▸ (Aeneas.Std.WP.spec_ok a).mpr trivial
  exact (Aeneas.Std.WP.spec_fail e).mp hwp

private theorem ok_of_bind_ok {α β : Type} {m : Result α} {k : α → Result β} {b : β}
    (h : Aeneas.Std.bind m k = ok b) : ∃ a, m = ok a ∧ k a = ok b := by
  cases m with
  | ret a => exact ⟨a, rfl, by rwa [bind_ok] at h⟩
  | div =>
    rw [Aeneas.Std.bind_div] at h
    have hwp : (div : Result β) ⦃ fun _ => True ⦄ := h ▸ (Aeneas.Std.WP.spec_ok b).mpr trivial
    exact False.elim ((Aeneas.Std.WP.spec_div).mp hwp)
  | vis e f =>
    rw [Aeneas.Std.bind_vis] at h
    have hwp : (vis e (fun x => Aeneas.Std.bind (f x) k) : Result β) ⦃ fun _ => True ⦄ :=
      h ▸ (Aeneas.Std.WP.spec_ok b).mpr trivial
    exact False.elim ((Aeneas.Std.WP.spec_vis e _).mp hwp)

private theorem ok_of_mapRes_ok {α β : Type} {f : α → β} {m : Result α} {b : β}
    (h : mapRes f m = ok b) : ∃ a, m = ok a ∧ f a = b := by
  unfold mapRes at h
  obtain ⟨a, ha, hfa⟩ := ok_of_bind_ok h
  exact ⟨a, ha, ok_inj hfa⟩

private theorem loop_step_f {α β : Type} (f : α → Result (ControlFlow α β)) (a : α) :
    loop f a =
      Aeneas.Std.bind (f a) (fun cf => match cf with
        | .cont a' => loop f a'
        | .done r => ok r) := by
  rw [loop]
  cases f a with
  | ret cf => simp only [bind_ok]; cases cf <;> rfl
  | div => rfl
  | vis e k => rfl

private theorem listN_eq_of_toList_eq_f {α : Type} :
    ∀ {n : Nat} {a b : Aeneas.Data.ListN.ListN α n}, a.toList = b.toList → a = b
  | _, .nil, .nil, _ => rfl
  | _, .cons _ _, .cons _ _, h => by
    simp only [Aeneas.Data.ListN.ListN.toList, List.cons.injEq] at h
    rw [h.1, listN_eq_of_toList_eq_f h.2]

private theorem array_eq_of_val_eq_f {α : Type} {n : Usize} {a b : Array α n}
    (h : a.val = b.val) : a = b := by
  cases a; cases b
  congr 1
  exact listN_eq_of_toList_eq_f h

theorem trCM31_inj {a b : ProverAspis.aspis_core.field.CM31}
    (h : trCM31 a = trCM31 b) : a = b := by
  cases a; cases b; simp [trCM31] at h; rcases h with ⟨rfl, rfl⟩; rfl

theorem trQM31_inj {a b : ProverAspis.aspis_core.field.QM31}
    (h : trQM31 a = trQM31 b) : a = b := by
  cases a; cases b; simp [trQM31] at h
  exact congrArg₂ ProverAspis.aspis_core.field.QM31.mk (trCM31_inj h.1) (trCM31_inj h.2)

theorem trWideExact_inj {a b : ProverAspis.aspis_core.field.wide_exact.WideExact}
    (h : trWideExact a = trWideExact b) : a = b := by
  cases a; cases b; simp [trWideExact] at h
  exact congrArg₂ ProverAspis.aspis_core.field.wide_exact.WideExact.mk
    (trQM31_inj h.1) (trQM31_inj h.2)

private theorem absQM31_inj_x1 (x y : AspisX1.aspis_core.field.QM31)
    (hx : AspisRefine.CanonQM31 x) (hy : AspisRefine.CanonQM31 y)
    (h : AspisRefine.absQM31 x = AspisRefine.absQM31 y) : x = y := by
  cases x with | mk xc0 xc1 =>
  cases y with | mk yc0 yc1 =>
  cases xc0 with | mk xa xb =>
  cases xc1 with | mk xc xd =>
  cases yc0 with | mk ya yb =>
  cases yc1 with | mk yc yd =>
  have h1 := congrArg (fun q => q.re.re) h
  have h2 := congrArg (fun q => q.re.im) h
  have h3 := congrArg (fun q => q.im.re) h
  have h4 := congrArg (fun q => q.im.im) h
  have ha := AspisRefine.absM31_injective_on xa ya hx.1.1 hy.1.1 h1
  have hb := AspisRefine.absM31_injective_on xb yb hx.1.2 hy.1.2 h2
  have hc := AspisRefine.absM31_injective_on xc yc hx.2.1 hy.2.1 h3
  have hd := AspisRefine.absM31_injective_on xd yd hx.2.2 hy.2.2 h4
  subst ha; subst hb; subst hc; subst hd; rfl

theorem canonQM31_tr (x : ProverAspis.aspis_core.field.QM31) (hx : PVQM31.CanonQM31 x) :
    AspisRefine.CanonQM31 (trQM31 x) := hx

theorem absQM31_tr (x : ProverAspis.aspis_core.field.QM31) :
    AspisRefine.absQM31 (trQM31 x) = PVQM31.absQM31 x := rfl

/-! ## 1. Cluster 1 — `M31` / `CM31` / `QM31` / `WideExact` Cross-Emission Bridge -/

theorem pa_P_eq_x1 :
    ProverAspis.aspis_core.field.P = AspisX1.aspis_core.field.P := by
  unfold ProverAspis.aspis_core.field.P AspisX1.aspis_core.field.P; rfl

theorem pa_m31_add_eq_x1 (a b : U32) :
    ProverAspis.aspis_core.field.M31.add a b = AspisX1.aspis_core.field.M31.add a b := by
  unfold ProverAspis.aspis_core.field.M31.add AspisX1.aspis_core.field.M31.add
    ProverAspis.aspis_core.field.P AspisX1.aspis_core.field.P
  rfl

theorem pa_m31_sub_eq_x1 (a b : U32) :
    ProverAspis.aspis_core.field.M31.sub a b = AspisX1.aspis_core.field.M31.sub a b := by
  unfold ProverAspis.aspis_core.field.M31.sub AspisX1.aspis_core.field.M31.sub
    ProverAspis.aspis_core.field.P AspisX1.aspis_core.field.P
  rfl

theorem pa_m31_mul_eq_x1 (a b : U32) :
    ProverAspis.aspis_core.field.M31.mul a b = AspisX1.aspis_core.field.M31.mul a b := by
  unfold ProverAspis.aspis_core.field.M31.mul AspisX1.aspis_core.field.M31.mul
    ProverAspis.aspis_core.field.reduce_u64 AspisX1.aspis_core.field.reduce_u64
    ProverAspis.aspis_core.field.P AspisX1.aspis_core.field.P
  rfl

theorem pa_m31_double_eq_x1 (a : U32) :
    ProverAspis.aspis_core.field.M31.double a = AspisX1.aspis_core.field.M31.double a := by
  unfold ProverAspis.aspis_core.field.M31.double AspisX1.aspis_core.field.M31.double
  exact pa_m31_add_eq_x1 a a

theorem pa_m31_from_le_bytes_eq_x1 (bytes : Array U8 4#usize) :
    ProverAspis.aspis_core.field.M31.from_le_bytes bytes =
      AspisX1.aspis_core.field.M31.from_le_bytes bytes := by
  unfold ProverAspis.aspis_core.field.M31.from_le_bytes AspisX1.aspis_core.field.M31.from_le_bytes
    ProverAspis.aspis_core.field.P AspisX1.aspis_core.field.P
  rfl

theorem pa_cm31_add_eq_x1 (a b : ProverAspis.aspis_core.field.CM31) :
    AspisX1.aspis_core.field.CM31.add (trCM31 a) (trCM31 b) =
      mapRes trCM31 (ProverAspis.aspis_core.field.CM31.add a b) := by
  unfold ProverAspis.aspis_core.field.CM31.add AspisX1.aspis_core.field.CM31.add trCM31
  simp only [pa_m31_add_eq_x1, mapRes_bind, mapRes_ok]

theorem pa_cm31_sub_eq_x1 (a b : ProverAspis.aspis_core.field.CM31) :
    AspisX1.aspis_core.field.CM31.sub (trCM31 a) (trCM31 b) =
      mapRes trCM31 (ProverAspis.aspis_core.field.CM31.sub a b) := by
  unfold ProverAspis.aspis_core.field.CM31.sub AspisX1.aspis_core.field.CM31.sub trCM31
  simp only [pa_m31_sub_eq_x1, mapRes_bind, mapRes_ok]

theorem pa_cm31_mul_m31_eq_x1 (a : ProverAspis.aspis_core.field.CM31) (s : U32) :
    AspisX1.aspis_core.field.CM31.mul_m31 (trCM31 a) s =
      mapRes trCM31 (ProverAspis.aspis_core.field.CM31.mul_m31 a s) := by
  unfold ProverAspis.aspis_core.field.CM31.mul_m31 AspisX1.aspis_core.field.CM31.mul_m31 trCM31
  simp only [pa_m31_mul_eq_x1, mapRes_bind, mapRes_ok]

theorem pa_cm31_mul_by_r_eq_x1 (a : ProverAspis.aspis_core.field.CM31) :
    AspisX1.aspis_core.field.mul_by_r (trCM31 a) =
      mapRes trCM31 (ProverAspis.aspis_core.field.mul_by_r a) := by
  unfold ProverAspis.aspis_core.field.mul_by_r AspisX1.aspis_core.field.mul_by_r trCM31
  simp only [pa_m31_double_eq_x1, pa_m31_sub_eq_x1, pa_m31_add_eq_x1, mapRes_bind, mapRes_ok]

theorem pa_qm31_add_eq_x1 (a b : ProverAspis.aspis_core.field.QM31) :
    AspisX1.aspis_core.field.QM31.add (trQM31 a) (trQM31 b) =
      mapRes trQM31 (ProverAspis.aspis_core.field.QM31.add a b) := by
  unfold ProverAspis.aspis_core.field.QM31.add AspisX1.aspis_core.field.QM31.add trQM31
  simp only [pa_cm31_add_eq_x1, mapRes_bind_left, mapRes_bind, mapRes_ok]

theorem pa_qm31_sub_eq_x1 (a b : ProverAspis.aspis_core.field.QM31) :
    AspisX1.aspis_core.field.QM31.sub (trQM31 a) (trQM31 b) =
      mapRes trQM31 (ProverAspis.aspis_core.field.QM31.sub a b) := by
  unfold ProverAspis.aspis_core.field.QM31.sub AspisX1.aspis_core.field.QM31.sub trQM31
  simp only [pa_cm31_sub_eq_x1, mapRes_bind_left, mapRes_bind, mapRes_ok]

theorem pa_qm31_mul_m31_eq_x1 (a : ProverAspis.aspis_core.field.QM31) (s : U32) :
    AspisX1.aspis_core.field.QM31.mul_m31 (trQM31 a) s =
      mapRes trQM31 (ProverAspis.aspis_core.field.QM31.mul_m31 a s) := by
  unfold ProverAspis.aspis_core.field.QM31.mul_m31 AspisX1.aspis_core.field.QM31.mul_m31 trQM31
  simp only [pa_cm31_mul_m31_eq_x1, mapRes_bind_left, mapRes_bind, mapRes_ok]

/-- **Cluster 1a**: `ProverAspis...QM31.mul` (Karatsuba over `CM31`) =
`AspisX1...QM31.mul` (fused `U64`/`PP`) on all canonical inputs. -/
theorem pa_qm31_mul_eq_x1 (x y : ProverAspis.aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x) (hy : PVQM31.CanonQM31 y) :
    ∃ z : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_core.field.QM31.mul x y = ok z ∧
      AspisX1.aspis_core.field.QM31.mul (trQM31 x) (trQM31 y) = ok (trQM31 z) ∧
      PVQM31.CanonQM31 z := by
  obtain ⟨z1, hz1, cz1, ez1⟩ := PVQM31.qm31_mul_refines x y hx hy
  obtain ⟨z2, hz2, cz2, ez2⟩ :=
    AspisRefine.qm31_mul_refines (trQM31 x) (trQM31 y) (canonQM31_tr x hx) (canonQM31_tr y hy)
  have hzeq : z2 = trQM31 z1 := by
    apply absQM31_inj_x1 z2 (trQM31 z1) cz2 (canonQM31_tr z1 cz1)
    rw [ez2, absQM31_tr, absQM31_tr, absQM31_tr, ez1]
  rw [hzeq] at hz2
  exact ⟨z1, hz1, hz2, cz1⟩

/-- **Cluster 1b**: `ProverAspis...QM31.square` (Karatsuba) =
`AspisX1...QM31.square` (fused `U64`/`PP`) on all canonical inputs. -/
theorem pa_qm31_square_eq_x1 (x : ProverAspis.aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x) :
    ∃ z : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_core.field.QM31.square x = ok z ∧
      AspisX1.aspis_core.field.QM31.square (trQM31 x) = ok (trQM31 z) ∧
      PVQM31.CanonQM31 z := by
  obtain ⟨z1, hz1, cz1, ez1⟩ := PVQM31.qm31_square_refines x hx
  obtain ⟨z2, hz2, cz2, ez2⟩ :=
    AspisRefine.qm31_square_refines (trQM31 x) (canonQM31_tr x hx)
  have hzeq : z2 = trQM31 z1 := by
    apply absQM31_inj_x1 z2 (trQM31 z1) cz2 (canonQM31_tr z1 cz1)
    rw [ez2, absQM31_tr, absQM31_tr, ez1]
  rw [hzeq] at hz2
  exact ⟨z1, hz1, hz2, cz1⟩

/-- **Cluster 1c**: `PreparedQm31Multiplier.{new,mul}` agrees between `ProverAspis` and `AspisX1`
on all canonical inputs. -/
theorem pa_prepared_qm31_mul_eq_x1 (x : ProverAspis.aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x) :
    ∃ (p1 : ProverAspis.aspis_core.field.PreparedQm31Multiplier)
      (p2 : AspisX1.aspis_core.field.PreparedQm31Multiplier),
      ProverAspis.aspis_core.field.PreparedQm31Multiplier.new x = ok p1 ∧
      AspisX1.aspis_core.field.PreparedQm31Multiplier.new (trQM31 x) = ok p2 ∧
      ∀ y : ProverAspis.aspis_core.field.QM31, PVQM31.CanonQM31 y →
        ∃ z : ProverAspis.aspis_core.field.QM31,
          ProverAspis.aspis_core.field.PreparedQm31Multiplier.mul p1 y = ok z ∧
          AspisX1.aspis_core.field.PreparedQm31Multiplier.mul p2 (trQM31 y) = ok (trQM31 z) ∧
          PVQM31.CanonQM31 z := by
  obtain ⟨p1, hp1, hprep1⟩ := I3.prepare_qm31 x hx
  obtain ⟨p2, hp2, hmul2⟩ :=
    AspisRefine.prepared_qm31_multiplier_refines (trQM31 x) (canonQM31_tr x hx)
  refine ⟨p1, p2, hp1, hp2, ?_⟩
  intro y hy
  obtain ⟨z1, hz1, cz1, ez1⟩ := I3.prepared_qm31_mul p1 (PVQM31.absQM31 x) hprep1 y hy
  obtain ⟨z2, hz2, cz2, ez2⟩ := hmul2 (trQM31 y) (canonQM31_tr y hy)
  have hzeq : z2 = trQM31 z1 := by
    apply absQM31_inj_x1 z2 (trQM31 z1) cz2 (canonQM31_tr z1 cz1)
    rw [ez2, absQM31_tr, absQM31_tr, absQM31_tr, ez1]
  rw [hzeq] at hz2
  exact ⟨z1, hz1, hz2, cz1⟩

theorem pa_wide_canonical_qm31_eq_x1 (q : ProverAspis.aspis_core.field.QM31) :
    AspisX1.aspis_core.field.wide_exact.canonical_qm31 (trQM31 q) =
      mapRes trQM31 (ProverAspis.aspis_core.field.wide_exact.canonical_qm31 q) := by
  unfold ProverAspis.aspis_core.field.wide_exact.canonical_qm31
    AspisX1.aspis_core.field.wide_exact.canonical_qm31
    ProverAspis.aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
    AspisX1.aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
    trQM31 trCM31
  simp only [pa_P_eq_x1, mapRes_bind, mapRes_ok]

private theorem trQM31_zero :
    trQM31 ProverAspis.aspis_core.field.QM31.ZERO = AspisX1.aspis_core.field.QM31.ZERO := by
  unfold trQM31 trCM31 ProverAspis.aspis_core.field.QM31.ZERO AspisX1.aspis_core.field.QM31.ZERO
  rfl

private theorem trWideExact_zero :
    trWideExact ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO =
      AspisX1.aspis_core.field.wide_exact.WideExact.ZERO := by
  unfold trWideExact ProverAspis.aspis_core.field.wide_exact.WideExact.ZERO
    AspisX1.aspis_core.field.wide_exact.WideExact.ZERO
  rw [trQM31_zero]

theorem pa_wide_from_qm31_eq_x1 (q : ProverAspis.aspis_core.field.QM31) :
    AspisX1.aspis_core.field.wide_exact.WideExact.from_qm31 (trQM31 q) =
      mapRes trWideExact (ProverAspis.aspis_core.field.wide_exact.WideExact.from_qm31 q) := by
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.from_qm31
    AspisX1.aspis_core.field.wide_exact.WideExact.from_qm31
  simp only [pa_wide_canonical_qm31_eq_x1, mapRes_bind_left, mapRes_bind, mapRes_ok]
  congr 1; funext x; unfold trWideExact; rw [trQM31_zero]

theorem pa_wide_mul_u_eq_x1 (a : ProverAspis.aspis_core.field.QM31) :
    AspisX1.aspis_core.field.wide_exact.mul_u (trQM31 a) =
      mapRes trQM31 (ProverAspis.aspis_core.field.wide_exact.mul_u a) := by
  unfold ProverAspis.aspis_core.field.wide_exact.mul_u
    AspisX1.aspis_core.field.wide_exact.mul_u trQM31
  simp only [pa_cm31_mul_by_r_eq_x1, mapRes_bind_left, mapRes_bind, mapRes_ok]

theorem pa_wide_add_eq_x1 (a b : ProverAspis.aspis_core.field.wide_exact.WideExact) :
    AspisX1.aspis_core.field.wide_exact.WideExact.add (trWideExact a) (trWideExact b) =
      mapRes trWideExact (ProverAspis.aspis_core.field.wide_exact.WideExact.add a b) := by
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.add
    AspisX1.aspis_core.field.wide_exact.WideExact.add trWideExact
  simp only [pa_qm31_add_eq_x1, mapRes_bind_left, mapRes_bind, mapRes_ok]

theorem pa_wide_sub_eq_x1 (a b : ProverAspis.aspis_core.field.wide_exact.WideExact) :
    AspisX1.aspis_core.field.wide_exact.WideExact.sub (trWideExact a) (trWideExact b) =
      mapRes trWideExact (ProverAspis.aspis_core.field.wide_exact.WideExact.sub a b) := by
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.sub
    AspisX1.aspis_core.field.wide_exact.WideExact.sub trWideExact
  simp only [pa_qm31_sub_eq_x1, mapRes_bind_left, mapRes_bind, mapRes_ok]

theorem pa_wide_mul_m31_eq_x1 (a : ProverAspis.aspis_core.field.wide_exact.WideExact) (s : U32) :
    AspisX1.aspis_core.field.wide_exact.WideExact.mul_m31 (trWideExact a) s =
      mapRes trWideExact (ProverAspis.aspis_core.field.wide_exact.WideExact.mul_m31 a s) := by
  unfold ProverAspis.aspis_core.field.wide_exact.WideExact.mul_m31
    AspisX1.aspis_core.field.wide_exact.WideExact.mul_m31 trWideExact
  simp only [pa_P_eq_x1, mapRes_bind]
  congr 1; funext m
  simp only [pa_qm31_mul_m31_eq_x1, mapRes_bind_left, mapRes_bind, mapRes_ok]

/-- `WideExact.mul` agrees between `ProverAspis` and `AspisX1` on all canonical inputs (preserving `CanonWide`). -/
theorem pa_wide_mul_eq_x1 (a b : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (ha : CanonWide a) (hb : CanonWide b) :
    ∃ c : ProverAspis.aspis_core.field.wide_exact.WideExact,
      ProverAspis.aspis_core.field.wide_exact.WideExact.mul a b = ok c ∧
      AspisX1.aspis_core.field.wide_exact.WideExact.mul (trWideExact a) (trWideExact b) = ok (trWideExact c) ∧
      CanonWide c := by
  obtain ⟨ac, hac_pa, hac_x1, cac⟩ := pa_qm31_mul_eq_x1 a.c0 b.c0 ha.1 hb.1
  obtain ⟨bd, hbd_pa, hbd_x1, cbd⟩ := pa_qm31_mul_eq_x1 a.c1 b.c1 ha.2 hb.2
  obtain ⟨s1, hs1_pa, cs1, _⟩ := PVQM31.qm31_add_refines a.c0 a.c1 ha.1 ha.2
  have hs1_x1 : AspisX1.aspis_core.field.QM31.add (trQM31 a.c0) (trQM31 a.c1) = ok (trQM31 s1) := by
    rw [pa_qm31_add_eq_x1, hs1_pa, mapRes_ok]
  obtain ⟨s2, hs2_pa, cs2, _⟩ := PVQM31.qm31_add_refines b.c0 b.c1 hb.1 hb.2
  have hs2_x1 : AspisX1.aspis_core.field.QM31.add (trQM31 b.c0) (trQM31 b.c1) = ok (trQM31 s2) := by
    rw [pa_qm31_add_eq_x1, hs2_pa, mapRes_ok]
  obtain ⟨cr, hcr_pa, hcr_x1, ccr⟩ := pa_qm31_mul_eq_x1 s1 s2 cs1 cs2
  obtain ⟨mu, hmu_pa, cmu, _⟩ := wide_mul_u_spec bd cbd
  have hmu_x1 : AspisX1.aspis_core.field.wide_exact.mul_u (trQM31 bd) = ok (trQM31 mu) := by
    rw [pa_wide_mul_u_eq_x1, hmu_pa, mapRes_ok]
  obtain ⟨r0, hr0_pa, cr0, _⟩ := PVQM31.qm31_add_refines ac mu cac cmu
  have hr0_x1 : AspisX1.aspis_core.field.QM31.add (trQM31 ac) (trQM31 mu) = ok (trQM31 r0) := by
    rw [pa_qm31_add_eq_x1, hr0_pa, mapRes_ok]
  obtain ⟨t1, ht1_pa, ct1, _⟩ := PVQM31.qm31_sub_refines cr ac ccr cac
  have ht1_x1 : AspisX1.aspis_core.field.QM31.sub (trQM31 cr) (trQM31 ac) = ok (trQM31 t1) := by
    rw [pa_qm31_sub_eq_x1, ht1_pa, mapRes_ok]
  obtain ⟨r1, hr1_pa, cr1, _⟩ := PVQM31.qm31_sub_refines t1 bd ct1 cbd
  have hr1_x1 : AspisX1.aspis_core.field.QM31.sub (trQM31 t1) (trQM31 bd) = ok (trQM31 r1) := by
    rw [pa_qm31_sub_eq_x1, hr1_pa, mapRes_ok]
  refine ⟨⟨r0, r1⟩, ?_, ?_, ⟨cr0, cr1⟩⟩
  · unfold ProverAspis.aspis_core.field.wide_exact.WideExact.mul
    simp only [hac_pa, hbd_pa, hs1_pa, hs2_pa, hcr_pa, hmu_pa, hr0_pa, ht1_pa, hr1_pa, bind_ok]
  · unfold AspisX1.aspis_core.field.wide_exact.WideExact.mul trWideExact
    simp only [hac_x1, hbd_x1, hs1_x1, hs2_x1, hcr_x1, hmu_x1, hr0_x1, ht1_x1, hr1_x1, bind_ok]

/-- `WideExact.mul_qm31` agrees between `ProverAspis` and `AspisX1` on all canonical inputs. -/
theorem pa_wide_mul_qm31_eq_x1 (a : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (q : ProverAspis.aspis_core.field.QM31) (ha : CanonWide a) (hq : PVQM31.CanonQM31 q) :
    ∃ c : ProverAspis.aspis_core.field.wide_exact.WideExact,
      ProverAspis.aspis_core.field.wide_exact.WideExact.mul_qm31 a q = ok c ∧
      AspisX1.aspis_core.field.wide_exact.WideExact.mul_qm31 (trWideExact a) (trQM31 q) = ok (trWideExact c) ∧
      CanonWide c := by
  have hcq_pa := canonical_qm31_of_canon q hq
  have hcq_x1 : AspisX1.aspis_core.field.wide_exact.canonical_qm31 (trQM31 q) = ok (trQM31 q) := by
    rw [pa_wide_canonical_qm31_eq_x1, hcq_pa, mapRes_ok]
  obtain ⟨r0, hr0_pa, hr0_x1, cr0⟩ := pa_qm31_mul_eq_x1 a.c0 q ha.1 hq
  obtain ⟨r1, hr1_pa, hr1_x1, cr1⟩ := pa_qm31_mul_eq_x1 a.c1 q ha.2 hq
  refine ⟨⟨r0, r1⟩, ?_, ?_, ⟨cr0, cr1⟩⟩
  · unfold ProverAspis.aspis_core.field.wide_exact.WideExact.mul_qm31
    simp only [hcq_pa, hr0_pa, hr1_pa, bind_ok]
  · unfold AspisX1.aspis_core.field.wide_exact.WideExact.mul_qm31 trWideExact
    simp only [hcq_x1, hr0_x1, hr1_x1, bind_ok]

/-- Any `WideExact` returned by `WideExact.from_le_bytes` is automatically canonical. -/
theorem pa_wide_from_le_bytes_canon (bytes : Slice U8)
    (w : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (h : ProverAspis.aspis_core.field.wide_exact.WideExact.from_le_bytes bytes = ok (some w)) :
    CanonWide w := by
  have hx1 : AspisX1.aspis_core.field.wide_exact.WideExact.from_le_bytes bytes =
      ok (some (trWideExact w)) := by
    rw [eq_WideExact_from_le_bytes, h, mapRes_ok]; rfl
  obtain ⟨res, hres, _, hcanon⟩ := AspisRefine.wide_from_le_bytes_refines bytes
  rw [hx1] at hres
  exact hcanon (trWideExact w) (ok_inj hres).symm

/-! ## 2. Stage 3 (`weights.field`, `verifier.polynomial`, `verifier.finish_relation_round`) -/

theorem pa_weights_field_eq_x1 (bytes : Slice U8) (i : Usize) :
    AspisX1.aspis_r1_cost_probe.weights.field bytes i =
      mapRes trWideExact (ProverAspis.weights.field bytes i) := by
  unfold ProverAspis.weights.field AspisX1.aspis_r1_cost_probe.weights.field
  simp only [Aeneas.Std.lift, bind_ok, mapRes_bind]
  congr 1; funext s
  simp only [eq_WideExact_from_le_bytes, mapRes_bind_left]
  congr 1; funext o
  cases o with
  | none => simp [core.option.Option.unwrap, mapRes]
  | some w => simp [core.option.Option.unwrap, mapRes_ok]

theorem pa_weights_field_canon (bytes : Slice U8) (i : Usize)
    (w : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (h : ProverAspis.weights.field bytes i = ok w) :
    CanonWide w := by
  unfold ProverAspis.weights.field at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  obtain ⟨s, _, h⟩ := ok_of_bind_ok h
  obtain ⟨o, ho, h⟩ := ok_of_bind_ok h
  cases o with
  | none => exact absurd h (fail_ne_ok _ _)
  | some w' =>
    have hw' : w' = w := ok_inj h
    rw [← hw']
    exact pa_wide_from_le_bytes_canon s w' ho

private theorem pa_polynomial_loop_iff_x1
    (bytes : Slice U8) (x : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (hx : CanonWide x) :
    ∀ k (i : Usize) (a : ProverAspis.aspis_core.field.wide_exact.WideExact),
      i.val = k →
      CanonWide a →
      ∀ out : ProverAspis.aspis_core.field.wide_exact.WideExact,
        (ProverAspis.verifier.polynomial_loop bytes x a i = ok out →
          AspisX1.aspis_r1_cost_probe.verifier.polynomial_loop bytes (trWideExact x) (trWideExact a) i =
            ok (trWideExact out) ∧ CanonWide out) ∧
        (AspisX1.aspis_r1_cost_probe.verifier.polynomial_loop bytes (trWideExact x) (trWideExact a) i =
            ok (trWideExact out) →
          ProverAspis.verifier.polynomial_loop bytes x a i = ok out ∧ CanonWide out) := by
  intro k
  induction k with
  | zero =>
    intro i a hi ha out
    have hng : ¬ (i > 0#usize) := by
      change ¬ (i.val > (0#usize : Usize).val); have : (0#usize : Usize).val = 0 := rfl; omega
    have hpa : ProverAspis.verifier.polynomial_loop bytes x a i = ok a := by
      unfold ProverAspis.verifier.polynomial_loop
      rw [loop_step_f]; dsimp only
      unfold ProverAspis.verifier.polynomial_loop.body
      simp [hng]
    have hx1 : AspisX1.aspis_r1_cost_probe.verifier.polynomial_loop bytes (trWideExact x) (trWideExact a) i =
        ok (trWideExact a) := by
      unfold AspisX1.aspis_r1_cost_probe.verifier.polynomial_loop
      rw [loop_step_f]; dsimp only
      unfold AspisX1.aspis_r1_cost_probe.verifier.polynomial_loop.body
      simp [hng]
    constructor
    · intro h; rw [hpa] at h; have := ok_inj h; subst this; exact ⟨hx1, ha⟩
    · intro h; rw [hx1] at h; have := trWideExact_inj (ok_inj h); subst this; exact ⟨hpa, ha⟩
  | succ k ih =>
    intro i a hi ha out
    have hgt : i > 0#usize := by
      change i.val > (0#usize : Usize).val; have : (0#usize : Usize).val = 0 := rfl; omega
    let i1 := Std.Usize.wrapping_sub i 1#usize
    have hi1 : i1.val = k := by
      have h1 : (1#usize : Usize).val = 1 := rfl
      have hle : (1#usize : Usize).val ≤ i.val := by rw [h1, hi]; omega
      have h := PlatformWord.usize_wrapping_sub_val i 1#usize hle
      dsimp only [i1]; rw [h, h1, hi]; omega
    obtain ⟨we, hwe_pa, hwe_x1, cwe⟩ := pa_wide_mul_eq_x1 a x ha hx
    have hpa_step : ProverAspis.verifier.polynomial_loop bytes x a i =
        Aeneas.Std.bind (ProverAspis.weights.field bytes i1) (fun we1 =>
          Aeneas.Std.bind (ProverAspis.aspis_core.field.wide_exact.WideExact.add we we1) (fun a1 =>
            ProverAspis.verifier.polynomial_loop bytes x a1 i1)) := by
      unfold ProverAspis.verifier.polynomial_loop
      rw [loop_step_f]; dsimp only
      unfold ProverAspis.verifier.polynomial_loop.body
      simp only [hgt, ↓reduceIte, Aeneas.Std.lift, bind_tc_eq, bind_ok, hwe_pa]
      rw [Aeneas.Std.bind_assoc]; congr 1; funext we1
      rw [Aeneas.Std.bind_assoc]; congr 1; funext a1
      rw [bind_ok]
    have hx1_step : AspisX1.aspis_r1_cost_probe.verifier.polynomial_loop bytes (trWideExact x) (trWideExact a) i =
        Aeneas.Std.bind (AspisX1.aspis_r1_cost_probe.weights.field bytes i1) (fun we1 =>
          Aeneas.Std.bind (AspisX1.aspis_core.field.wide_exact.WideExact.add (trWideExact we) we1) (fun a1 =>
            AspisX1.aspis_r1_cost_probe.verifier.polynomial_loop bytes (trWideExact x) a1 i1)) := by
      unfold AspisX1.aspis_r1_cost_probe.verifier.polynomial_loop
      rw [loop_step_f]; dsimp only
      unfold AspisX1.aspis_r1_cost_probe.verifier.polynomial_loop.body
      simp only [hgt, ↓reduceIte, Aeneas.Std.lift, bind_tc_eq, bind_ok, hwe_x1]
      rw [Aeneas.Std.bind_assoc]; congr 1; funext we1
      rw [Aeneas.Std.bind_assoc]; congr 1; funext a1
      rw [bind_ok]
    constructor
    · intro h
      rw [hpa_step] at h
      obtain ⟨we1, hwf, h⟩ := ok_of_bind_ok h
      have cwe1 := pa_weights_field_canon bytes i1 we1 hwf
      have hwf_x1 : AspisX1.aspis_r1_cost_probe.weights.field bytes i1 = ok (trWideExact we1) := by
        rw [pa_weights_field_eq_x1, hwf, mapRes_ok]
      obtain ⟨a1, ha1_pa, ca1, _⟩ := wide_add_spec we we1 cwe cwe1
      have ha1_x1 : AspisX1.aspis_core.field.wide_exact.WideExact.add (trWideExact we) (trWideExact we1) =
          ok (trWideExact a1) := by
        rw [pa_wide_add_eq_x1, ha1_pa, mapRes_ok]
      rw [ha1_pa, bind_ok] at h
      rw [hx1_step, hwf_x1, bind_ok, ha1_x1, bind_ok]
      exact (ih i1 a1 hi1 ca1 out).1 h
    · intro h
      rw [hx1_step] at h
      obtain ⟨we1x, hwf_x1, h⟩ := ok_of_bind_ok h
      rw [pa_weights_field_eq_x1] at hwf_x1
      obtain ⟨we1, hwf, rfl⟩ := ok_of_mapRes_ok hwf_x1
      have cwe1 := pa_weights_field_canon bytes i1 we1 hwf
      obtain ⟨a1, ha1_pa, ca1, _⟩ := wide_add_spec we we1 cwe cwe1
      have ha1_x1 : AspisX1.aspis_core.field.wide_exact.WideExact.add (trWideExact we) (trWideExact we1) =
          ok (trWideExact a1) := by
        rw [pa_wide_add_eq_x1, ha1_pa, mapRes_ok]
      rw [ha1_x1, bind_ok] at h
      rw [hpa_step, hwf, bind_ok, ha1_pa, bind_ok]
      exact (ih i1 a1 hi1 ca1 out).2 h

theorem pa_verifier_polynomial_iff_x1
    (bytes : Slice U8) (x out : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (hx : CanonWide x) :
    (ProverAspis.verifier.polynomial bytes x = ok out →
      AspisX1.aspis_r1_cost_probe.verifier.polynomial bytes (trWideExact x) = ok (trWideExact out) ∧
      CanonWide out) ∧
    (AspisX1.aspis_r1_cost_probe.verifier.polynomial bytes (trWideExact x) = ok (trWideExact out) →
      ProverAspis.verifier.polynomial bytes x = ok out ∧ CanonWide out) := by
  unfold ProverAspis.verifier.polynomial AspisX1.aspis_r1_cost_probe.verifier.polynomial
  rw [← trWideExact_zero]
  exact pa_polynomial_loop_iff_x1 bytes x hx 7 7#usize _ rfl canonWide_zero out

/-- **Stage 3 (`verifier.finish_relation_round`) Two-Way Bridge — COMPLETELY DISCHARGES `hFinishRound`**
(100% 32-bit unconditional, 0 stdlib axioms). -/
theorem pa_finish_relation_round_iff_x1
    (poly : Slice U8)
    (alpha claim out : ProverAspis.aspis_core.field.wide_exact.WideExact)
    (round : Usize)
    (halpha : CanonWide alpha) (hclaim : CanonWide claim) :
    (ProverAspis.verifier.finish_relation_round poly alpha claim round = ok (.Ok out) →
      AspisX1.aspis_r1_cost_probe.verifier.finish_relation_round poly
        (trWideExact alpha) (trWideExact claim) round = ok (.Ok (trWideExact out)) ∧
      CanonWide out) ∧
    (AspisX1.aspis_r1_cost_probe.verifier.finish_relation_round poly
        (trWideExact alpha) (trWideExact claim) round = ok (.Ok (trWideExact out)) →
      ProverAspis.verifier.finish_relation_round poly alpha claim round = ok (.Ok out) ∧
      CanonWide out) := by
  have hq_eq : ProverAspis.weights.QUARTER = AspisX1.aspis_r1_cost_probe.weights.QUARTER := by
    unfold ProverAspis.weights.QUARTER AspisX1.aspis_r1_cost_probe.weights.QUARTER; rfl
  obtain ⟨rhs, hrhs_pa, _, _⟩ := wide_mul_quarter_spec claim hclaim
  have hrhs_x1 : AspisX1.aspis_core.field.wide_exact.WideExact.mul_m31 (trWideExact claim)
      AspisX1.aspis_r1_cost_probe.weights.QUARTER = ok (trWideExact rhs) := by
    rw [← hq_eq, pa_wide_mul_m31_eq_x1, hrhs_pa, mapRes_ok]
  constructor
  · intro h
    unfold ProverAspis.verifier.finish_relation_round ProverAspis.trace.value at h
    unfold AspisX1.aspis_r1_cost_probe.verifier.finish_relation_round AspisX1.aspis_r1_cost_probe.trace.value
    obtain ⟨we0, hf0, h⟩ := ok_of_bind_ok h
    obtain ⟨we4, hf4, h⟩ := ok_of_bind_ok h
    have hf0_x1 : AspisX1.aspis_r1_cost_probe.weights.field poly 0#usize = ok (trWideExact we0) := by
      rw [pa_weights_field_eq_x1, hf0, mapRes_ok]
    have hf4_x1 : AspisX1.aspis_r1_cost_probe.weights.field poly 4#usize = ok (trWideExact we4) := by
      rw [pa_weights_field_eq_x1, hf4, mapRes_ok]
    obtain ⟨lhs, hlhs_pa, _, _⟩ := wide_add_spec we0 we4
      (pa_weights_field_canon poly 0#usize we0 hf0)
      (pa_weights_field_canon poly 4#usize we4 hf4)
    have hlhs_x1 : AspisX1.aspis_core.field.wide_exact.WideExact.add (trWideExact we0) (trWideExact we4) =
        ok (trWideExact lhs) := by
      rw [pa_wide_add_eq_x1, hlhs_pa, mapRes_ok]
    rw [hlhs_pa, bind_ok, hrhs_pa, bind_ok] at h
    simp only [Aeneas.Std.lift, bind_ok] at h
    rw [eq_WideExact_ne] at h
    obtain ⟨b, hne, h⟩ := ok_of_bind_ok h
    cases b with
    | true => exact absurd (ok_inj h) (by intro hc; cases hc)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨c1, hpoly, h⟩ := ok_of_bind_ok h
      have hc1 : c1 = out := by
        have h1 := ok_inj h; injection h1
      subst hc1
      obtain ⟨hpoly_x1, cout⟩ := (pa_verifier_polynomial_iff_x1 poly alpha c1 halpha).1 hpoly
      rw [hf0_x1, bind_ok, hf4_x1, bind_ok, hlhs_x1, bind_ok, hrhs_x1, bind_ok]
      simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok, hne, Bool.false_eq_true, ↓reduceIte, hpoly_x1]
      exact ⟨trivial, cout⟩
  · intro h
    unfold ProverAspis.verifier.finish_relation_round ProverAspis.trace.value
    unfold AspisX1.aspis_r1_cost_probe.verifier.finish_relation_round AspisX1.aspis_r1_cost_probe.trace.value at h
    obtain ⟨we0x, hf0_x1, h⟩ := ok_of_bind_ok h
    rw [pa_weights_field_eq_x1] at hf0_x1
    obtain ⟨we0, hf0, rfl⟩ := ok_of_mapRes_ok hf0_x1
    obtain ⟨we4x, hf4_x1, h⟩ := ok_of_bind_ok h
    rw [pa_weights_field_eq_x1] at hf4_x1
    obtain ⟨we4, hf4, rfl⟩ := ok_of_mapRes_ok hf4_x1
    obtain ⟨lhs, hlhs_pa, _, _⟩ := wide_add_spec we0 we4
      (pa_weights_field_canon poly 0#usize we0 hf0)
      (pa_weights_field_canon poly 4#usize we4 hf4)
    have hlhs_x1 : AspisX1.aspis_core.field.wide_exact.WideExact.add (trWideExact we0) (trWideExact we4) =
        ok (trWideExact lhs) := by
      rw [pa_wide_add_eq_x1, hlhs_pa, mapRes_ok]
    rw [hlhs_x1, bind_ok, hrhs_x1, bind_ok] at h
    simp only [Aeneas.Std.lift, bind_ok] at h
    obtain ⟨b, hne, h⟩ := ok_of_bind_ok h
    cases b with
    | true => exact absurd (ok_inj h) (by intro hc; cases hc)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨c1x, hpoly_x1, h⟩ := ok_of_bind_ok h
      have hc1x : c1x = trWideExact out := by
        have h1 := ok_inj h; injection h1
      subst hc1x
      obtain ⟨hpoly_pa, cout⟩ := (pa_verifier_polynomial_iff_x1 poly alpha out halpha).2 hpoly_x1
      rw [hf0, bind_ok, hf4, bind_ok, hlhs_pa, bind_ok, hrhs_pa, bind_ok]
      simp only [Aeneas.Std.lift, bind_tc_eq, bind_ok, eq_WideExact_ne, hne, Bool.false_eq_true, ↓reduceIte, hpoly_pa]
      exact ⟨trivial, cout⟩

/-! ## 3. Cluster 3 — `r1_wire.ValidatedRecord.decode_k` Bridge (`ProverAspis` → `AspisX1`) -/

/-- Translate `ProverAspis.r1_wire.ValidatedRecord` to `AspisX1`. -/
def trValidatedRecord (r : ProverAspis.r1_wire.ValidatedRecord) :
    AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord :=
  { row := r.row, framed := r.framed }

theorem pa_validated_record_payload_eq_x1 (r : ProverAspis.r1_wire.ValidatedRecord) :
    ProverAspis.r1_wire.ValidatedRecord.payload r =
      AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.payload (trValidatedRecord r) := rfl

private theorem try_from_slice_4_eq (s : Slice U8) (a : Array U8 4#usize)
    (h : core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s = ok (.Ok a)) :
    s.val.length = 4 ∧ a.val = s.val := by
  unfold core.array.TryFromArrayCopySlice.try_from at h
  by_cases hlen : s.val.length = 4
  · have hlen' : s.length = (4#usize : Usize).val := hlen
    simp only [hlen', ↓reduceDIte] at h
    have ha : Array.from s.val hlen' = a := by
      have h1 := ok_inj h; injection h1
    exact ⟨hlen, by rw [← ha, Array.from_val]⟩
  · have hlen' : ¬ (s.length = (4#usize : Usize).val) := hlen
    simp only [hlen', ↓reduceDIte] at h
    exact absurd (ok_inj h) (by intro hc; cases hc)

private theorem m31_from_le_bytes_some_spec (a : Array U8 4#usize) (m : U32)
    (h : ProverAspis.aspis_core.field.M31.from_le_bytes a = ok (some m)) :
    m = core.num.U32.from_le_bytes a ∧ PVQM31.CanonM31 m := by
  unfold ProverAspis.aspis_core.field.M31.from_le_bytes at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  by_cases hge : core.num.U32.from_le_bytes a ≥ ProverAspis.aspis_core.field.P
  · simp only [hge, ↓reduceIte] at h
    exact absurd (ok_inj h) ((by intro hc; cases hc))
  · simp only [hge, ↓reduceIte] at h
    have hm : core.num.U32.from_le_bytes a = m := Option.some.inj (ok_inj h)
    rw [← hm]
    refine ⟨rfl, ?_⟩
    have hP : ProverAspis.aspis_core.field.P.val = 2147483647 := by
      unfold ProverAspis.aspis_core.field.P; decide
    have hlt : (core.num.U32.from_le_bytes a).val < ProverAspis.aspis_core.field.P.val := by
      change ¬ ((core.num.U32.from_le_bytes a).val ≥ ProverAspis.aspis_core.field.P.val) at hge
      omega
    unfold PVQM31.CanonM31 AspisV8R15.ExactTowerBase.P; omega

private theorem validated_limb_eq_of_slice (part : Slice U8) (atOff : Usize) (sub : Slice U8)
    (a : Array U8 4#usize)
    (hat : atOff.val + 4 ≤ part.val.length)
    (hat32 : atOff.val + 4 < 2 ^ 32)
    (hsub : sub.val = (part.val.drop atOff.val).take 4)
    (ha : a.val = sub.val) :
    AspisX1.aspis_r1_cost_probe.r1_wire.validated_limb part atOff =
      ok (core.num.U32.from_le_bytes a) := by
  have h1 : (Std.Usize.wrapping_add atOff 1#usize).val = atOff.val + 1 :=
    PlatformWord.usize_wrapping_add_one atOff (by omega)
  have h2 : (Std.Usize.wrapping_add atOff 2#usize).val = atOff.val + 2 := by
    have h2c : (2#usize : Usize).val = 2 := rfl
    have h := PlatformWord.usize_wrapping_add_val atOff 2#usize (by rw [h2c]; omega)
    rw [h2c] at h; exact h
  have h3 : (Std.Usize.wrapping_add atOff 3#usize).val = atOff.val + 3 := by
    have h3c : (3#usize : Usize).val = 3 := rfl
    have h := PlatformWord.usize_wrapping_add_val atOff 3#usize (by rw [h3c]; omega)
    rw [h3c] at h; exact h
  have hidx0 : Slice.index_usize part atOff = ok (part.val[atOff.val]'(by omega)) := by
    unfold Slice.index_usize; simp [show atOff.val < part.val.length by omega]
  have hidx1 : Slice.index_usize part (Std.Usize.wrapping_add atOff 1#usize) =
      ok (part.val[atOff.val + 1]'(by omega)) := by
    unfold Slice.index_usize; simp [h1, show atOff.val + 1 < part.val.length by omega]
  have hidx2 : Slice.index_usize part (Std.Usize.wrapping_add atOff 2#usize) =
      ok (part.val[atOff.val + 2]'(by omega)) := by
    unfold Slice.index_usize; simp [h2, show atOff.val + 2 < part.val.length by omega]
  have hidx3 : Slice.index_usize part (Std.Usize.wrapping_add atOff 3#usize) =
      ok (part.val[atOff.val + 3]'(by omega)) := by
    unfold Slice.index_usize; simp [h3, show atOff.val + 3 < part.val.length by omega]
  have ha_eq : Array.make 4#usize
      [part.val[atOff.val]'(by omega), part.val[atOff.val + 1]'(by omega),
       part.val[atOff.val + 2]'(by omega), part.val[atOff.val + 3]'(by omega)] = a := by
    apply array_eq_of_val_eq_f
    have halen : a.val.length = 4 := by have := a.property; scalar_tac
    apply List.ext_getElem
    · simp [halen]
    · intro k hk1 hk2
      have hk4 : k < 4 := by simp at hk1; exact hk1
      have hget : a.val[k]'hk2 = part.val[atOff.val + k]'(by omega) := by
        simp only [ha, hsub, List.getElem_take, List.getElem_drop]
      rw [hget]
      interval_cases k <;> rfl
  unfold AspisX1.aspis_r1_cost_probe.r1_wire.validated_limb
  simp only [Aeneas.Std.lift, bind_ok, hidx0, hidx1, hidx2, hidx3, ha_eq]

private theorem slice_range_ok_val (s : Slice U8) (a b : Usize) (sub : Slice U8)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := a, «end» := b } = ok sub) :
    a.val ≤ b.val ∧ b.val ≤ s.val.length ∧ sub.val = (s.val.drop a.val).take (b.val - a.val) := by
  by_cases hc : a.val ≤ b.val ∧ b.val ≤ s.val.length
  · obtain ⟨sub', hsub', hsub'v, _⟩ := wp_to_ok_f
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := a, «end» := b } s
        (by change a.val ≤ b.val; exact hc.1) (by change b.val ≤ s.val.length; exact hc.2))
    have hEq : sub' = sub := ok_inj (hsub'.symm.trans h)
    refine ⟨hc.1, hc.2, ?_⟩
    rw [← hEq, hsub'v, List.slice]
  · unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
      core.slice.index.SliceIndexRangeUsizeSlice.index at h
    dsimp only at h
    split at h
    · rename_i hok; exact absurd hok hc
    · exact absurd h (fail_ne_ok _ _)

private theorem checked_k_at_implies_validated_limbs (bytes : Slice U8) (value : Usize)
    (q : ProverAspis.aspis_core.field.QM31)
    (h32 : 32 * value.val + 32 ≤ bytes.val.length)
    (h32_lt : 32 * value.val + 32 < 2 ^ 32)
    (h : ProverAspis.r1_wire.checked_k_at bytes value = ok (some q)) :
    PVQM31.CanonQM31 q ∧
    ∃ part : Slice U8,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
        { start := Std.Usize.wrapping_mul 32#usize value,
          «end» := Std.Usize.wrapping_add (Std.Usize.wrapping_mul 32#usize value) 32#usize } = ok part ∧
      AspisX1.aspis_r1_cost_probe.r1_wire.validated_limb part 0#usize = ok q.c0.a ∧
      AspisX1.aspis_r1_cost_probe.r1_wire.validated_limb part 4#usize = ok q.c0.b ∧
      AspisX1.aspis_r1_cost_probe.r1_wire.validated_limb part 8#usize = ok q.c1.a ∧
      AspisX1.aspis_r1_cost_probe.r1_wire.validated_limb part 12#usize = ok q.c1.b := by
  have h32v : (Std.Usize.wrapping_mul 32#usize value).val = 32 * value.val := by
    have h32c : (32#usize : Usize).val = 32 := rfl
    have h := PlatformWord.usize_wrapping_mul_val 32#usize value (by rw [h32c]; omega)
    rw [h32c] at h; exact h
  have h32v32 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 32#usize value) 32#usize).val =
      32 * value.val + 32 := by
    have h32c : (32#usize : Usize).val = 32 := rfl
    have h := PlatformWord.usize_wrapping_add_val (Std.Usize.wrapping_mul 32#usize value) 32#usize
      (by rw [h32v, h32c]; omega)
    rw [h32v, h32c] at h; exact h
  have h32v16 : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 32#usize value) 16#usize).val =
      32 * value.val + 16 := by
    have h16c : (16#usize : Usize).val = 16 := rfl
    have h := PlatformWord.usize_wrapping_add_val (Std.Usize.wrapping_mul 32#usize value) 16#usize
      (by rw [h32v, h16c]; omega)
    rw [h32v, h16c] at h; exact h
  have hpart_spec := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := Std.Usize.wrapping_mul 32#usize value,
      «end» := Std.Usize.wrapping_add (Std.Usize.wrapping_mul 32#usize value) 32#usize }
    bytes
    (by change (Std.Usize.wrapping_mul 32#usize value).val ≤
          (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 32#usize value) 32#usize).val; omega)
    (by change (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 32#usize value) 32#usize).val ≤
          bytes.val.length; omega)
  obtain ⟨part, hpart, hpart_v, _⟩ := wp_to_ok_f hpart_spec
  have hpart_val : part.val = (bytes.val.drop (32 * value.val)).take 32 := by
    rw [hpart_v, List.slice]; simp [h32v, h32v32]
  have hpart_len : part.val.length = 32 := by
    rw [hpart_val, List.length_take, List.length_drop]; omega
  unfold ProverAspis.r1_wire.checked_k_at at h
  simp only [Aeneas.Std.lift, bind_ok] at h
  obtain ⟨s16, hs16, h⟩ := ok_of_bind_ok h
  have ⟨_, _, hs16v⟩ := slice_range_ok_val bytes _ _ s16 hs16
  have hs16_eq : s16.val = part.val.take 16 := by
    rw [hs16v, h32v, h32v16, hpart_val, List.take_take]
    have : 32 * value.val + 16 - 32 * value.val = 16 := by omega
    rw [this, show min 16 32 = 16 by omega]
  unfold ProverAspis.aspis_core.field.QM31.from_le_bytes at h
  obtain ⟨s08, hc0s, h⟩ := ok_of_bind_ok h
  have ⟨_, _, hs08v⟩ := slice_range_ok_val s16 _ _ s08 hc0s
  obtain ⟨oc0, hc0, h⟩ := ok_of_bind_ok h
  cases oc0 with
  | none => exact absurd (ok_inj h) (by intro hc; cases hc)
  | some v0 =>
    obtain ⟨s816, hc1s, h⟩ := ok_of_bind_ok h
    have ⟨_, _, hs816v⟩ := slice_range_ok_val s16 _ _ s816 hc1s
    obtain ⟨oc1, hc1, h⟩ := ok_of_bind_ok h
    cases oc1 with
    | none => exact absurd (ok_inj h) (by intro hc; cases hc)
    | some v1 =>
      have hq_eq : ({ c0 := v0, c1 := v1 } : ProverAspis.aspis_core.field.QM31) = q :=
        Option.some.inj (ok_inj h)
      rw [← hq_eq]
      have hcm : ∀ (sub8 : Slice U8) (v : ProverAspis.aspis_core.field.CM31) (off : Nat)
          (hoff : off + 8 ≤ 32),
          sub8.val = (part.val.drop off).take 8 →
          ProverAspis.aspis_core.field.CM31.from_le_bytes sub8 = ok (some v) →
          PVQM31.CanonCM31 v ∧
          AspisX1.aspis_r1_cost_probe.r1_wire.validated_limb part
            (Usize.ofNatCore off (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))) = ok v.a ∧
          AspisX1.aspis_r1_cost_probe.r1_wire.validated_limb part
            (Usize.ofNatCore (off + 4) (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega))) = ok v.b := by
        intro sub8 v off hoff hsub8 hcm_ok
        unfold ProverAspis.aspis_core.field.CM31.from_le_bytes at hcm_ok
        obtain ⟨sa, hs_a, hcm_ok⟩ := ok_of_bind_ok hcm_ok
        have ⟨_, _, hsav⟩ := slice_range_ok_val sub8 _ _ sa hs_a
        obtain ⟨ra, hra, hcm_ok⟩ := ok_of_bind_ok hcm_ok
        cases ra with
        | Err _ => exact absurd (ok_inj hcm_ok) (by intro hc; cases hc)
        | Ok aa =>
          have ⟨_, haav⟩ := try_from_slice_4_eq sa aa hra
          obtain ⟨oma, hma, hcm_ok⟩ := ok_of_bind_ok hcm_ok
          cases oma with
          | none => exact absurd (ok_inj hcm_ok) (by intro hc; cases hc)
          | some ma =>
            obtain ⟨hma_eq, cma⟩ := m31_from_le_bytes_some_spec aa ma hma
            obtain ⟨sb, hs_b, hcm_ok⟩ := ok_of_bind_ok hcm_ok
            have ⟨_, _, hsbv⟩ := slice_range_ok_val sub8 _ _ sb hs_b
            obtain ⟨rb, hrb, hcm_ok⟩ := ok_of_bind_ok hcm_ok
            cases rb with
            | Err _ => exact absurd (ok_inj hcm_ok) (by intro hc; cases hc)
            | Ok ab =>
              have ⟨_, habv⟩ := try_from_slice_4_eq sb ab hrb
              obtain ⟨omb, hmb, hcm_ok⟩ := ok_of_bind_ok hcm_ok
              cases omb with
              | none => exact absurd (ok_inj hcm_ok) (by intro hc; cases hc)
              | some mb =>
                obtain ⟨hmb_eq, cmb⟩ := m31_from_le_bytes_some_spec ab mb hmb
                have hv_eq : ({ a := ma, b := mb } : ProverAspis.aspis_core.field.CM31) = v :=
                  Option.some.inj (ok_inj hcm_ok)
                rw [← hv_eq]
                refine ⟨⟨cma, cmb⟩, ?_, ?_⟩
                · rw [hma_eq]
                  apply validated_limb_eq_of_slice part _ sa aa
                  · rw [PlatformWord.usize_ofNatCore_val]; omega
                  · rw [PlatformWord.usize_ofNatCore_val]; omega
                  · rw [PlatformWord.usize_ofNatCore_val, hsav, hsub8]
                    have h0 : (0#usize : Usize).val = 0 := rfl
                    have h4 : (4#usize : Usize).val = 4 := rfl
                    rw [h0, h4]; simp [List.take_take]
                  · exact haav
                · rw [hmb_eq]
                  apply validated_limb_eq_of_slice part _ sb ab
                  · rw [PlatformWord.usize_ofNatCore_val]; omega
                  · rw [PlatformWord.usize_ofNatCore_val]; omega
                  · rw [PlatformWord.usize_ofNatCore_val, hsbv, hsub8,
                      List.drop_take, List.drop_drop, List.take_take]
                    have h4 : (4#usize : Usize).val = 4 := rfl
                    have h8 : (8#usize : Usize).val = 8 := rfl
                    rw [h4, h8]; simp [show 8 - 4 = 4 by omega]
                  · exact habv
      have hs08_part : s08.val = (part.val.drop 0).take 8 := by
        have h0 : (0#usize : Usize).val = 0 := rfl
        have h8 : (8#usize : Usize).val = 8 := rfl
        rw [hs08v, hs16_eq, h0, h8, List.drop_zero, List.take_take]
        simp
      have hs816_part : s816.val = (part.val.drop 8).take 8 := by
        have h8 : (8#usize : Usize).val = 8 := rfl
        have h16 : (16#usize : Usize).val = 16 := rfl
        rw [hs816v, hs16_eq, h8, h16, List.drop_take, List.take_take]
        simp [show 16 - 8 = 8 by omega]
      obtain ⟨cv0, hl0, hl4⟩ := hcm s08 v0 0 (by omega) hs08_part hc0
      obtain ⟨cv1, hl8, hl12⟩ := hcm s816 v1 8 (by omega) hs816_part hc1
      have hu0 : Usize.ofNatCore 0 (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)) = 0#usize := by
        apply UScalar.eq_of_val_eq; rw [PlatformWord.usize_ofNatCore_val]; rfl
      have hu4 : Usize.ofNatCore 4 (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)) = 4#usize := by
        apply UScalar.eq_of_val_eq; rw [PlatformWord.usize_ofNatCore_val]; rfl
      have hu8 : Usize.ofNatCore 8 (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)) = 8#usize := by
        apply UScalar.eq_of_val_eq; rw [PlatformWord.usize_ofNatCore_val]; rfl
      have hu12 : Usize.ofNatCore 12 (PlatformWord.lt_two_pow_usize_numBits_of_lt_2_32 (by omega)) = 12#usize := by
        apply UScalar.eq_of_val_eq; rw [PlatformWord.usize_ofNatCore_val]; rfl
      rw [hu0] at hl0; rw [hu4] at hl4; rw [hu8] at hl8; rw [hu12] at hl12
      exact ⟨⟨cv0, cv1⟩, part, hpart, hl0, hl4, hl8, hl12⟩

private theorem array_update_mapArray {α β : Type} {N : Usize} (f : α → β)
    (a : Array α N) (idx : Usize) (x : α) (a' : Array α N)
    (h : Array.update a idx x = ok a') :
    Array.update (mapArray f a) idx (f x) = ok (mapArray f a') := by
  have hlt : idx.val < a.val.length := by
    by_contra hge
    have hnone : a[idx]? = none := by
      change a.val[idx.val]? = none
      exact List.getElem?_eq_none (Nat.le_of_not_lt hge)
    unfold Array.update at h
    rw [hnone] at h
    exact absurd h (fail_ne_ok _ _)
  have hlt1 : idx.val < a.length := hlt
  obtain ⟨a1, ha1, ha1v⟩ := wp_to_ok_f (Array.update_spec a idx x hlt1)
  have h1 : a1 = a' := ok_inj (ha1.symm.trans h)
  subst h1
  have hlt2 : idx.val < (mapArray f a).length := by
    change idx.val < (mapArray f a).val.length
    rw [(mapArray f a).property, ← a.property]
    exact hlt
  obtain ⟨a2, ha2, ha2v⟩ := wp_to_ok_f (Array.update_spec (mapArray f a) idx (f x) hlt2)
  rw [ha2]
  congr 1
  apply array_eq_of_val_eq_f
  rw [ha2v, ha1v, Array.set_val_eq]
  change (mapListN f a.list).toList.set idx.val (f x) = (mapListN f (a.set idx x).list).toList
  rw [mapListN_toList, mapListN_toList]
  have hset : (a.set idx x).list.toList = a.list.toList.set idx.val x := Array.set_val_eq a idx x
  rw [hset, List.map_set]

private theorem decode_checked_k_bytes_loop_implies_validated
    {N : Usize} (bytes : Slice U8) (row : U8) (offset_values : Usize)
    (hblen : 32 * N.val ≤ bytes.val.length)
    (h32N : 32 * N.val < 2 ^ 32) :
    ∀ k (value : Usize) (out : Array ProverAspis.aspis_core.field.QM31 N)
      (out1 : Array ProverAspis.aspis_core.field.QM31 N)
      (hvk : value.val + k = N.val),
      (∀ j (hj : j < value.val), PVQM31.CanonQM31 (out.val[j]'(by have := out.property; omega))) →
      ProverAspis.r1_wire.decode_checked_k_bytes_loop bytes row offset_values out value none =
        ok (out1, none) →
      AspisX1.aspis_r1_cost_probe.r1_wire.validated_values_loop bytes (mapArray trQM31 out) value =
        ok (mapArray trQM31 out1) ∧
      (∀ j (hj : j < N.val), PVQM31.CanonQM31 (out1.val[j]'(by have := out1.property; omega))) := by
  intro k
  induction k with
  | zero =>
    intro value out out1 hvk hc h
    have hge : ¬ (value < N) := by change ¬ (value.val < N.val); omega
    unfold ProverAspis.r1_wire.decode_checked_k_bytes_loop at h
    rw [loop_step_f] at h; dsimp only at h
    unfold ProverAspis.r1_wire.decode_checked_k_bytes_loop.body at h
    simp only [hge, ↓reduceIte, bind_ok] at h
    have hout : out = out1 := (Prod.mk.inj (ok_inj h)).1
    subst hout
    refine ⟨?_, fun j hj => hc j (by omega)⟩
    unfold AspisX1.aspis_r1_cost_probe.r1_wire.validated_values_loop
    rw [loop_step_f]; dsimp only
    unfold AspisX1.aspis_r1_cost_probe.r1_wire.validated_values_loop.body
    simp [hge]
  | succ k ih =>
    intro value out out1 hvk hc h
    have hvlt : value < N := by change value.val < N.val; omega
    unfold ProverAspis.r1_wire.decode_checked_k_bytes_loop at h
    rw [loop_step_f] at h; dsimp only at h
    unfold ProverAspis.r1_wire.decode_checked_k_bytes_loop.body at h
    simp only [hvlt, ↓reduceIte, core.option.Option.is_none] at h
    obtain ⟨cf, hbody, hcont⟩ := ok_of_bind_ok h
    obtain ⟨o, hck, hbody⟩ := ok_of_bind_ok hbody
    cases o with
    | none =>
      simp only [Aeneas.Std.lift, bind_ok] at hbody
      have hcf := ok_inj hbody
      rw [← hcf] at hcont
      have hstep : ProverAspis.r1_wire.decode_checked_k_bytes_loop bytes row offset_values out
          (Std.Usize.wrapping_add value 1#usize)
          (some (ProverAspis.r1_wire.Error.NonCanonical row (Std.Usize.wrapping_add offset_values value))) =
          ok (out, some (ProverAspis.r1_wire.Error.NonCanonical row (Std.Usize.wrapping_add offset_values value))) := by
        unfold ProverAspis.r1_wire.decode_checked_k_bytes_loop
        rw [loop_step_f]; dsimp only
        unfold ProverAspis.r1_wire.decode_checked_k_bytes_loop.body
        by_cases hlt' : Std.Usize.wrapping_add value 1#usize < N <;>
          simp [hlt', core.option.Option.is_none]
      change ProverAspis.r1_wire.decode_checked_k_bytes_loop bytes row offset_values out
          (Std.Usize.wrapping_add value 1#usize)
          (some (ProverAspis.r1_wire.Error.NonCanonical row (Std.Usize.wrapping_add offset_values value))) =
          ok (out1, none) at hcont
      rw [hstep] at hcont
      exact absurd (Prod.mk.inj (ok_inj hcont)).2 (Option.some_ne_none _)
    | some q =>
      obtain ⟨pair, hpair, hbody⟩ := ok_of_bind_ok hbody
      obtain ⟨out', hupd, hpair_eq⟩ := ok_of_bind_ok hpair
      have hpeq := ok_inj hpair_eq
      rw [← hpeq] at hbody
      simp only [Aeneas.Std.lift, bind_ok] at hbody
      have hcf := ok_inj hbody
      rw [← hcf] at hcont
      obtain ⟨cq, part, hpart, hl0, hl4, hl8, hl12⟩ :=
        checked_k_at_implies_validated_limbs bytes value q (by omega) (by omega) hck
      have hv1 : (Std.Usize.wrapping_add value 1#usize).val = value.val + 1 :=
        PlatformWord.usize_wrapping_add_one value (by omega)
      have hout'_v : out'.val = out.val.set value.val q := by
        have hlt_out : value.val < out.length := by
          change value.val < out.val.length; have := out.property; omega
        obtain ⟨a1, ha1, ha1v⟩ := wp_to_ok_f (Array.update_spec out value q hlt_out)
        have : a1 = out' := ok_inj (ha1.symm.trans hupd)
        rw [← this, ha1v, Array.set_val_eq]
      have hc' : ∀ j (hj : j < (Std.Usize.wrapping_add value 1#usize).val),
          PVQM31.CanonQM31 (out'.val[j]'(by have := out'.property; omega)) := by
        intro j hj
        have hget : out'.val[j]'(by have := out'.property; omega) =
            (out.val.set value.val q)[j]'(by rw [← hout'_v]; have := out'.property; omega) := by
          simp only [hout'_v]
        rw [hget]
        by_cases hjeq : j = value.val
        · subst hjeq; simp [cq]
        · rw [List.getElem_set_ne (Ne.symm hjeq)]
          exact hc j (by omega)
      have hrec_pa : ProverAspis.r1_wire.decode_checked_k_bytes_loop bytes row offset_values out'
          (Std.Usize.wrapping_add value 1#usize) none = ok (out1, none) := hcont
      obtain ⟨hrec_x1, hcanon_out1⟩ :=
        ih (Std.Usize.wrapping_add value 1#usize) out' out1 (by omega) hc' hrec_pa
      refine ⟨?_, hcanon_out1⟩
      have hupd_x1 := array_update_mapArray trQM31 out value q out' hupd
      have hbody_x1 : AspisX1.aspis_r1_cost_probe.r1_wire.validated_values_loop.body bytes
          (mapArray trQM31 out) value =
          ok (.cont (mapArray trQM31 out', Std.Usize.wrapping_add value 1#usize)) := by
        unfold AspisX1.aspis_r1_cost_probe.r1_wire.validated_values_loop.body
        simp only [hvlt, ↓reduceIte, Aeneas.Std.lift, bind_ok, hpart, hl0, hl4, hl8, hl12]
        have hq_tr : ({ c0 := { a := q.c0.a, b := q.c0.b }, c1 := { a := q.c1.a, b := q.c1.b } } :
            AspisX1.aspis_core.field.QM31) = trQM31 q := rfl
        rw [hq_tr, hupd_x1, bind_ok]
      unfold AspisX1.aspis_r1_cost_probe.r1_wire.validated_values_loop
      rw [loop_step_f]; dsimp only
      rw [hbody_x1, bind_ok]
      exact hrec_x1

/-- **Cluster 3 (`r1_wire.ValidatedRecord.decode_k`) Bridge (`ProverAspis` → `AspisX1`)**:
Whenever `ProverAspis.r1_wire.ValidatedRecord.decode_k` returns `ok (.Ok arr)`,
`AspisX1...r1_wire.ValidatedRecord.decode_k` returns `ok (.Ok (mapArray trQM31 arr))` and every
decoded `QM31` element is canonical. -/
theorem pa_decode_k_ok_implies_x1
    (N : Usize) (self : ProverAspis.r1_wire.ValidatedRecord) (offset_values : Usize)
    (arr : Array ProverAspis.aspis_core.field.QM31 N)
    (h32N : 32 * N.val < 2 ^ 32)
    (h : ProverAspis.r1_wire.ValidatedRecord.decode_k N self offset_values = ok (.Ok arr)) :
    AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k N
      (trValidatedRecord self) offset_values = ok (.Ok (mapArray trQM31 arr)) ∧
    (∀ j (hj : j < N.val), PVQM31.CanonQM31 (arr.val[j]'(by have := arr.property; omega))) := by
  unfold ProverAspis.r1_wire.ValidatedRecord.decode_k at h
  unfold AspisX1.aspis_r1_cost_probe.r1_wire.ValidatedRecord.decode_k
  by_cases hrow : self.row < 14#u8
  · simp only [hrow, ↓reduceIte] at h
    exact absurd (ok_inj h) (by intro hc; cases hc)
  · have hrow' : ¬ ((trValidatedRecord self).row < 14#u8) := hrow
    simp only [hrow, hrow', ↓reduceIte, Aeneas.Std.lift, bind_ok] at h ⊢
    cases ho : Usize.checked_mul offset_values 32#usize with
    | none =>
      simp only [ho] at h
      exact absurd (ok_inj h) (by intro hc; cases hc)
    | some v =>
      simp only [ho] at h ⊢
      cases ho1 : Usize.checked_mul N 32#usize with
      | none =>
        simp only [ho1] at h
        exact absurd (ok_inj h) (by intro hc; cases hc)
      | some v1 =>
        simp only [ho1] at h ⊢
        have hv1_val : v1.val = 32 * N.val := by
          have hspec := Usize.checked_mul_bv_spec N 32#usize
          rw [ho1] at hspec
          have h32 : (32#usize : Usize).val = 32 := rfl
          have h1 : v1.val = N.val * (32#usize : Usize).val := hspec.2.1
          rw [h1, h32]; omega
        cases ho2 : Usize.checked_add v v1 with
        | none =>
          simp only [ho2] at h
          exact absurd (ok_inj h) (by intro hc; cases hc)
        | some v2 =>
          simp only [ho2] at h ⊢
          have hv2_val : v2.val = v.val + v1.val := by
            have hspec := Usize.checked_add_bv_spec v v1
            rw [ho2] at hspec
            exact hspec.2.1
          rw [← pa_validated_record_payload_eq_x1]
          obtain ⟨s, hpay, h⟩ := ok_of_bind_ok h
          rw [hpay, bind_ok]
          obtain ⟨o3, hget, h⟩ := ok_of_bind_ok h
          rw [hget, bind_ok]
          cases o3 with
          | none => exact absurd (ok_inj h) (by intro hc; cases hc)
          | some v3 =>
            have hv3_len : v3.val.length = 32 * N.val := by
              by_cases hc : v.val ≤ v2.val ∧ v2.val ≤ s.val.length
              · obtain ⟨sub', hsub', hsub'v, _⟩ := wp_to_ok_f
                  (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := v, «end» := v2 } s
                    (by change v.val ≤ v2.val; exact hc.1) (by change v2.val ≤ s.val.length; exact hc.2))
                unfold core.slice.Slice.get core.slice.index.SliceIndexRangeUsizeSlice
                  core.slice.index.SliceIndexRangeUsizeSlice.get at hget
                dsimp only at hget
                have hc' : v ≤ v2 ∧ v2.val ≤ s.length := hc
                simp only [hc', ↓reduceIte] at hget
                have hv3' : v3 = sub' := by
                  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at hsub'
                  dsimp only at hsub'
                  simp only [hc', ↓reduceIte] at hsub'
                  exact (Option.some.inj (ok_inj hget)).symm.trans (ok_inj hsub')
                rw [hv3', hsub'v, List.slice, List.length_take, List.length_drop]
                dsimp only
                omega
              · unfold core.slice.Slice.get core.slice.index.SliceIndexRangeUsizeSlice
                  core.slice.index.SliceIndexRangeUsizeSlice.get at hget
                dsimp only at hget
                have hc' : ¬ (v ≤ v2 ∧ v2.val ≤ s.length) := hc
                simp only [hc', ↓reduceIte] at hget
                exact absurd (ok_inj hget) (by intro hc; cases hc)
            unfold ProverAspis.r1_wire.decode_checked_k_bytes at h
            obtain ⟨pair, hloop, h⟩ := ok_of_bind_ok h
            rcases pair with ⟨out1, failed⟩
            cases failed with
            | some e => exact absurd (ok_inj h) (by intro hc; cases hc)
            | none =>
              have hout1 : out1 = arr := by have h1 := ok_inj h; injection h1
              subst hout1
              have hzero_map : mapArray trQM31
                  (Array.repeat N ProverAspis.aspis_core.field.QM31.ZERO) =
                  Array.repeat N AspisX1.aspis_core.field.QM31.ZERO := by
                apply array_eq_of_val_eq_f
                change (mapListN trQM31 (Array.repeat N ProverAspis.aspis_core.field.QM31.ZERO).list).toList =
                  (Array.repeat N AspisX1.aspis_core.field.QM31.ZERO).val
                rw [mapListN_toList]
                change (Array.repeat N ProverAspis.aspis_core.field.QM31.ZERO).val.map trQM31 =
                  (Array.repeat N AspisX1.aspis_core.field.QM31.ZERO).val
                rw [Array.repeat_val, Array.repeat_val, List.map_replicate, trQM31_zero]
              obtain ⟨hx1_loop, hcanon⟩ :=
                decode_checked_k_bytes_loop_implies_validated v3 self.row offset_values
                  (by omega) h32N N.val 0#usize _ out1 (by simp)
                  (fun j hj => by change j < 0 at hj; omega) hloop
              rw [hzero_map] at hx1_loop
              unfold AspisX1.aspis_r1_cost_probe.r1_wire.validated_values
              dsimp only
              rw [hx1_loop, bind_ok]
              exact ⟨rfl, hcanon⟩

#print axioms pa_qm31_mul_eq_x1
#print axioms pa_qm31_square_eq_x1
#print axioms pa_prepared_qm31_mul_eq_x1
#print axioms pa_wide_mul_eq_x1
#print axioms pa_wide_mul_qm31_eq_x1
#print axioms pa_weights_field_eq_x1
#print axioms pa_verifier_polynomial_iff_x1
#print axioms pa_finish_relation_round_iff_x1
#print axioms pa_decode_k_ok_implies_x1

end CpLink.VerifyBridge
end
