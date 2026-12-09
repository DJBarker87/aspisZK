import CpVerifTermPackedA
import AspisSemanticPoseidonOracle
import AspisSemanticSelectorModel
import AspisSemanticEqualityValue

/-!
# Poseidon Oracle, Point Selectors & Equality Value Cross-Emission Bridge (`ProverAspis` ↔ `AspisX1`)

Bridges the remaining textually-identical (modulo `QM31.mul`, `QM31.square`,
`PreparedQm31Multiplier.mul`, and `Array.map`) subcomponents of `r0.Public.terminal_qm31`:
1. `Selectors.boxed_at_point` (`pa_selectors_boxed_at_point_eq_x1`)
2. `poseidon_selectors` (`pa_poseidon_selectors_eq_x1`)
3. `evaluate_state_only_poseidon_oracle_projected` (`pa_poseidon_oracle_eq_x1`)
4. `equality_value` (`pa_equality_value_eq_x1`)

Every theorem produces BOTH `PA = ok out_pa` and `X1 = ok (tr out_pa)` together with
canonicality of `out_pa`, giving both PA → X1 and X1 → PA by determinism.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open Aeneas Aeneas.Std Result
open AspisV8R15.ExactTowerBase
open CpLink.VerifyBridge

namespace CpVerif
namespace PoseidonBridge

open PackedBridge

/-! ## 1. Low-Level Identical Helpers (`PreparedQm31Multiplier.new`, `array_from_fn_copy`, `Array.map`) -/

def trPoseidonSelectors
    (s : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonSelectors) :
    AspisX1.aspis_statement.state_only_poseidon.StateOnlyPoseidonSelectors :=
  { block := trQM31 s.block, «local» := mapArray trQM31 s.local }

theorem mapRes_id_p {α : Type} (r : Result α) : mapRes id r = r := by
  cases r <;> simp [mapRes]

theorem mapArray_id_p {α : Type} {N : Usize} (a : Array α N) : mapArray id a = a := by
  apply array_ext_v; intro j; simp [mapArray_val]

theorem itree_admissible_fail {α β : Type} (Q : α → Error → Prop) :
    Lean.Order.admissible (fun F : α → Result β => ∀ a e, F a = fail e → Q a e) := by
  refine Lean.Order.admissible_pi_apply (fun a (r : Result β) => ∀ e, r = fail e → Q a e) fun a => ?_
  intro c hch hc e hsup
  unfold Result.fail Result.vis at hc hsup
  unfold Result at c hch hc hsup
  change @Lean.Order.CCPO.csup (Aeneas.Data.Coinductive.ITree RustEffect β)
      (Aeneas.Data.Coinductive.instCCPOCoIndOfInhabitedPUnit (Aeneas.Data.Coinductive.ITreeF RustEffect β)) c hch =
    Aeneas.Data.Coinductive.ITree.vis (RustEffect.Input.fail e) PEmpty.elim at hsup
  obtain ⟨k', hmem⟩ := Aeneas.Data.Coinductive.ITree.csup_vis_mem hch hsup
  have hk' : k' = PEmpty.elim := funext fun x => PEmpty.elim x
  subst hk'
  exact hc _ hmem e rfl

private theorem fail_inj_p {α : Type} {e1 e2 : Error} (h : (fail e1 : Result α) = fail e2) : e1 = e2 := by
  unfold Result.fail Result.vis at h
  unfold Result at h
  have h1 := Aeneas.Data.Coinductive.vis_inj_effect h
  injection h1

private theorem ok_ne_fail_p {α : Type} (a : α) (e : Error) : (ok a : Result α) ≠ fail e := by
  intro h; exact absurd h.symm (fail_ne_ok_l e a)

private theorem div_ne_fail_p {α : Type} (e : Error) : (Result.div : Result α) ≠ fail e := by
  intro h; simp at h

private theorem div_ne_ok_p {α : Type} (a : α) : (Result.div : Result α) ≠ ok a := by
  intro h; simp at h

theorem loop_map_st_fail {α₁ α₂ β₁ β₂ : Type} (mapSt : α₁ → α₂) (g : β₁ → β₂)
    (f₁ : α₁ → Result (ControlFlow α₁ β₁)) (f₂ : α₂ → Result (ControlFlow α₂ β₂))
    (hstep : ∀ a, f₂ (mapSt a) = mapRes (CpLink.VerifyBridge.mapCF2 mapSt g) (f₁ a)) :
    ∀ a e, loop f₁ a = fail e → loop f₂ (mapSt a) = fail e := by
  apply loop.fixpoint_induct (body := f₁)
    (motive := fun F => ∀ a e, F a = fail e → loop f₂ (mapSt a) = fail e)
  · exact itree_admissible_fail (fun a e => loop f₂ (mapSt a) = fail e)
  · intro F ih a e h
    dsimp only at h
    rw [loop.eq_1, hstep a]
    cases hf : f₁ a with
    | ret cf =>
      rw [hf, bind_ok] at h
      rw [mapRes_ok, bind_ok]
      cases cf with
      | cont a' => exact ih a' e h
      | done b => exact absurd h (ok_ne_fail_p b e)
    | vis i k =>
      obtain ⟨e', he'⟩ := result_vis_eq_fail i k
      rw [hf, he', bind_fail] at h
      have heeq := fail_inj_p h
      subst heeq
      rw [he', mapRes_fail, bind_fail]
    | div =>
      rw [hf, bind_div] at h
      exact absurd h (div_ne_fail_p e)

theorem loop_map_st_fail_rev {α₁ α₂ β₁ β₂ : Type} (mapSt : α₁ → α₂) (g : β₁ → β₂)
    (f₁ : α₁ → Result (ControlFlow α₁ β₁)) (f₂ : α₂ → Result (ControlFlow α₂ β₂))
    (hstep : ∀ a, f₂ (mapSt a) = mapRes (CpLink.VerifyBridge.mapCF2 mapSt g) (f₁ a)) :
    ∀ a₂ e, loop f₂ a₂ = fail e → ∀ a₁, mapSt a₁ = a₂ → loop f₁ a₁ = fail e := by
  apply loop.fixpoint_induct (body := f₂)
    (motive := fun F => ∀ a₂ e, F a₂ = fail e → ∀ a₁, mapSt a₁ = a₂ → loop f₁ a₁ = fail e)
  · exact itree_admissible_fail (fun a₂ e => ∀ a₁, mapSt a₁ = a₂ → loop f₁ a₁ = fail e)
  · intro F ih a₂ e h a₁ hmap
    subst hmap
    dsimp only at h
    rw [hstep a₁] at h
    rw [loop.eq_1]
    cases hf : f₁ a₁ with
    | ret cf =>
      rw [hf, mapRes_ok, bind_ok] at h
      rw [bind_ok]
      cases cf with
      | cont a' => exact ih (mapSt a') e h a' rfl
      | done b => exact absurd h (ok_ne_fail_p (g b) e)
    | vis i k =>
      obtain ⟨e', he'⟩ := result_vis_eq_fail i k
      rw [hf, he', mapRes_fail, bind_fail] at h
      have heeq := fail_inj_p h
      subst heeq
      rw [he', bind_fail]
    | div =>
      rw [hf] at h
      simp only [mapRes, bind_div] at h
      exact absurd h (div_ne_fail_p e)

theorem loop_map_eq {α₁ α₂ β₁ β₂ : Type} (mapSt : α₁ → α₂) (g : β₁ → β₂)
    (f₁ : α₁ → Result (ControlFlow α₁ β₁)) (f₂ : α₂ → Result (ControlFlow α₂ β₂))
    (hstep : ∀ a, f₂ (mapSt a) = mapRes (CpLink.VerifyBridge.mapCF2 mapSt g) (f₁ a)) (a : α₁) :
    loop f₂ (mapSt a) = mapRes g (loop f₁ a) := by
  have hcf_eq : ∀ cf, CpLink.VerifyBridge.mapCF2 mapSt g cf = PackedBridge.mapCF2 mapSt g cf :=
    fun cf => by cases cf <;> rfl
  have hok : ∀ b, loop f₁ a = ok b → loop f₂ (mapSt a) = ok (g b) :=
    loop_map_st_ok mapSt g f₁ f₂ (fun s cf h1 => by rw [hstep s, h1, mapRes_ok, hcf_eq]) a
  have hok_rev : ∀ b₂, loop f₂ (mapSt a) = ok b₂ → ∃ b₁, loop f₁ a = ok b₁ ∧ g b₁ = b₂ :=
    loop_map_st_ok_rev mapSt g f₁ f₂ (fun s cf₂ h2 => by
      rw [hstep s] at h2
      cases h1 : f₁ s with
      | ret cf₁ => rw [h1, mapRes_ok, hcf_eq] at h2; exact ⟨cf₁, rfl, ok_inj_l h2⟩
      | vis i k =>
        obtain ⟨e, he⟩ := result_vis_eq_fail i k
        rw [h1, he, mapRes_fail] at h2
        exact absurd h2 (fail_ne_ok_l e cf₂)
      | div =>
        rw [h1] at h2
        simp only [mapRes, bind_div] at h2
        exact absurd h2 (div_ne_ok_p cf₂)) a
  have hfail := loop_map_st_fail mapSt g f₁ f₂ hstep a
  have hfail_rev : ∀ e, loop f₂ (mapSt a) = fail e → loop f₁ a = fail e :=
    fun e h => loop_map_st_fail_rev mapSt g f₁ f₂ hstep (mapSt a) e h a rfl
  cases h1 : loop f₁ a with
  | ret b => rw [hok b h1, mapRes_ok]
  | vis i k =>
    obtain ⟨e, he⟩ := result_vis_eq_fail i k
    rw [he] at h1 ⊢
    rw [hfail e h1, mapRes_fail]
  | div =>
    cases h2 : loop f₂ (mapSt a) with
    | ret b₂ =>
      obtain ⟨b₁, hb₁, _⟩ := hok_rev b₂ h2
      rw [h1] at hb₁; exact absurd hb₁ (div_ne_ok_p b₁)
    | vis i k =>
      obtain ⟨e, he⟩ := result_vis_eq_fail i k
      rw [he] at h2
      have := hfail_rev e h2
      rw [h1] at this; exact absurd this (div_ne_fail_p e)
    | div =>
      unfold mapRes; simp only [bind_div]

theorem loop_id_eq {α β : Type _}
    (f₁ f₂ : α → Result (ControlFlow α β))
    (hf : ∀ a, f₂ a = mapRes (CpLink.VerifyBridge.mapCF2 id id) (f₁ a))
    (a : α) :
    loop f₂ a = loop f₁ a := by
  have h := loop_map_eq id id f₁ f₂ hf a
  simpa [mapRes_id_p] using h

theorem array_from_fn_copy_map {T1 T2 F1 F2 : Type _} (N : Usize)
    (trT : T1 → T2) (trF : F1 → F2)
    (c1 : core.marker.Copy T1) (c2 : core.marker.Copy T2)
    (inst1 : core.ops.function.FnMut F1 Usize T1)
    (inst2 : core.ops.function.FnMut F2 Usize T2)
    (hcall : ∀ f i, inst2.call_mut (trF f) i = mapRes (fun p => (trT p.1, trF p.2)) (inst1.call_mut f i))
    (init : T1) (f : F1) :
    AspisX1.aspis_statement.array_from_fn_copy N c2 inst2 (trT init) (trF f) =
    mapRes (mapArray trT) (ProverAspis.aspis_statement.array_from_fn_copy N c1 inst1 init f) := by
  unfold ProverAspis.aspis_statement.array_from_fn_copy
    AspisX1.aspis_statement.array_from_fn_copy
    ProverAspis.aspis_statement.array_from_fn_copy_loop
    AspisX1.aspis_statement.array_from_fn_copy_loop
  let mapSt : (F1 × Array T1 N × Usize) → (F2 × Array T2 N × Usize) :=
    fun s => (trF s.1, mapArray trT s.2.1, s.2.2)
  have hstep : ∀ s,
      AspisX1.aspis_statement.array_from_fn_copy_loop.body inst2 (mapSt s).1 (mapSt s).2.1 (mapSt s).2.2 =
      mapRes (CpLink.VerifyBridge.mapCF2 mapSt (mapArray trT))
        (ProverAspis.aspis_statement.array_from_fn_copy_loop.body inst1 s.1 s.2.1 s.2.2) := by
    intro ⟨g, out, i⟩
    unfold ProverAspis.aspis_statement.array_from_fn_copy_loop.body
      AspisX1.aspis_statement.array_from_fn_copy_loop.body
    simp only [mapSt, lift, bind_tc_eq]
    split_ifs
    · rw [hcall, mapRes_bind_left, mapRes_bind]
      congr 1; funext ⟨t, g1⟩; simp! only
      rw [array_update_map, mapRes_bind_left, mapRes_bind]
      congr 1; funext out1
      simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]
    · simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]
  have hrep : Array.repeat N (trT init) = mapArray trT (Array.repeat N init) := by
    rw [mapArray_repeat]
  rw [hrep]
  exact loop_map_eq mapSt (mapArray trT) _ _ hstep (f, Array.repeat N init, 0#usize)

theorem pa_prepared_mul_new_eq_x1 (x : ProverAspis.aspis_core.field.QM31) :
    AspisX1.aspis_core.field.PreparedQm31Multiplier.new (trQM31 x) =
    mapRes trPreparedMul (ProverAspis.aspis_core.field.PreparedQm31Multiplier.new x) := by
  unfold ProverAspis.aspis_core.field.PreparedQm31Multiplier.new
    AspisX1.aspis_core.field.PreparedQm31Multiplier.new
    ProverAspis.aspis_core.field.PreparedQm31Multiplier.new.closure.Insts.CoreOpsFunctionFnTupleCM31ArrayM313.call
    AspisX1.aspis_core.field.PreparedQm31Multiplier.new.closure.Insts.CoreOpsFunctionFnTupleCM31ArrayM313.call
  simp only [trQM31, pa_m31_add_eq_x1, mapRes_bind, mapRes_ok]
  congr 1; funext a
  congr 1; funext a1
  rw [pa_cm31_add_eq_x1, mapRes_bind_left]
  congr 1

theorem pa_prepared_qm31_mul_eq_x1_tr (x : ProverAspis.aspis_core.field.QM31)
    (hx : PVQM31.CanonQM31 x) :
    ∃ p : ProverAspis.aspis_core.field.PreparedQm31Multiplier,
      ProverAspis.aspis_core.field.PreparedQm31Multiplier.new x = ok p ∧
      AspisX1.aspis_core.field.PreparedQm31Multiplier.new (trQM31 x) = ok (trPreparedMul p) ∧
      ∀ y : ProverAspis.aspis_core.field.QM31, PVQM31.CanonQM31 y →
        ∃ z : ProverAspis.aspis_core.field.QM31,
          ProverAspis.aspis_core.field.PreparedQm31Multiplier.mul p y = ok z ∧
          AspisX1.aspis_core.field.PreparedQm31Multiplier.mul (trPreparedMul p) (trQM31 y) = ok (trQM31 z) ∧
          PVQM31.CanonQM31 z := by
  obtain ⟨p1, p2, hp1, hp2, hmul⟩ := pa_prepared_qm31_mul_eq_x1 x hx
  have hp2_eq : p2 = trPreparedMul p1 := by
    have h := pa_prepared_mul_new_eq_x1 x
    rw [hp1, mapRes_ok] at h
    exact ok_inj_l (hp2.symm.trans h)
  subst hp2_eq
  exact ⟨p1, hp1, hp2, hmul⟩

/-! ## 2. `Selectors.boxed_at_point` and `poseidon_selectors` -/

private theorem pa_selectors_expand_inner_eq_x1 {N : Usize} (hN64 : N.val ≤ 64)
    (coord : ProverAspis.aspis_core.field.QM31) (hc : PVQM31.CanonQM31 coord)
    (p : ProverAspis.aspis_core.field.PreparedQm31Multiplier)
    (hmul : ∀ y, PVQM31.CanonQM31 y → ∃ z,
      ProverAspis.aspis_core.field.PreparedQm31Multiplier.mul p y = ok z ∧
      AspisX1.aspis_core.field.PreparedQm31Multiplier.mul (trPreparedMul p) (trQM31 y) = ok (trQM31 z) ∧
      PVQM31.CanonQM31 z) :
    ∀ (k : Nat) (idx : Usize) (hk : idx.val = k) (hbound : 2 * k ≤ N.val)
      (w : Array ProverAspis.aspis_core.field.QM31 N),
      (∀ j : Fin N.val, PVQM31.CanonQM31 (w.val[j.val]'(by rw [w.property]; exact j.isLt))) →
      ∃ out : Array ProverAspis.aspis_core.field.QM31 N,
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0 w p idx = ok out ∧
        AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0
          (mapArray trQM31 w) (trPreparedMul p) idx = ok (mapArray trQM31 out) ∧
        (∀ j : Fin N.val, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) := by
  intro k; induction k with
  | zero =>
    intro idx hk _ w cw
    refine ⟨w, ?_, ?_, cw⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0
      rw [loop.eq_1]
      simp [uncurry, ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body,
        show ¬(idx > 0#usize) from by intro h; scalar_tac]
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0
      rw [loop.eq_1]
      simp [uncurry, AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body,
        show ¬(idx > 0#usize) from by intro h; scalar_tac]
  | succ k ih =>
    intro idx hk hbound w cw
    have hgt : idx > 0#usize := by scalar_tac
    have hi1_val : (Std.Usize.wrapping_sub idx 1#usize).val = k := by
      rw [Std.Usize.wrapping_sub, UScalar.wrapping_sub_val_eq, hk, show (1#usize).val = 1 from rfl]
      have hsz : 2 ^ 32 ≤ UScalar.size UScalarTy.Usize := by
        rw [UScalar.size]; exact PlatformWord.two_pow_32_le_two_pow_usize_numBits
      have : k + 1 + (UScalar.size UScalarTy.Usize - 1) = k + UScalar.size UScalarTy.Usize := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2k_val : (Std.Usize.wrapping_mul 2#usize (Std.Usize.wrapping_sub idx 1#usize)).val = 2 * k := by
      have hmul := usize_wrapping_mul_val 2#usize (Std.Usize.wrapping_sub idx 1#usize) (by rw [hi1_val]; scalar_tac)
      rw [hmul, hi1_val]; scalar_tac
    have h2k1_val : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize (Std.Usize.wrapping_sub idx 1#usize)) 1#usize).val =
        2 * k + 1 := by
      have hadd := usize_wrapping_add_val (Std.Usize.wrapping_mul 2#usize (Std.Usize.wrapping_sub idx 1#usize)) 1#usize
        (by rw [h2k_val]; scalar_tac)
      rw [hadd, h2k_val]; scalar_tac
    have hklt : k < N.val := by omega
    let parent := w.val[k]'(by rw [w.property]; exact hklt)
    obtain ⟨right, hr_pa, hr_x1, cr⟩ := hmul parent (cw ⟨k, hklt⟩)
    obtain ⟨q, hq_pa, cq, _⟩ := pa_qm31_sub_refines parent right (cw ⟨k, hklt⟩) cr
    have hq_x1 : AspisX1.aspis_core.field.QM31.sub (trQM31 parent) (trQM31 right) = ok (trQM31 q) := by
      rw [pa_qm31_sub_eq_x1, hq_pa, mapRes_ok]
    obtain ⟨w1, hw1_pa, ew1⟩ := array_update_eq w
      (Std.Usize.wrapping_mul 2#usize (Std.Usize.wrapping_sub idx 1#usize)) q (by rw [h2k_val]; omega)
    obtain ⟨w2, hw2_pa, ew2⟩ := array_update_eq w1
      (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize (Std.Usize.wrapping_sub idx 1#usize)) 1#usize)
      right (by rw [h2k1_val]; omega)
    have hw1_x1 : Array.update (mapArray trQM31 w)
        (Std.Usize.wrapping_mul 2#usize (Std.Usize.wrapping_sub idx 1#usize)) (trQM31 q) = ok (mapArray trQM31 w1) := by
      rw [array_update_map, hw1_pa, mapRes_ok]
    have hw2_x1 : Array.update (mapArray trQM31 w1)
        (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize (Std.Usize.wrapping_sub idx 1#usize)) 1#usize)
        (trQM31 right) = ok (mapArray trQM31 w2) := by
      rw [array_update_map, hw2_pa, mapRes_ok]
    have cw2 : ∀ j : Fin N.val, PVQM31.CanonQM31 (w2.val[j.val]'(by rw [w2.property]; exact j.isLt)) := by
      intro j; rw [ew2 j]; split_ifs
      · exact cr
      · rw [ew1 j]; split_ifs; exact cq; exact cw j
    obtain ⟨out, hpa, hx1, cout⟩ := ih (Std.Usize.wrapping_sub idx 1#usize) hi1_val (by omega) w2 cw2
    refine ⟨out, ?_, ?_, cout⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0
      rw [loop.eq_1]
      have hip := array_index_usize_eq w (Std.Usize.wrapping_sub idx 1#usize) (by rw [hi1_val]; exact hklt)
      have hip' : Array.index_usize w (Std.Usize.wrapping_sub idx 1#usize) = ok parent := by
        rw [hip]; congr 1; simp only [parent, hi1_val]
      have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body
          p w idx = ok (.cont (w2, Std.Usize.wrapping_sub idx 1#usize)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body
        simp only [hgt, ↓reduceIte, lift, bind_tc_eq, hip', hr_pa, hq_pa, hw1_pa, hw2_pa, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hpa
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0
      rw [loop.eq_1]
      have hip : Array.index_usize (mapArray trQM31 w) (Std.Usize.wrapping_sub idx 1#usize) = ok (trQM31 parent) := by
        rw [array_index_usize_map]
        have := array_index_usize_eq w (Std.Usize.wrapping_sub idx 1#usize) (by rw [hi1_val]; exact hklt)
        rw [this, mapRes_ok]; congr 1; simp only [parent, hi1_val]
      have hbody : AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body
          (trPreparedMul p) (mapArray trQM31 w) idx = ok (.cont (mapArray trQM31 w2, Std.Usize.wrapping_sub idx 1#usize)) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body
        simp only [hgt, ↓reduceIte, lift, bind_tc_eq, hip, hr_x1, hq_x1, hw1_x1, hw2_x1, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hx1

private theorem pa_selectors_expand_loop0_eq_x1 {N : Usize} (hN64 : N.val ≤ 64)
    (s : Slice ProverAspis.aspis_core.field.QM31)
    (hs : ∀ j : Fin s.val.length, PVQM31.CanonQM31 s.val[j.val]) :
    ∀ (k : Nat) (i : Nat) (len : Usize) (hk : i + k = s.val.length)
      (hbound : len.val * 2 ^ k ≤ N.val)
      (w : Array ProverAspis.aspis_core.field.QM31 N),
      (∀ j : Fin N.val, PVQM31.CanonQM31 (w.val[j.val]'(by rw [w.property]; exact j.isLt))) →
      ∃ out : Array ProverAspis.aspis_core.field.QM31 N,
        ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0
          { slice := s, i := i } w len = ok out ∧
        AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0
          { slice := mapSlice trQM31 s, i := i }
          (mapArray trQM31 w) len = ok (mapArray trQM31 out) ∧
        (∀ j : Fin N.val, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) := by
  intro k; induction k with
  | zero =>
    intro i len hk _ w cw
    have hnot : ¬(i < s.val.length) := by omega
    have hnot2 : ¬(i < (mapSlice trQM31 s).val.length) := by simp [mapSlice_val]; omega
    refine ⟨w, ?_, ?_, cw⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0
      rw [loop.eq_1]
      simp [uncurry, ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body,
        core.slice.iter.IteratorSliceIter.next, hnot]
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0
      rw [loop.eq_1]
      simp [uncurry, AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body,
        core.slice.iter.IteratorSliceIter.next, hnot2]
  | succ k ih =>
    intro i len hk hbound w cw
    have hilt : i < s.val.length := by omega
    have hilt2 : i < (mapSlice trQM31 s).val.length := by simp [mapSlice_val]; omega
    have hlt_len : i < s.len.val := by simp [Slice.len]; omega
    have hlt_len2 : i < (mapSlice trQM31 s).len.val := by simp [Slice.len, mapSlice_val]; omega
    let coord := s.val[i]'hilt
    obtain ⟨p, hp_pa, hp_x1, hmul⟩ := pa_prepared_qm31_mul_eq_x1_tr coord (hs ⟨i, hilt⟩)
    have h2len : 2 * len.val ≤ N.val := by
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have : len.val * (2 * 2 ^ k) ≤ N.val := by simpa [Nat.pow_succ, Nat.mul_comm] using hbound
      nlinarith
    obtain ⟨w1, hw1_pa, hw1_x1, cw1⟩ :=
      pa_selectors_expand_inner_eq_x1 hN64 coord (hs ⟨i, hilt⟩) p hmul len.val len rfl h2len w cw
    have hlen1_val : (Std.Usize.wrapping_mul len 2#usize).val = len.val * 2 := by
      have := usize_wrapping_mul_val len 2#usize (by scalar_tac)
      rw [this]; scalar_tac
    have hbound1 : (Std.Usize.wrapping_mul len 2#usize).val * 2 ^ k ≤ N.val := by
      rw [hlen1_val]
      have : len.val * 2 * 2 ^ k = len.val * 2 ^ (k + 1) := by ring
      omega
    obtain ⟨out, hpa, hx1, cout⟩ := ih (i + 1) (Std.Usize.wrapping_mul len 2#usize) (by omega) hbound1 w1 cw1
    refine ⟨out, ?_, ?_, cout⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0
      rw [loop.eq_1]
      have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body
          { slice := s, i := i } w len =
          ok (.cont ({ slice := s, i := i + 1 }, w1, Std.Usize.wrapping_mul len 2#usize)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body
        simp! only [core.slice.iter.IteratorSliceIter.next, hlt_len, ↓reduceDIte, lift, bind_ok]
        rw [show s[i] = coord from rfl, hp_pa, bind_ok, hw1_pa, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hpa
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0
      rw [loop.eq_1]
      have hbody : AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body
          { slice := mapSlice trQM31 s, i := i } (mapArray trQM31 w) len =
          ok (.cont ({ slice := mapSlice trQM31 s, i := i + 1 },
            mapArray trQM31 w1, Std.Usize.wrapping_mul len 2#usize)) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0.body
        simp! only [core.slice.iter.IteratorSliceIter.next, hlt_len2, ↓reduceDIte, lift, bind_ok]
        rw [show (mapSlice trQM31 s)[i] = trQM31 coord from by
            change (mapSlice trQM31 s).val[i] = trQM31 s.val[i]; simp [mapSlice_val],
          hp_x1, bind_ok, hw1_x1, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hx1

theorem pa_selectors_boxed_at_point_eq_x1
    (point : Array ProverAspis.aspis_core.field.QM31 10#usize)
    (hp : ∀ j : Fin 10, PVQM31.CanonQM31 (point.val[j.val]'(by rw [point.property]; exact j.isLt))) :
    ∃ s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors,
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point = ok s ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point (mapArray trQM31 point) =
        ok (trSelectors s) ∧
      CanonSelectors s := by
  let s_hi : Slice ProverAspis.aspis_core.field.QM31 :=
    Slice.from (point.val.slice 0 6) (by simp [List.slice_length, point.property]; scalar_tac)
  let s_lo : Slice ProverAspis.aspis_core.field.QM31 :=
    Slice.from (point.val.drop 6) (by simp [point.property]; scalar_tac)
  have hshi_len : s_hi.val.length = 6 := by simp [s_hi, Slice.from_val, List.slice_length, point.property]
  have hslo_len : s_lo.val.length = 4 := by simp [s_lo, Slice.from_val, point.property]
  have cshi : ∀ j : Fin s_hi.val.length, PVQM31.CanonQM31 s_hi.val[j.val] := by
    intro j
    have hj : j.val < 6 := by omega
    have : s_hi.val[j.val] = point.val[j.val]'(by rw [point.property]; scalar_tac) := by
      simp [s_hi, Slice.from_val, List.slice, List.getElem_take]
    rw [this]; exact hp ⟨j.val, by omega⟩
  have cslo : ∀ j : Fin s_lo.val.length, PVQM31.CanonQM31 s_lo.val[j.val] := by
    intro j
    have hj : j.val < 4 := by omega
    have : s_lo.val[j.val] = point.val[6 + j.val]'(by rw [point.property]; scalar_tac) := by
      simp [s_lo, Slice.from_val, List.getElem_drop]
    rw [this]; exact hp ⟨6 + j.val, by omega⟩
  obtain ⟨a64_0, ha64_0, ea64_0⟩ := array_update_eq
    (Array.repeat 64#usize ProverAspis.aspis_core.field.QM31.ZERO) 0#usize ProverAspis.aspis_core.field.QM31.ONE (by scalar_tac)
  obtain ⟨a16_0, ha16_0, ea16_0⟩ := array_update_eq
    (Array.repeat 16#usize ProverAspis.aspis_core.field.QM31.ZERO) 0#usize ProverAspis.aspis_core.field.QM31.ONE (by scalar_tac)
  have ca64_0 : ∀ j : Fin 64, PVQM31.CanonQM31 (a64_0.val[j.val]'(by rw [a64_0.property]; exact j.isLt)) := by
    intro j; rw [ea64_0 j]; split_ifs
    · exact CpLink.VerifyBridge.canon_qm31_one
    · simp only [Array.repeat, Array.from_val, List.getElem_replicate]; exact CpLink.VerifyBridge.canon_qm31_zero
  have ca16_0 : ∀ j : Fin 16, PVQM31.CanonQM31 (a16_0.val[j.val]'(by rw [a16_0.property]; exact j.isLt)) := by
    intro j; rw [ea16_0 j]; split_ifs
    · exact CpLink.VerifyBridge.canon_qm31_one
    · simp only [Array.repeat, Array.from_val, List.getElem_replicate]; exact CpLink.VerifyBridge.canon_qm31_zero
  obtain ⟨hi, hhi_pa, hhi_x1, chi⟩ :=
    pa_selectors_expand_loop0_eq_x1 (by decide) s_hi cshi 6 0 1#usize (by omega) (by scalar_tac) a64_0 ca64_0
  obtain ⟨lo, hlo_pa, hlo_x1, clo⟩ :=
    pa_selectors_expand_loop0_eq_x1 (by decide) s_lo cslo 4 0 1#usize (by omega) (by scalar_tac) a16_0 ca16_0
  have ha64_0_x1 : Array.update (Array.repeat 64#usize AspisX1.aspis_core.field.QM31.ZERO)
      0#usize AspisX1.aspis_core.field.QM31.ONE = ok (mapArray trQM31 a64_0) := by
    rw [← trQM31_zero_l, ← mapArray_repeat, ← trQM31_one_l, array_update_map, ha64_0, mapRes_ok]
  have ha16_0_x1 : Array.update (Array.repeat 16#usize AspisX1.aspis_core.field.QM31.ZERO)
      0#usize AspisX1.aspis_core.field.QM31.ONE = ok (mapArray trQM31 a16_0) := by
    rw [← trQM31_zero_l, ← mapArray_repeat, ← trQM31_one_l, array_update_map, ha16_0, mapRes_ok]
  have hidx_hi_pa : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice ProverAspis.aspis_core.field.QM31))
      point { «end» := 6#usize } = ok s_hi := by
    obtain ⟨s', hs', hs'val⟩ := wp_to_ok_l
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 6#usize } (Array.to_slice point)
        (by simp [Array.to_slice, Slice.from_val, point.property]))
    change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 6#usize } (Array.to_slice point) = ok s_hi
    rw [hs']; congr 1; apply Slice.ext; rw [hs'val.1]; simp [s_hi, Array.to_slice, Slice.from_val, List.slice]
  have hidx_lo_pa : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice ProverAspis.aspis_core.field.QM31))
      point { start := 6#usize } = ok s_lo := by
    obtain ⟨s', hs', hs'val⟩ := wp_to_ok_l
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := 6#usize } (Array.to_slice point)
        (by simp [Array.to_slice, Slice.from_val, point.property]))
    change core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := 6#usize } (Array.to_slice point) = ok s_lo
    rw [hs']; congr 1; apply Slice.ext; rw [hs'val.1]; simp [s_lo, Array.to_slice, Slice.from_val, List.slice]
  have hidx_hi_x1 : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice AspisX1.aspis_core.field.QM31))
      (mapArray trQM31 point) { «end» := 6#usize } = ok (mapSlice trQM31 s_hi) := by
    obtain ⟨s', hs', hs'val⟩ := wp_to_ok_l
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 6#usize } (Array.to_slice (mapArray trQM31 point))
        (by simp [Array.to_slice, Slice.from_val, (mapArray trQM31 point).property]))
    change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 6#usize } (Array.to_slice (mapArray trQM31 point)) = ok (mapSlice trQM31 s_hi)
    rw [hs']; congr 1; apply Slice.ext; rw [hs'val.1]
    simp [s_hi, mapSlice_val, Array.to_slice, Slice.from_val, mapArray_val, List.slice, List.map_take]
  have hidx_lo_x1 : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice AspisX1.aspis_core.field.QM31))
      (mapArray trQM31 point) { start := 6#usize } = ok (mapSlice trQM31 s_lo) := by
    obtain ⟨s', hs', hs'val⟩ := wp_to_ok_l
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := 6#usize } (Array.to_slice (mapArray trQM31 point))
        (by simp [Array.to_slice, Slice.from_val, (mapArray trQM31 point).property]))
    change core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := 6#usize } (Array.to_slice (mapArray trQM31 point)) = ok (mapSlice trQM31 s_lo)
    rw [hs']; congr 1; apply Slice.ext; rw [hs'val.1]
    simp [s_lo, mapSlice_val, Array.to_slice, Slice.from_val, mapArray_val, List.slice, List.map_drop]
  refine ⟨{ high := hi, low := lo }, ?_, ?_, ⟨chi, clo⟩⟩
  · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.at_point
      ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand
    simp only [hidx_hi_pa, ha64_0, hidx_lo_pa, ha16_0,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
    change (do
      let a ← ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0 { slice := s_hi, i := 0 } a64_0 1#usize
      let a1 ← ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0 { slice := s_lo, i := 0 } a16_0 1#usize
      ok ({ high := a, low := a1 } : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)) = _
    simp only [hhi_pa, hlo_pa, bind_tc_eq, bind_ok]
  · unfold AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point
      AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.at_point
      AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand
    simp only [hidx_hi_x1, ha64_0_x1, hidx_lo_x1, ha16_0_x1,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
    change (do
      let a ← AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0
        { slice := mapSlice trQM31 s_hi, i := 0 } (mapArray trQM31 a64_0) 1#usize
      let a1 ← AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0
        { slice := mapSlice trQM31 s_lo, i := 0 } (mapArray trQM31 a16_0) 1#usize
      ok ({ high := a, low := a1 } : AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)) = _
    simp only [hhi_x1, hlo_x1, bind_tc_eq, bind_ok, trSelectors]

theorem pa_poseidon_selectors_eq_x1
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (hs : CanonSelectors s) :
    ∃ sops : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonSelectors,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.poseidon_selectors s = ok sops ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.poseidon_selectors (trSelectors s) =
        ok (trPoseidonSelectors sops) ∧
      PVQM31.CanonQM31 sops.block ∧
      (∀ j : Fin 16, PVQM31.CanonQM31 (sops.local.val[j.val]'(by rw [sops.local.property]; exact j.isLt))) := by
  obtain ⟨q_pa, hq_pa, cq_pa, eq_pa⟩ := pa_sum_high_one_refines s 0#usize 57#usize (by scalar_tac) hs
  obtain ⟨q_x1, hq_x1, cq_x1, eq_x1⟩ := AspisRefine.Semantic.sum_high_one_refines (trSelectors s)
    0#usize 57#usize (by scalar_tac)
    (fun j => by simp only [trSelectors, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (hs.1 j))
  have hqeq : trQM31 q_pa = q_x1 := trQM31_eq_of_abs q_pa q_x1 cq_pa cq_x1 (eq_pa.trans eq_x1.symm)
  rw [← hqeq] at hq_x1
  refine ⟨{ block := q_pa, «local» := s.low }, ?_, ?_, cq_pa, hs.2⟩
  · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.poseidon_selectors
    simp only [lift, bind_tc_eq, hq_pa, bind_ok]
  · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.poseidon_selectors
    simp only [lift, bind_tc_eq, hq_x1, bind_ok]; rfl

/-! ## 3. Pure-Equality Linear Layers for Poseidon Oracle -/

theorem pa_extension_limbs_eq_x1 (q : ProverAspis.aspis_core.field.QM31) :
    AspisX1.aspis_statement.state_only_poseidon.extension_limbs (trQM31 q) =
    ProverAspis.aspis_statement.state_only_poseidon.extension_limbs q := by
  unfold ProverAspis.aspis_statement.state_only_poseidon.extension_limbs
    AspisX1.aspis_statement.state_only_poseidon.extension_limbs
  rfl

theorem pa_extension_from_raw_limbs_eq_x1 (limbs : Array U64 4#usize) :
    AspisX1.aspis_statement.state_only_poseidon.extension_from_raw_limbs limbs =
    mapRes trQM31 (ProverAspis.aspis_statement.state_only_poseidon.extension_from_raw_limbs limbs) := by
  have hred62 : ∀ x : U64,
      AspisX1.aspis_core.field.M31.reduce_u62 x = ProverAspis.aspis_core.field.M31.reduce_u62 x := by
    intro x
    unfold ProverAspis.aspis_core.field.M31.reduce_u62 AspisX1.aspis_core.field.M31.reduce_u62
      ProverAspis.aspis_core.field.reduce_u64 AspisX1.aspis_core.field.reduce_u64
    simp only [pa_P_eq_x1]
  unfold ProverAspis.aspis_statement.state_only_poseidon.extension_from_raw_limbs
    AspisX1.aspis_statement.state_only_poseidon.extension_from_raw_limbs
    ProverAspis.aspis_core.field.CM31.new AspisX1.aspis_core.field.CM31.new
  simp only [hred62, mapRes_bind]
  congr 1; funext i; congr 1; funext m; congr 1; funext i1; congr 1; funext m1
  simp only [bind_ok]
  congr 1; funext i2; congr 1; funext m2; congr 1; funext i3; congr 1; funext m3
  simp [mapRes_ok, trQM31, trCM31]

theorem pa_external_linear_lazy_row_eq_x1
    (input : Array (Array U32 4#usize) 4#usize) (output : Usize) :
    AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy_row input output =
    mapRes trQM31 (ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy_row input output) := by
  unfold ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy_row
    AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy_row
  have hfn : AspisX1.aspis_statement.array_from_fn_copy 4#usize core.marker.CopyU64
      AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      0#u64 (input, output) =
    ProverAspis.aspis_statement.array_from_fn_copy 4#usize core.marker.CopyU64
      ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      0#u64 (input, output) := by
    have h := array_from_fn_copy_map 4#usize id id core.marker.CopyU64 core.marker.CopyU64
      ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      (fun ⟨inp, outp⟩ i => by
        have hself : ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut (inp, outp) i =
            AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut (inp, outp) i := rfl
        have hid : (fun p : U64 × (Array (Array U32 4#usize) 4#usize × Usize) => (id p.1, id p.2)) = id := rfl
        change AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut (inp, outp) i =
          mapRes (fun p : U64 × (Array (Array U32 4#usize) 4#usize × Usize) => (id p.1, id p.2))
            (ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut (inp, outp) i)
        rw [hid, mapRes_id_p, hself]) 0#u64 (input, output)
    have hma : (mapArray (@id U64) : Array U64 4#usize → Array U64 4#usize) = id := funext mapArray_id_p
    rw [hma, mapRes_id_p] at h; exact h
  rw [hfn, mapRes_bind]
  congr 1; funext raw
  exact pa_extension_from_raw_limbs_eq_x1 raw

theorem pa_external_linear_lazy_eq_x1
    (state : Array ProverAspis.aspis_core.field.QM31 16#usize) :
    AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy (mapArray trQM31 state) =
    mapRes (mapArray trQM31) (ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy state) := by
  unfold ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy
    AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy
  -- Loop 0
  have hloop0 : AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy_loop0 (mapArray trQM31 state) 0#usize =
      mapRes (mapArray trQM31) (ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy_loop0 state 0#usize) := by
    unfold ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy_loop0
      AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy_loop0
    let mapSt : (Array ProverAspis.aspis_core.field.QM31 16#usize × Usize) →
        (Array AspisX1.aspis_core.field.QM31 16#usize × Usize) := fun p => (mapArray trQM31 p.1, p.2)
    apply loop_map_eq mapSt (mapArray trQM31) _ _ _ (state, 0#usize)
    intro ⟨st, grp⟩
    unfold ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy_loop0.body
      AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy_loop0.body
    simp only [mapSt, lift, bind_ok, bind_tc_eq]
    split_ifs
    · rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q
      rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q1
      rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q2
      rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q3
      have ha0 : Array.index_usize (Array.make 4#usize [trQM31 q, trQM31 q1, trQM31 q2, trQM31 q3]) 0#usize = ok (trQM31 q) := rfl
      have ha1 : Array.index_usize (Array.make 4#usize [trQM31 q, trQM31 q1, trQM31 q2, trQM31 q3]) 1#usize = ok (trQM31 q1) := rfl
      have ha2 : Array.index_usize (Array.make 4#usize [trQM31 q, trQM31 q1, trQM31 q2, trQM31 q3]) 2#usize = ok (trQM31 q2) := rfl
      have ha3 : Array.index_usize (Array.make 4#usize [trQM31 q, trQM31 q1, trQM31 q2, trQM31 q3]) 3#usize = ok (trQM31 q3) := rfl
      have hb0 : Array.index_usize (Array.make 4#usize [q, q1, q2, q3]) 0#usize = ok q := rfl
      have hb1 : Array.index_usize (Array.make 4#usize [q, q1, q2, q3]) 1#usize = ok q1 := rfl
      have hb2 : Array.index_usize (Array.make 4#usize [q, q1, q2, q3]) 2#usize = ok q2 := rfl
      have hb3 : Array.index_usize (Array.make 4#usize [q, q1, q2, q3]) 3#usize = ok q3 := rfl
      simp only [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, bind_ok, pa_extension_limbs_eq_x1]
      rw [mapRes_bind]; congr 1; funext a
      rw [mapRes_bind]; congr 1; funext a1
      rw [mapRes_bind]; congr 1; funext a2
      rw [mapRes_bind]; congr 1; funext a3
      rw [pa_external_linear_lazy_row_eq_x1, mapRes_bind_left, mapRes_bind]; congr 1; funext q4
      rw [array_update_map, mapRes_bind_left, mapRes_bind]; congr 1; funext st1
      rw [pa_external_linear_lazy_row_eq_x1, mapRes_bind_left, mapRes_bind]; congr 1; funext q5
      rw [array_update_map, mapRes_bind_left, mapRes_bind]; congr 1; funext st2
      rw [pa_external_linear_lazy_row_eq_x1, mapRes_bind_left, mapRes_bind]; congr 1; funext q6
      rw [array_update_map, mapRes_bind_left, mapRes_bind]; congr 1; funext st3
      rw [pa_external_linear_lazy_row_eq_x1, mapRes_bind_left, mapRes_bind]; congr 1; funext q7
      rw [array_update_map, mapRes_bind_left, mapRes_bind]; congr 1; funext a1
      simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]
    · simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]
  rw [hloop0, mapRes_bind_left, mapRes_bind]
  congr 1; funext state1
  -- `sums`
  have hsums : AspisX1.aspis_statement.array_from_fn_copy 4#usize (Array.Insts.CoreMarkerCopy 4#usize core.marker.CopyU64)
      AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
      (Array.repeat 4#usize 0#u64) (mapArray trQM31 state1) =
    ProverAspis.aspis_statement.array_from_fn_copy 4#usize (Array.Insts.CoreMarkerCopy 4#usize core.marker.CopyU64)
      ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
      (Array.repeat 4#usize 0#u64) state1 := by
    have h := array_from_fn_copy_map 4#usize id (mapArray trQM31)
      (Array.Insts.CoreMarkerCopy 4#usize core.marker.CopyU64)
      (Array.Insts.CoreMarkerCopy 4#usize core.marker.CopyU64)
      ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
      AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
      (fun st i => by
        dsimp only [ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644,
          AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644]
        unfold ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut
          AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut
        have hinner := array_from_fn_copy_map 4#usize id
          (fun p : Array ProverAspis.aspis_core.field.QM31 16#usize × Usize => (mapArray trQM31 p.1, p.2))
          core.marker.CopyU64 core.marker.CopyU64
          ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
          AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
          (fun ⟨a, idx0⟩ k => by
            dsimp only [ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64,
              AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64]
            unfold ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
              AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
            simp! only [array_index_usize_map, pa_extension_limbs_eq_x1, mapRes_bind_left, mapRes_bind,
              lift, bind_ok, mapRes_ok, id]) 0#u64 (st, i)
        have hma : (mapArray (@id U64) : Array U64 4#usize → Array U64 4#usize) = id := funext mapArray_id_p
        dsimp only [id] at hinner
        rw [hma, mapRes_id_p] at hinner
        rw [hinner, mapRes_bind]; congr 1; funext r; simp [mapRes_ok])
      (Array.repeat 4#usize 0#u64) state1
    have hma : (mapArray (@id (Array U64 4#usize)) : Array (Array U64 4#usize) 4#usize → Array (Array U64 4#usize) 4#usize) = id := funext mapArray_id_p
    rw [hma, mapRes_id_p] at h; exact h
  dsimp only
  rw [hsums, mapRes_bind]
  congr 1; funext sums
  -- Loop 1
  unfold ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy_loop1
    AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy_loop1
  let mapSt : (Array ProverAspis.aspis_core.field.QM31 16#usize × Usize) →
      (Array AspisX1.aspis_core.field.QM31 16#usize × Usize) := fun p => (mapArray trQM31 p.1, p.2)
  apply loop_map_eq mapSt (mapArray trQM31) _ _ _ (state1, 0#usize)
  intro ⟨st, idx⟩
  unfold ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy_loop1.body
    AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy_loop1.body
  have hw : ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH =
      AspisX1.aspis_statement.poseidon2.POSEIDON2_WIDTH := by
    unfold ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH
      AspisX1.aspis_statement.poseidon2.POSEIDON2_WIDTH; rfl
  simp only [mapSt, hw, lift, bind_ok, bind_tc_eq]
  split_ifs
  · rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q
    rw [pa_extension_limbs_eq_x1, mapRes_bind]; congr 1; funext limbs
    have hinner := array_from_fn_copy_map 4#usize id id core.marker.CopyU64 core.marker.CopyU64
      ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      (fun g k => by
        dsimp only [ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64,
          AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64, id]
        rw [show (fun p : U64 × _ => (p.1, p.2)) = id from rfl, mapRes_id_p]
        unfold ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
          AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
        simp only [pa_P_eq_x1]) 0#u64 (limbs, sums, idx)
    have hma : (mapArray (@id U64) : Array U64 4#usize → Array U64 4#usize) = id := funext mapArray_id_p
    dsimp only [id] at hinner
    rw [hma, mapRes_id_p] at hinner
    rw [hinner, mapRes_bind]; congr 1; funext a
    rw [pa_extension_from_raw_limbs_eq_x1, mapRes_bind_left, mapRes_bind]; congr 1; funext q1
    rw [array_update_map, mapRes_bind_left, mapRes_bind]; congr 1; funext a1
    simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]
  · simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]

theorem pa_internal_linear_lazy_eq_x1
    (state : Array ProverAspis.aspis_core.field.QM31 16#usize) :
    AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy (mapArray trQM31 state) =
    mapRes (mapArray trQM31) (ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy state) := by
  unfold ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy
    AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy
  rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q
  rw [pa_extension_limbs_eq_x1, mapRes_bind]; congr 1; funext old_zero
  dsimp only
  -- Loop 0
  have hloop0 : AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy_loop0
      (mapArray trQM31 state) (Array.repeat 4#usize 0#u64) 1#usize =
    ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy_loop0
      state (Array.repeat 4#usize 0#u64) 1#usize := by
    unfold ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy_loop0
      AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy_loop0
    congr 1; funext ⟨ps, idx⟩
    unfold ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy_loop0.body
      AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy_loop0.body
    have hw : ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH =
        AspisX1.aspis_statement.poseidon2.POSEIDON2_WIDTH := by
      unfold ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH
        AspisX1.aspis_statement.poseidon2.POSEIDON2_WIDTH; rfl
    simp only [hw, lift, bind_ok]
    split_ifs
    · rw [array_index_usize_map, mapRes_bind_left]; congr 1
    · rfl
  rw [hloop0, mapRes_bind]; congr 1; funext part_sum1
  have hfs : core.array.from_fn 4#usize
      AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      (part_sum1, old_zero) =
    core.array.from_fn 4#usize
      ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      (part_sum1, old_zero) := by
    rfl
  have ha0 : core.array.from_fn 4#usize
      AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      (part_sum1, old_zero) =
    core.array.from_fn 4#usize
      ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      (part_sum1, old_zero) := by
    have hinst : AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64 =
        ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64 := by
      unfold AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
      have hcm : AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut =
          ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut := by
        funext g i
        unfold AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
          ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
        simp only [pa_P_eq_x1]
      have hco : AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64 =
          ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64 := by
        unfold AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64
          ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64
        congr 1; funext g i
        unfold AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
          ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
        rw [hcm]
        rfl
      rw [hcm, hco]
    rw [hinst]
  rw [hfs, mapRes_bind]; congr 1; funext full_sum
  rw [ha0, mapRes_bind]; congr 1; funext a
  rw [pa_extension_from_raw_limbs_eq_x1, mapRes_bind_left, mapRes_bind]; congr 1; funext q1
  rw [array_update_map, mapRes_bind_left, mapRes_bind]; congr 1; funext a1
  -- Loop 1
  unfold ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy_loop1
    AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy_loop1
  let mapSt : (core.ops.range.Range Usize × Array ProverAspis.aspis_core.field.QM31 16#usize) →
      (core.ops.range.Range Usize × Array AspisX1.aspis_core.field.QM31 16#usize) :=
    fun p => (p.1, mapArray trQM31 p.2)
  have hw : ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH =
      AspisX1.aspis_statement.poseidon2.POSEIDON2_WIDTH := by
    unfold ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH
      AspisX1.aspis_statement.poseidon2.POSEIDON2_WIDTH; rfl
  rw [← hw]
  apply loop_map_eq mapSt (mapArray trQM31) _ _ _ ({ start := 1#usize, «end» := ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH }, a1)
  intro ⟨it, st⟩
  unfold ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy_loop1.body
    AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy_loop1.body
  simp only [mapSt, mapRes_bind, lift, bind_ok, bind_tc_eq]
  congr 1; funext ⟨o, it1⟩; simp! only
  cases o with
  | none => simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]
  | some lane =>
    dsimp only
    rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q2
    rw [pa_extension_limbs_eq_x1, mapRes_bind]; congr 1; funext limbs
    have hc2 : core.array.from_fn 4#usize
        AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (full_sum, limbs, lane) =
      core.array.from_fn 4#usize
        ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (full_sum, limbs, lane) := by
      have hinst : AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64 =
          ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64 := by
        unfold AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64
          ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        have hsh : AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS =
            ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS := by
          unfold AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS
            ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.SHIFTS; rfl
        have hcm : AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut =
            ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut := by
          funext g i
          unfold AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
            ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeU64.call_mut
          rw [hsh]
        have hco : AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64 =
            ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64 := by
          unfold AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64
            ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64
          congr 1; funext g i
          unfold AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
            ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeU64.call_once
          rw [hcm]; rfl
        rw [hcm, hco]
      rw [hinst]
    rw [hc2, mapRes_bind]; congr 1; funext a2
    rw [pa_extension_from_raw_limbs_eq_x1, mapRes_bind_left, mapRes_bind]; congr 1; funext q3
    rw [array_update_map, mapRes_bind_left, mapRes_bind]; congr 1; funext a3
    simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]

theorem pa_external_local_packed_eq_x1
    (input : Array ProverAspis.aspis_core.field.QM31 4#usize) :
    AspisX1.aspis_statement.state_only_poseidon.external_local_packed (mapArray trQM31 input) =
    mapRes trQM31 (ProverAspis.aspis_statement.state_only_poseidon.external_local_packed input) := by
  unfold ProverAspis.aspis_statement.state_only_poseidon.external_local_packed
    AspisX1.aspis_statement.state_only_poseidon.external_local_packed
  have hraw : AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw (mapArray trQM31 input) =
      ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw input := by
    unfold ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw
      AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw
    rw [array_index_usize_map, mapRes_bind_left]; congr 1; funext q0; rw [pa_extension_limbs_eq_x1]; congr 1; funext a0
    rw [array_index_usize_map, mapRes_bind_left]; congr 1; funext q1; rw [pa_extension_limbs_eq_x1]; congr 1; funext a1
    rw [array_index_usize_map, mapRes_bind_left]; congr 1; funext q2; rw [pa_extension_limbs_eq_x1]; congr 1; funext a2
    rw [array_index_usize_map, mapRes_bind_left]; congr 1; funext q3; rw [pa_extension_limbs_eq_x1]; congr 1; funext a3
    have hcl_eq : AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644 =
        ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644 := by
      unfold AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
        ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
      have hcm : AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut =
          ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut := by
        funext g i
        unfold AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut
          ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut
        rfl
      have hco : AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644 =
          ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644 := by
        unfold AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644
          ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeArrayU644
        congr 1
      rw [hcm, hco]
    have hlp_eq : AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw_loop0 =
        ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw_loop0 := by
      funext loc b o
      unfold AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw_loop0
        ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw_loop0
      congr 1; funext ⟨b1, o1⟩
      unfold AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw_loop0.body
        ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw_loop0.body
      have hin : AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0 =
          ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0 := by
        funext l2 b2 o2 l3
        unfold AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0
          ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0
        congr 1; funext ⟨b3, l4⟩
        unfold AspisX1.aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0.body
          ProverAspis.aspis_statement.state_only_poseidon.external_local_packed_raw_loop0_loop0.body
        have hbd : AspisX1.aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND =
            ProverAspis.aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND := by
          unfold AspisX1.aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND
            ProverAspis.aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND
          simp only [pa_P_eq_x1]
        rw [hbd]
      rw [hin]
    have hbd : AspisX1.aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND =
        ProverAspis.aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND := by
      unfold AspisX1.aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND
        ProverAspis.aspis_statement.state_only_poseidon.EXTERNAL_LOCAL_LIMB_MODULUS_BOUND
      simp only [pa_P_eq_x1]
    rw [hcl_eq, hlp_eq, hbd]
  rw [hraw, mapRes_bind]; congr 1; funext a
  exact pa_extension_from_raw_limbs_eq_x1 a

theorem pa_external_linear_packed_eq_x1
    (state : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (hstate : ∀ j : Fin 16, PVQM31.CanonQM31 (state.val[j.val]'(by rw [state.property]; exact j.isLt))) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 4#usize,
      ProverAspis.aspis_statement.state_only_poseidon.external_linear_packed state = ok out ∧
      AspisX1.aspis_statement.state_only_poseidon.external_linear_packed (mapArray trQM31 state) =
        ok (mapArray trQM31 out) ∧
      (∀ j : Fin 4, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) := by
  -- Use X1's totality/canonicality for `external_linear_packed` + structural equality!
  have hloop : AspisX1.aspis_statement.state_only_poseidon.external_linear_packed_loop
      (mapArray trQM31 state) (Array.repeat 4#usize AspisX1.aspis_core.field.QM31.ZERO) 0#usize =
    mapRes (mapArray trQM31) (ProverAspis.aspis_statement.state_only_poseidon.external_linear_packed_loop
      state (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO) 0#usize) := by
    unfold ProverAspis.aspis_statement.state_only_poseidon.external_linear_packed_loop
      AspisX1.aspis_statement.state_only_poseidon.external_linear_packed_loop
    let mapSt : (Array ProverAspis.aspis_core.field.QM31 4#usize × Usize) →
        (Array AspisX1.aspis_core.field.QM31 4#usize × Usize) := fun p => (mapArray trQM31 p.1, p.2)
    have hrep : Array.repeat 4#usize AspisX1.aspis_core.field.QM31.ZERO =
        mapArray trQM31 (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO) := by
      rw [mapArray_repeat, trQM31_zero_l]
    rw [hrep]
    apply loop_map_eq mapSt (mapArray trQM31) _ _ _ (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO, 0#usize)
    intro ⟨lp, grp⟩
    unfold ProverAspis.aspis_statement.state_only_poseidon.external_linear_packed_loop.body
      AspisX1.aspis_statement.state_only_poseidon.external_linear_packed_loop.body
    simp only [mapSt, lift, bind_ok, bind_tc_eq]
    split_ifs
    · rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q
      rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q1
      rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q2
      rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q3
      have hm4 : Array.make 4#usize [trQM31 q, trQM31 q1, trQM31 q2, trQM31 q3] =
          mapArray trQM31 (Array.make 4#usize [q, q1, q2, q3]) := by
        apply array_ext_v; intro j; fin_cases j <;> rfl
      rw [hm4, pa_external_local_packed_eq_x1, mapRes_bind_left, mapRes_bind]; congr 1; funext q4
      rw [array_update_map, mapRes_bind_left, mapRes_bind]; congr 1; funext a1
      simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]
    · simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]
  obtain ⟨out_x1, hx1, cx1, _⟩ := AspisRefine.Semantic.state_external_packed_refines
    (mapArray trQM31 state)
    (fun j => by simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (hstate j))
  -- Unpack `hx1` using `hloop` to get `lp_pa`, `sum_pa`, and `Array.map`
  unfold AspisX1.aspis_statement.state_only_poseidon.external_linear_packed at hx1
  dsimp only at hx1
  rw [hloop] at hx1
  cases hlp : ProverAspis.aspis_statement.state_only_poseidon.external_linear_packed_loop
      state (Array.repeat 4#usize ProverAspis.aspis_core.field.QM31.ZERO) 0#usize with
  | vis e k => rw [hlp] at hx1; simp [mapRes] at hx1
  | div => rw [hlp] at hx1; simp [mapRes] at hx1
  | ret lp =>
    rw [hlp, mapRes_ok, bind_ok] at hx1
    have hi0 := array_index_usize_eq lp 0#usize (by scalar_tac)
    have hi1 := array_index_usize_eq lp 1#usize (by scalar_tac)
    have hi2 := array_index_usize_eq lp 2#usize (by scalar_tac)
    have hi3 := array_index_usize_eq lp 3#usize (by scalar_tac)
    simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl] at hi0 hi1 hi2 hi3
    simp only [array_index_usize_map, hi0, hi1, hi2, hi3, mapRes_ok, bind_ok] at hx1
    rw [← trQM31_zero_l, pa_qm31_add_eq_x1] at hx1
    obtain ⟨q1x, hq1x, hx1⟩ := res_bind_eq_ok hx1
    cases hq1 : ProverAspis.aspis_core.field.QM31.add ProverAspis.aspis_core.field.QM31.ZERO (lp.val[0]'(by rw [lp.property]; scalar_tac)) with
    | vis e k => rw [hq1] at hq1x; simp [mapRes] at hq1x
    | div => rw [hq1] at hq1x; simp [mapRes] at hq1x
    | ret q1 =>
      rw [hq1, mapRes_ok] at hq1x; have eq1 := ok_inj_l hq1x; subst eq1
      rw [pa_qm31_add_eq_x1] at hx1
      obtain ⟨q3x, hq3x, hx1⟩ := res_bind_eq_ok hx1
      cases hq3 : ProverAspis.aspis_core.field.QM31.add q1 (lp.val[1]'(by rw [lp.property]; scalar_tac)) with
      | vis e k => rw [hq3] at hq3x; simp [mapRes] at hq3x
      | div => rw [hq3] at hq3x; simp [mapRes] at hq3x
      | ret q3 =>
        rw [hq3, mapRes_ok] at hq3x; have eq3 := ok_inj_l hq3x; subst eq3
        rw [pa_qm31_add_eq_x1] at hx1
        obtain ⟨q5x, hq5x, hx1⟩ := res_bind_eq_ok hx1
        cases hq5 : ProverAspis.aspis_core.field.QM31.add q3 (lp.val[2]'(by rw [lp.property]; scalar_tac)) with
        | vis e k => rw [hq5] at hq5x; simp [mapRes] at hq5x
        | div => rw [hq5] at hq5x; simp [mapRes] at hq5x
        | ret q5 =>
          rw [hq5, mapRes_ok] at hq5x; have eq5 := ok_inj_l hq5x; subst eq5
          rw [pa_qm31_add_eq_x1] at hx1
          obtain ⟨sumx, hsumx, hx1⟩ := res_bind_eq_ok hx1
          cases hsum : ProverAspis.aspis_core.field.QM31.add q5 (lp.val[3]'(by rw [lp.property]; scalar_tac)) with
          | vis e k => rw [hsum] at hsumx; simp [mapRes] at hsumx
          | div => rw [hsum] at hsumx; simp [mapRes] at hsumx
          | ret sum =>
            rw [hsum, mapRes_ok] at hsumx; have esum := ok_inj_l hsumx; subst esum
            rw [pa_qm31_add_eq_x1, mapRes_bind_left] at hx1
            cases hq7 : ProverAspis.aspis_core.field.QM31.add (lp.val[0]'(by rw [lp.property]; scalar_tac)) sum with
            | vis _ _ => rw [hq7] at hx1; simp [mapRes] at hx1
            | div => rw [hq7] at hx1; simp [mapRes] at hx1
            | ret q7 =>
              rw [hq7, bind_ok, pa_qm31_add_eq_x1, mapRes_bind_left] at hx1
              cases hq8 : ProverAspis.aspis_core.field.QM31.add (lp.val[1]'(by rw [lp.property]; scalar_tac)) sum with
              | vis _ _ => rw [hq8] at hx1; simp [mapRes] at hx1
              | div => rw [hq8] at hx1; simp [mapRes] at hx1
              | ret q8 =>
                rw [hq8, bind_ok, pa_qm31_add_eq_x1, mapRes_bind_left] at hx1
                cases hq9 : ProverAspis.aspis_core.field.QM31.add (lp.val[2]'(by rw [lp.property]; scalar_tac)) sum with
                | vis _ _ => rw [hq9] at hx1; simp [mapRes] at hx1
                | div => rw [hq9] at hx1; simp [mapRes] at hx1
                | ret q9 =>
                  rw [hq9, bind_ok, pa_qm31_add_eq_x1, mapRes_bind_left] at hx1
                  cases hq10 : ProverAspis.aspis_core.field.QM31.add (lp.val[3]'(by rw [lp.property]; scalar_tac)) sum with
                  | vis _ _ => rw [hq10] at hx1; simp [mapRes] at hx1
                  | div => rw [hq10] at hx1; simp [mapRes] at hx1
                  | ret q10 =>
                    rw [hq10, bind_ok] at hx1
                    have hout_eq : mapArray trQM31 (Array.make 4#usize [q7, q8, q9, q10]) = out_x1 := by
                      have := ok_inj_l hx1
                      rw [← this]
                      apply array_eq_of_val_eq_l
                      simp [mapArray_val, Array.make, Array.from_val]
                    refine ⟨Array.make 4#usize [q7, q8, q9, q10], ?_, ?_, ?_⟩
                    · unfold ProverAspis.aspis_statement.state_only_poseidon.external_linear_packed
                      simp only [hlp, hi0, hq1, hi1, hq3, hi2, hq5, hi3, hsum, hq7, hq8, hq9, hq10, bind_ok]
                    · unfold AspisX1.aspis_statement.state_only_poseidon.external_linear_packed
                      dsimp only
                      rw [hloop, hlp, mapRes_ok, bind_ok]
                      simp only [array_index_usize_map, hi0, hi1, hi2, hi3, mapRes_ok, bind_ok,
                        ← trQM31_zero_l, pa_qm31_add_eq_x1, hq1, hq3, hq5, hsum, hq7, hq8, hq9, hq10]
                      rfl
                    · intro j
                      have := cx1 j
                      rw [← hout_eq] at this
                      simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map] at this
                      exact (canonQM31_iff _).mpr this

theorem pa_interpolate_three_constant_columns_eq_x1
    (weights : Array ProverAspis.aspis_core.field.QM31 3#usize)
    (c0 c1 c2 : Array U32 16#usize) :
    AspisX1.aspis_statement.state_only_poseidon.interpolate_three_constant_columns (mapArray trQM31 weights) c0 c1 c2 =
    mapRes (mapArray trQM31)
      (ProverAspis.aspis_statement.state_only_poseidon.interpolate_three_constant_columns weights c0 c1 c2) := by
  unfold ProverAspis.aspis_statement.state_only_poseidon.interpolate_three_constant_columns
    AspisX1.aspis_statement.state_only_poseidon.interpolate_three_constant_columns
    ProverAspis.aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop
    AspisX1.aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop
  let mapSt : (Array ProverAspis.aspis_core.field.QM31 16#usize × Usize) →
      (Array AspisX1.aspis_core.field.QM31 16#usize × Usize) := fun p => (mapArray trQM31 p.1, p.2)
  have hrep : Array.repeat 16#usize AspisX1.aspis_core.field.QM31.ZERO =
      mapArray trQM31 (Array.repeat 16#usize ProverAspis.aspis_core.field.QM31.ZERO) := by
    rw [mapArray_repeat, trQM31_zero_l]
  rw [hrep]
  apply loop_map_eq mapSt (mapArray trQM31) _ _ _ (Array.repeat 16#usize ProverAspis.aspis_core.field.QM31.ZERO, 0#usize)
  intro ⟨out, lane⟩
  unfold ProverAspis.aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop.body
    AspisX1.aspis_statement.state_only_poseidon.interpolate_three_constant_columns_loop.body
  have hw : ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH =
      AspisX1.aspis_statement.poseidon2.POSEIDON2_WIDTH := by
    unfold ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH
      AspisX1.aspis_statement.poseidon2.POSEIDON2_WIDTH; rfl
  have hlimb : ∀ w0 w1 w2 k0 k1 k2,
      AspisX1.aspis_statement.state_only_poseidon.interpolate_three_constant_limb w0 w1 w2 k0 k1 k2 =
      ProverAspis.aspis_statement.state_only_poseidon.interpolate_three_constant_limb w0 w1 w2 k0 k1 k2 := by
    intro w0 w1 w2 k0 k1 k2
    unfold ProverAspis.aspis_statement.state_only_poseidon.interpolate_three_constant_limb
      AspisX1.aspis_statement.state_only_poseidon.interpolate_three_constant_limb
      ProverAspis.aspis_core.field.M31.reduce_u64 AspisX1.aspis_core.field.M31.reduce_u64
      ProverAspis.aspis_core.field.reduce_u64 AspisX1.aspis_core.field.reduce_u64
    simp only [pa_P_eq_x1, lift, bind_tc_eq]
  simp only [mapSt, hw, lift, bind_ok, bind_tc_eq]
  split_ifs
  · rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q
    rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q1
    rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q2
    rw [mapRes_bind]; congr 1; funext i3
    rw [mapRes_bind]; congr 1; funext i4
    rw [mapRes_bind]; congr 1; funext i5
    simp only [trQM31, trCM31, hlimb, mapRes_bind]
    congr 1; funext m; congr 1; funext m1
    unfold ProverAspis.aspis_core.field.CM31.new AspisX1.aspis_core.field.CM31.new
    simp only [bind_ok]
    congr 1; funext m2; congr 1; funext m3
    have hq_tr : ({ c0 := { a := m, b := m1 }, c1 := { a := m2, b := m3 } } : AspisX1.aspis_core.field.QM31) =
        trQM31 { c0 := { a := m, b := m1 }, c1 := { a := m2, b := m3 } } := rfl
    rw [hq_tr, array_update_map (f := trQM31) out lane { c0 := { a := m, b := m1 }, c1 := { a := m2, b := m3 } }]
    rw [mapRes_bind_left]; congr 1; funext a1; simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]
  · simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]

theorem pa_qm31_m31_dot_eq_x1
    (weights : Slice ProverAspis.aspis_core.field.QM31) (values : Slice U32) :
    AspisX1.aspis_core.field.qm31_m31_dot (mapSlice trQM31 weights) values =
    mapRes trQM31 (ProverAspis.aspis_core.field.qm31_m31_dot weights values) := by
  let w2 : Slice AspisX1.aspis_core.field.QM31 := mapSlice trQM31 weights
  have hlen : Slice.len w2 = Slice.len weights := by
    apply UScalar.eq_of_val_eq; simp [w2, Slice.len, mapSlice_val]
  have hidx_slice : ∀ i : Usize, Slice.index_usize w2 i = mapRes trQM31 (Slice.index_usize weights i) := by
    intro i
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, w2, mapSlice_val, List.getElem?_map]
    cases weights.val[i.val]? <;> simp [mapRes_ok, mapRes_fail]
  have hred : ∀ x : U64, AspisX1.aspis_core.field.M31.reduce_u64 x = ProverAspis.aspis_core.field.M31.reduce_u64 x := by
    intro x
    unfold ProverAspis.aspis_core.field.M31.reduce_u64 AspisX1.aspis_core.field.M31.reduce_u64
      ProverAspis.aspis_core.field.reduce_u64 AspisX1.aspis_core.field.reduce_u64
    simp only [pa_P_eq_x1]
  unfold ProverAspis.aspis_core.field.qm31_m31_dot AspisX1.aspis_core.field.qm31_m31_dot
  change (do
    let left_val := Slice.len w2
    let right_val := Slice.len values
    massert (left_val = right_val)
    let i := Slice.len w2
    if i <= 4#usize then _ else _) = _
  simp only [hlen, mapRes_bind, bind_tc_eq]
  congr 1; funext _
  split_ifs
  · have hloop0 : AspisX1.aspis_core.field.qm31_m31_dot_loop0 w2 values (Array.repeat 4#usize 0#u64) 0#usize =
        ProverAspis.aspis_core.field.qm31_m31_dot_loop0 weights values (Array.repeat 4#usize 0#u64) 0#usize := by
      unfold ProverAspis.aspis_core.field.qm31_m31_dot_loop0 AspisX1.aspis_core.field.qm31_m31_dot_loop0
      congr 1; funext ⟨raw, idx⟩
      unfold ProverAspis.aspis_core.field.qm31_m31_dot_loop0.body AspisX1.aspis_core.field.qm31_m31_dot_loop0.body
      simp only [hlen, lift, bind_ok]
      split_ifs
      · rw [hidx_slice, mapRes_bind_left]; congr 1
      · rfl
    rw [hloop0, mapRes_bind]; congr 1; funext raw1
    unfold ProverAspis.aspis_core.field.CM31.new AspisX1.aspis_core.field.CM31.new
    simp only [hred, trQM31, trCM31, bind_ok, mapRes_bind, mapRes_ok]
  · rw [show (mapSlice trQM31 weights).len = weights.len from hlen, mapRes_bind]; congr 1; funext iter
    have hloop1 : AspisX1.aspis_core.field.qm31_m31_dot_loop1 iter w2 values (Array.repeat 4#usize 0#u64) =
        ProverAspis.aspis_core.field.qm31_m31_dot_loop1 iter weights values (Array.repeat 4#usize 0#u64) := by
      unfold ProverAspis.aspis_core.field.qm31_m31_dot_loop1 AspisX1.aspis_core.field.qm31_m31_dot_loop1
      congr 1; funext ⟨it, sums⟩; dsimp only
      unfold ProverAspis.aspis_core.field.qm31_m31_dot_loop1.body AspisX1.aspis_core.field.qm31_m31_dot_loop1.body
      simp only [hlen, lift, bind_ok]
      congr 1; funext ⟨o, it1⟩; simp! only
      cases o with
      | none => rfl
      | some start =>
        dsimp only
        congr 1; funext end_
        have hinner0 : AspisX1.aspis_core.field.qm31_m31_dot_loop1_loop0
            { start := start, «end» := end_ } w2 values (Array.repeat 4#usize 0#u64) =
          ProverAspis.aspis_core.field.qm31_m31_dot_loop1_loop0
            { start := start, «end» := end_ } weights values (Array.repeat 4#usize 0#u64) := by
          unfold ProverAspis.aspis_core.field.qm31_m31_dot_loop1_loop0
            AspisX1.aspis_core.field.qm31_m31_dot_loop1_loop0
          congr 1; funext ⟨it0, raw0⟩; dsimp only
          unfold ProverAspis.aspis_core.field.qm31_m31_dot_loop1_loop0.body
            AspisX1.aspis_core.field.qm31_m31_dot_loop1_loop0.body
          congr 1; funext ⟨o0, it0'⟩; simp! only
          cases o0 with
          | none => rfl
          | some idx0 =>
            dsimp only
            congr 1; funext m
            simp only [lift, bind_ok]
            rw [hidx_slice, mapRes_bind_left]; congr 1
        rw [hinner0]; congr 1; funext raw1
        have hinner1 : AspisX1.aspis_core.field.qm31_m31_dot_loop1_loop1
            { start := 0#usize, «end» := 4#usize } sums raw1 =
          ProverAspis.aspis_core.field.qm31_m31_dot_loop1_loop1
            { start := 0#usize, «end» := 4#usize } sums raw1 := by
          unfold ProverAspis.aspis_core.field.qm31_m31_dot_loop1_loop1
            AspisX1.aspis_core.field.qm31_m31_dot_loop1_loop1
          congr 1; funext ⟨it1', s1'⟩; dsimp only
          unfold ProverAspis.aspis_core.field.qm31_m31_dot_loop1_loop1.body
            AspisX1.aspis_core.field.qm31_m31_dot_loop1_loop1.body
          simp only [hred]; rfl
        rw [hinner1]
    rw [hloop1, mapRes_bind]; congr 1; funext sums1
    unfold ProverAspis.aspis_core.field.CM31.new AspisX1.aspis_core.field.CM31.new
    simp only [hred, trQM31, trCM31, bind_ok, mapRes_bind, mapRes_ok]

theorem pa_qm31_sum_products3_prepared_eq_x1
    (left : Array ProverAspis.aspis_core.field.PreparedQm31Multiplier 3#usize)
    (right : Array ProverAspis.aspis_core.field.QM31 3#usize) :
    AspisX1.aspis_core.field.qm31_sum_products3_prepared (mapArray trPreparedMul left) (mapArray trQM31 right) =
    mapRes trQM31 (ProverAspis.aspis_core.field.qm31_sum_products3_prepared left right) := by
  unfold ProverAspis.aspis_core.field.qm31_sum_products3_prepared
    AspisX1.aspis_core.field.qm31_sum_products3_prepared
  dsimp only
  have hloop : AspisX1.aspis_core.field.qm31_sum_products3_prepared_loop0
      { start := 0#usize, «end» := 3#usize } (mapArray trPreparedMul left) (mapArray trQM31 right)
      (Array.repeat 3#usize (Array.repeat 3#usize 0#u64)) =
    ProverAspis.aspis_core.field.qm31_sum_products3_prepared_loop0
      { start := 0#usize, «end» := 3#usize } left right
      (Array.repeat 3#usize (Array.repeat 3#usize 0#u64)) := by
    unfold ProverAspis.aspis_core.field.qm31_sum_products3_prepared_loop0
      AspisX1.aspis_core.field.qm31_sum_products3_prepared_loop0
    congr 1; funext ⟨it, sums⟩; dsimp only
    unfold ProverAspis.aspis_core.field.qm31_sum_products3_prepared_loop0.body
      AspisX1.aspis_core.field.qm31_sum_products3_prepared_loop0.body
    congr 1; funext ⟨o, it1⟩; simp! only
    cases o with
    | none => rfl
    | some idx =>
      dsimp only
      rw [array_index_usize_map, mapRes_bind_left]; congr 1; funext q
      simp only [trQM31, pa_cm31_add_eq_x1, mapRes_bind_left]
      congr 1; funext rs
      simp only [trCM31, pa_m31_add_eq_x1]
      congr 1; funext m; congr 1; funext m1; congr 1; funext m2
      have hmid : ∀ rc,
          AspisX1.aspis_core.field.qm31_sum_products3_prepared_loop0_loop0
            { start := 0#usize, «end» := 3#usize } (mapArray trPreparedMul left) sums idx rc =
          ProverAspis.aspis_core.field.qm31_sum_products3_prepared_loop0_loop0
            { start := 0#usize, «end» := 3#usize } left sums idx rc := by
        intro rc
        unfold ProverAspis.aspis_core.field.qm31_sum_products3_prepared_loop0_loop0
          AspisX1.aspis_core.field.qm31_sum_products3_prepared_loop0_loop0
        congr 1; funext ⟨it2, s2⟩; dsimp only
        unfold ProverAspis.aspis_core.field.qm31_sum_products3_prepared_loop0_loop0.body
          AspisX1.aspis_core.field.qm31_sum_products3_prepared_loop0_loop0.body
        congr 1; funext ⟨o2, it2'⟩; simp! only
        cases o2 with
        | none => rfl
        | some comp =>
          dsimp only
          have hin : AspisX1.aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0
              { start := 0#usize, «end» := 3#usize } (mapArray trPreparedMul left) s2 idx rc comp =
            ProverAspis.aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0
              { start := 0#usize, «end» := 3#usize } left s2 idx rc comp := by
            unfold ProverAspis.aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0
              AspisX1.aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0
            congr 1; funext ⟨it3, s3⟩; dsimp only
            unfold ProverAspis.aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0.body
              AspisX1.aspis_core.field.qm31_sum_products3_prepared_loop0_loop0_loop0.body
            congr 1; funext ⟨o3, it3'⟩; simp! only
            cases o3 with
            | none => rfl
            | some ch =>
              dsimp only
              rw [array_index_usize_map, mapRes_bind_left]; congr 1
          rw [hin]
      rw [hmid]
  rw [hloop, mapRes_bind]; congr 1; funext sums1
  have hred : ∀ x : U64, AspisX1.aspis_core.field.M31.reduce_u64 x = ProverAspis.aspis_core.field.M31.reduce_u64 x := by
    intro x
    unfold ProverAspis.aspis_core.field.M31.reduce_u64 AspisX1.aspis_core.field.M31.reduce_u64
      ProverAspis.aspis_core.field.reduce_u64 AspisX1.aspis_core.field.reduce_u64
    simp only [pa_P_eq_x1]
  have hmr : ∀ x : ProverAspis.aspis_core.field.CM31,
      AspisX1.aspis_core.field.mul_by_r (trCM31 x) = mapRes trCM31 (ProverAspis.aspis_core.field.mul_by_r x) := by
    intro x
    unfold ProverAspis.aspis_core.field.mul_by_r AspisX1.aspis_core.field.mul_by_r
      ProverAspis.aspis_core.field.M31.double AspisX1.aspis_core.field.M31.double
    simp only [trCM31, pa_m31_add_eq_x1, pa_m31_sub_eq_x1, mapRes_bind, mapRes_ok]
  have hch : ∀ a : Array U64 3#usize,
      AspisX1.aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call () a =
      mapRes trCM31 (ProverAspis.aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call () a) := by
    intro a
    unfold ProverAspis.aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call
      AspisX1.aspis_core.field.qm31_from_karatsuba_channel_sums.closure.Insts.CoreOpsFunctionFnTupleArrayU643CM31.call
    simp only [hred, pa_m31_add_eq_x1, pa_m31_sub_eq_x1, trCM31, mapRes_bind, mapRes_ok]
  unfold ProverAspis.aspis_core.field.qm31_from_karatsuba_channel_sums
    AspisX1.aspis_core.field.qm31_from_karatsuba_channel_sums
  simp only [hch, hmr, pa_cm31_add_eq_x1, pa_cm31_sub_eq_x1,
    trQM31, mapRes_bind_left, mapRes_bind, mapRes_ok]

end PoseidonBridge
end CpVerif
