import nkwallet.arith.Pin9ProverCanon

/-!
# V2-PIN-9 Prover Helper Wrappers — Part A (`Pin9ProverHelpersA`)

Canonical-input equality lemmas between `AspisV2ProverPin8` (V2-PIN-9) and
`AspisV2Prover` (V2-PIN-7) for:
1. `f5w24_prover.line_values_into_f5`
2. `f5w24_prover.interpolate_28_f`
3. `f5w24_prover.carried_claims_f5`
4. `f5w24_prover.point_claims_f5`
5. `f5w24_prover.claim_payload`
6. `f5w24_copy.build_copy_helper_f5w24.slice_sum` and single-cell `mul_m31`
-/

namespace V2.NKWallet.Arith.Pin9ProverHelpers
open Aeneas Aeneas.Std
open V2.NKWallet.Arith.Pin9ProverArith
open V2.NKWallet.Arith.Pin9ProverScan
open V2.NKWallet.Arith.ProverLeaf
open AspisV2Prover.aspis_core.field
open AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_core.field.decic

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-! ### 1. `f5w24_prover.line_values_into_f5` -/

theorem line_values_into_f5_eq_of_sample_le
    (table : Slice Quintic) (size : Usize) (sample : Std.U32) (flip : Bool)
    (out : alloc.vec.Vec Quintic) (hsample : sample.val ≤ 1073741823) :
    AspisV2ProverPin8.f5w24_prover.line_values_into_f5 table size sample flip out =
      AspisV2Prover.f5w24_prover.line_values_into_f5 table size sample flip out := by
  have hinner_body : ∀ half base iter o,
      AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0_loop0.body table flip half sample base iter o =
        AspisV2Prover.f5w24_prover.line_values_into_f5_loop0_loop0.body table flip half sample base iter o := by
    intro half base iter o
    unfold AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0_loop0.body
      AspisV2Prover.f5w24_prover.line_values_into_f5_loop0_loop0.body
    simp only [eq_aspis_core_field_quintic_Quintic_sub, eq_aspis_core_field_quintic_Quintic_add]
    apply bind_congr_ok; rintro ⟨opt, iter1⟩ _; simp only [Aeneas.Std.uncurry]
    cases opt with
    | none => rfl
    | some i =>
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      apply bind_congr_ok; intro lo _
      apply bind_congr_ok; intro hi _
      apply bind_congr_ok; intro q _
      rw [Quintic_mul_m31_eq_of_rhs_lt q sample hsample]
  have hinner : ∀ iter o half base,
      AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0_loop0 iter table flip o half sample base =
        AspisV2Prover.f5w24_prover.line_values_into_f5_loop0_loop0 iter table flip o half sample base := by
    intro iter o half base
    unfold AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0_loop0
      AspisV2Prover.f5w24_prover.line_values_into_f5_loop0_loop0
    apply loop_congr; rintro ⟨it, o1⟩; exact hinner_body half base it o1
  have houter : ∀ iter o half,
      AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0 iter table size flip o half sample =
        AspisV2Prover.f5w24_prover.line_values_into_f5_loop0 iter table size flip o half sample := by
    intro iter o half
    unfold AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0
      AspisV2Prover.f5w24_prover.line_values_into_f5_loop0
    apply loop_congr; rintro ⟨it, o1⟩
    unfold AspisV2ProverPin8.f5w24_prover.line_values_into_f5_loop0.body
      AspisV2Prover.f5w24_prover.line_values_into_f5_loop0.body
    apply bind_congr_ok; rintro ⟨opt, iter1⟩ _; simp only [Aeneas.Std.uncurry]
    cases opt with
    | none => rfl
    | some lane =>
      simp only [hinner]
  unfold AspisV2ProverPin8.f5w24_prover.line_values_into_f5
    AspisV2Prover.f5w24_prover.line_values_into_f5
  simp only [eq_f5w24_format_COLS]
  apply bind_congr_ok; intro half _
  apply bind_congr_ok; intro out1 _
  exact houter _ out1 half

/-! ### 2. `f5w24_prover.interpolate_28_f` -/

theorem interpolate_28_f_eq_of_canon
    (values : Array Quintic 28#usize)
    (hval : ∀ q ∈ values.val, CanonQ q) :
    AspisV2ProverPin8.f5w24_prover.interpolate_28_f values =
      AspisV2Prover.f5w24_prover.interpolate_28_f values := by
  have hloop2_body_eq : ∀ deg (neg_j : M31) iter (basis : Array Quintic 28#usize),
      neg_j.val < 2147483647 → (∀ q ∈ basis.val, CanonQ q) →
      AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body deg neg_j iter basis =
        AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body deg neg_j iter basis := by
    intro deg neg_j iter basis hneg hbas
    unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body
      AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body
    simp only [eq_aspis_core_field_quintic_Quintic_add]
    apply bind_congr_ok; rintro ⟨opt, iter1⟩ _; simp only [Aeneas.Std.uncurry]
    cases opt with
    | none => rfl
    | some r =>
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      apply bind_congr_ok; intro c hc
      have cc : CanonQ c := hbas c (arr_idx_mem hc)
      apply bind_congr_ok; intro q _
      apply bind_congr_ok; intro q1 _
      apply bind_congr_ok; intro basis1 _
      rw [Quintic_mul_m31_eq_of_canon c neg_j cc (by omega)]
  have hloop2_step : ∀ deg (neg_j : M31) iter (basis : Array Quintic 28#usize),
      neg_j.val < 2147483647 → (∀ q ∈ basis.val, CanonQ q) →
      (∀ s', AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body deg neg_j iter basis =
        Result.ok (ControlFlow.cont s') →
        (∀ q ∈ s'.2.val, CanonQ q) ∧ s'.1.end.val - s'.1.start.val < iter.end.val - iter.start.val) ∧
      (∀ b, AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body deg neg_j iter basis =
        Result.ok (ControlFlow.done b) → ∀ q ∈ b.val, CanonQ q) := by
    intro deg neg_j iter basis hneg hbas
    constructor
    · rintro ⟨iter1, a⟩ hbody
      unfold AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body at hbody
      obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq] at hbody; cases hbody
      | some r =>
        obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
        obtain ⟨c, hc, hbody⟩ := bind_ok_iff hbody
        obtain ⟨q, hq, hbody⟩ := bind_ok_iff hbody
        obtain ⟨q1, hq1, hbody⟩ := bind_ok_iff hbody
        obtain ⟨basis1, hb1, hbody⟩ := bind_ok_iff hbody
        obtain ⟨q2, hq2, hbody⟩ := bind_ok_iff hbody
        obtain ⟨a', ha', hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
        rcases hbody with ⟨rfl, rfl⟩
        have cc := hbas c (arr_idx_mem hc)
        have cq := hbas q (arr_idx_mem hq)
        have cq1 := Quintic_add_canon q c cq cc q1 hq1
        have cq2 : CanonQ q2 := by
          rw [← Quintic_mul_m31_eq_of_canon c neg_j cc (by omega)] at hq2
          obtain ⟨q2', hq2', cq2'⟩ := Quintic_mul_m31_canon c neg_j
          rw [hq2', Result.ok.injEq] at hq2; subst hq2; exact cq2'
        refine ⟨fun y hy => ?_, by dsimp only; rw [hend1, hst1]; omega⟩
        rcases arr_update_mem ha' y hy with rfl | hy1
        · exact cq2
        · rcases arr_update_mem hb1 y hy1 with rfl | hy0
          · exact cq1
          · exact hbas y hy0
    · intro b hbody
      unfold AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0.body at hbody
      obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hbas
      | some _ =>
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq] at hbody; cases hbody
  have hloop2_eq : ∀ iter basis deg (neg_j : M31),
      neg_j.val < 2147483647 → (∀ q ∈ basis.val, CanonQ q) →
      AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0_loop0 iter basis deg neg_j =
        AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0 iter basis deg neg_j := by
    intro iter basis deg neg_j hneg hbas
    unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0_loop0
      AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0
    exact loop_eq_of_inv_nat _ _ (fun s => s.1.end.val - s.1.start.val)
      (fun s => ∀ q ∈ s.2.val, CanonQ q)
      (fun s hs => hloop2_body_eq deg neg_j s.1 s.2 hneg hs)
      (fun s s' hs hb => (hloop2_step deg neg_j s.1 s.2 hneg hs).1 s' hb)
      (iter.end.val - iter.start.val) (iter, basis) le_rfl hbas
  have hloop2_canon : ∀ iter basis deg (neg_j : M31),
      neg_j.val < 2147483647 → (∀ q ∈ basis.val, CanonQ q) →
      ∀ b, AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0 iter basis deg neg_j = Result.ok b →
      ∀ q ∈ b.val, CanonQ q := by
    intro iter basis deg neg_j hneg hbas b hb
    unfold AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0_loop0 at hb
    exact loop_inv_nat _ (fun s => s.1.end.val - s.1.start.val)
      (fun s => ∀ q ∈ s.2.val, CanonQ q) (fun r => ∀ q ∈ r.val, CanonQ q)
      (fun s hs => hloop2_step deg neg_j s.1 s.2 hneg hs)
      (iter.end.val - iter.start.val) (iter, basis) le_rfl hbas b hb
  have hneg_lt : ∀ (j : Usize), j.val < 28 →
      ∀ (neg_j : M31),
        (if j = 0#usize then Result.ok M31.ZERO
         else do
           let i2 ← lift (UScalar.cast .U32 j)
           let i3 ← lift (Std.U32.wrapping_sub AspisV2Prover.aspis_core.field.P i2)
           Result.ok i3) = Result.ok neg_j →
        neg_j.val < 2147483647 := by
    intro j hj neg_j h
    split_ifs at h with h0
    · rw [Result.ok.injEq] at h; subst h; unfold M31.ZERO; decide
    · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Result.ok.injEq] at h; subst h
      have hjpos : 0 < j.val := by
        cases Nat.eq_zero_or_pos j.val with
        | inl hz => exact absurd (UScalar.val_eq_imp j 0#usize hz) h0
        | inr hp => exact hp
      have hj32 : (UScalar.cast .U32 j).val = j.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change j.val < 4294967296; omega)
      rw [Std.U32.wrapping_sub_val_eq, UScalar.size_def, field_P_val, hj32]
      change (2147483647 + (4294967296 - j.val)) % 4294967296 < 2147483647
      omega
  have hloop1_eq : ∀ iter i basis denom deg,
      iter.end.val ≤ 28 → (∀ q ∈ basis.val, CanonQ q) →
      AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0 iter i basis denom deg =
        AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0 iter i basis denom deg := by
    intro iter i basis denom deg hend hbas
    unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0
      AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0
    refine loop_eq_of_inv_nat _ _ (fun s => s.1.end.val - s.1.start.val)
      (fun s => s.1.end.val ≤ 28 ∧ ∀ q ∈ s.2.1.val, CanonQ q)
      ?_ ?_ (iter.end.val - iter.start.val) (iter, basis, denom, deg) le_rfl ⟨hend, hbas⟩
    · rintro ⟨it, bas, den, dg⟩ ⟨hit_end, hbc⟩
      dsimp only at hit_end hbc
      unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0_loop0.body
        AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0.body
      simp only [eq_aspis_core_field_P, eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_ZERO]
      apply bind_congr_ok; rintro ⟨opt, it1⟩ hnext; simp only [Aeneas.Std.uncurry]
      cases opt with
      | none => rfl
      | some j =>
        dsimp only
        obtain ⟨rfl, hlt, _, _⟩ := usize_range_next_some hnext
        by_cases hij : i = it.start
        · simp only [hij, ↓reduceIte]
        · simp only [hij, ↓reduceIte]
          apply bind_congr_ok; intro _ _
          apply bind_congr_ok; intro _ _
          apply bind_congr_ok; intro neg_j hnj
          have hneg : neg_j.val < 2147483647 := hneg_lt it.start (by omega) neg_j hnj
          simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
          rw [hloop2_eq _ bas dg neg_j hneg hbc]
    · rintro ⟨it, bas, den, dg⟩ ⟨it', bas', den', dg'⟩ ⟨hit_end, hbc⟩ hbody
      dsimp only at hit_end hbc
      unfold AspisV2Prover.f5w24_prover.interpolate_28_f_loop0_loop0.body at hbody
      obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq] at hbody; cases hbody
      | some j =>
        dsimp only at hbody
        obtain ⟨rfl, hlt, hst1, hend1⟩ := usize_range_next_some hnext
        by_cases hij : i = it.start
        · simp only [hij, ↓reduceIte, Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
          rcases hbody with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨⟨by rw [hend1]; exact hit_end, hbc⟩, by dsimp only; rw [hend1, hst1]; omega⟩
        · simp only [hij, ↓reduceIte] at hbody
          obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
          obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
          obtain ⟨neg_j, hnj, hbody⟩ := bind_ok_iff hbody
          have hneg : neg_j.val < 2147483647 := hneg_lt it.start (by omega) neg_j hnj
          simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
          obtain ⟨bas1, hbas1, hbody⟩ := bind_ok_iff hbody
          simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
          rcases hbody with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨⟨by rw [hend1]; exact hit_end, hloop2_canon _ bas dg neg_j hneg hbc bas1 hbas1⟩,
            by dsimp only; rw [hend1, hst1]; omega⟩
  have hloop0_body : ∀ iter poly,
      AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0.body values iter poly =
        AspisV2Prover.f5w24_prover.interpolate_28_f_loop0.body values iter poly := by
    intro iter poly
    unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0.body
      AspisV2Prover.f5w24_prover.interpolate_28_f_loop0.body
    simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_ONE,
      eq_aspis_core_field_M31_ONE,
      eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField_try_inv,
      eq_f5w24_prover_interpolate_28_f_loop0_loop1]
    apply bind_congr_ok; rintro ⟨opt, iter1⟩ _; simp only [Aeneas.Std.uncurry]
    cases opt with
    | none => rfl
    | some i =>
      dsimp only
      apply bind_congr_ok; intro a ha
      have ha_c : ∀ q ∈ a.val, CanonQ q := fun q hq => by
        rcases arr_update_mem ha q hq with rfl | hq0
        · exact Quintic_ONE_canon
        · rw [Array.repeat_val, List.mem_replicate] at hq0; exact hq0.2 ▸ Quintic_ZERO_canon
      rw [hloop1_eq _ i a M31.ONE 0#usize (by decide) ha_c]
      apply bind_congr_ok; rintro ⟨basis1, denom⟩ _; simp only [Aeneas.Std.uncurry]
      apply bind_congr_ok; intro o1 ho1
      apply bind_congr_ok; intro inv hinv
      have hinv_lt : inv.val < 2147483647 := by
        cases o1 with
        | none =>
          simp only [core.option.Option.unwrap, Result.ofOption] at hinv
          exact absurd hinv (Ne.symm Aeneas.Std.ok_not_vis)
        | some z =>
          simp only [core.option.Option.unwrap, Result.ofOption, Result.ok.injEq] at hinv; subst hinv
          exact m31_try_inv_canon denom z ho1
      apply bind_congr_ok; intro q hq
      rw [Quintic_mul_m31_eq_of_canon q inv (hval q (arr_idx_mem hq)) (by omega)]
  unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f
    AspisV2Prover.f5w24_prover.interpolate_28_f
  simp only [eq_aspis_core_field_quintic_Quintic_ZERO]
  unfold AspisV2ProverPin8.f5w24_prover.interpolate_28_f_loop0
    AspisV2Prover.f5w24_prover.interpolate_28_f_loop0
  apply loop_congr; rintro ⟨it, p⟩; exact hloop0_body it p

/-! ### 3 & 4. `f5w24_prover.carried_claims_f5` and `point_claims_f5` -/

private theorem carried_claims_f5_loop2_canon (q : Array Quintic 10#usize) :
    ∀ iter weights w',
      (∀ w ∈ weights.val, CanonQ w) →
      AspisV2Prover.f5w24_prover.carried_claims_f5_loop2 iter q weights = Result.ok w' →
      ∀ w ∈ w'.val, CanonQ w := by
  have hinner : ∀ iter weights c next n',
      (∀ w ∈ weights.val, CanonQ w) → (∀ w ∈ next.val, CanonQ w) →
      AspisV2Prover.f5w24_prover.carried_claims_f5_loop2_loop0 iter q weights c next = Result.ok n' →
      ∀ w ∈ n'.val, CanonQ w := by
    intro iter weights c next n' hw hn hloop
    unfold AspisV2Prover.f5w24_prover.carried_claims_f5_loop2_loop0 at hloop
    refine loop_inv_nat _ (fun s => s.1.end.val - s.1.start.val)
      (fun s => ∀ w ∈ s.2.val, CanonQ w) (fun r => ∀ w ∈ r.val, CanonQ w)
      ?_ (iter.end.val - iter.start.val) (iter, next) le_rfl hn n' hloop
    rintro ⟨it, cur⟩ hcur
    constructor
    · rintro ⟨it', cur'⟩ hbody
      unfold AspisV2Prover.f5w24_prover.carried_claims_f5_loop2_loop0.body at hbody
      obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq] at hbody; cases hbody
      | some j =>
        obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
        obtain ⟨w, hwi, hbody⟩ := bind_ok_iff hbody
        obtain ⟨q1, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨hi, hhi, hbody⟩ := bind_ok_iff hbody
        obtain ⟨q2, hq2, hbody⟩ := bind_ok_iff hbody
        obtain ⟨n1, hn1, hbody⟩ := bind_ok_iff hbody
        obtain ⟨n2, hn2, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
        rcases hbody with ⟨rfl, rfl⟩
        have cw := hw w (vec_idx_mem hwi)
        have chi := Quintic_mul_canon' w q1 hi hhi
        have cq2 := Quintic_sub_canon w hi cw chi q2 hq2
        refine ⟨fun y hy => ?_, by dsimp only; rw [hend1, hst1]; omega⟩
        rcases vec_push_mem hn2 y hy with rfl | hy1
        · exact chi
        · rcases vec_push_mem hn1 y hy1 with rfl | hy0
          · exact cq2
          · exact hcur y hy0
    · intro r hbody
      unfold AspisV2Prover.f5w24_prover.carried_claims_f5_loop2_loop0.body at hbody
      obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hcur
      | some _ =>
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq] at hbody; cases hbody
  intro iter weights w' hw hloop
  unfold AspisV2Prover.f5w24_prover.carried_claims_f5_loop2 at hloop
  refine loop_inv_nat _ (fun s => s.1.end.val - s.1.start.val)
    (fun s => ∀ w ∈ s.2.val, CanonQ w) (fun r => ∀ w ∈ r.val, CanonQ w)
    ?_ (iter.end.val - iter.start.val) (iter, weights) le_rfl hw w' hloop
  rintro ⟨it, cur⟩ hcur
  constructor
  · rintro ⟨it', cur'⟩ hbody
    unfold AspisV2Prover.f5w24_prover.carried_claims_f5_loop2.body at hbody
    obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
    simp only [Aeneas.Std.uncurry] at hbody
    cases opt with
    | none => simp only [Result.ok.injEq] at hbody; cases hbody
    | some c =>
      obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨n1, hn1, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl⟩
      have hwc : ∀ cap, ∀ w ∈ (alloc.vec.Vec.with_capacity Quintic cap).val, CanonQ w := by
        intro cap; simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
      exact ⟨hinner _ cur c _ n1 hcur (hwc _) hn1, by dsimp only; rw [hend1, hst1]; omega⟩
  · intro r hbody
    unfold AspisV2Prover.f5w24_prover.carried_claims_f5_loop2.body at hbody
    obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
    simp only [Aeneas.Std.uncurry] at hbody
    cases opt with
    | none => simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hcur
    | some _ =>
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq] at hbody; cases hbody

theorem carried_claims_f5_eq_of_base_canon
    (columns : AspisV2Prover.f5w24_prover.ColumnsRef) (q : Array Quintic 10#usize)
    (hbase : ∀ col ∈ columns.base.val, ∀ m ∈ col.val, m.val < 2147483648) :
    AspisV2ProverPin8.f5w24_prover.carried_claims_f5 columns q =
      AspisV2Prover.f5w24_prover.carried_claims_f5 columns q := by
  have hloop3_eq : ∀ iter trailing suffix (weights : alloc.vec.Vec Quintic) out,
      (∀ w ∈ weights.val, CanonQ w) →
      AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3 iter columns trailing suffix weights out =
        AspisV2Prover.f5w24_prover.carried_claims_f5_loop3 iter columns trailing suffix weights out := by
    intro iter trailing suffix weights out hw
    have hinner_eq : ∀ it lane sum,
        AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3_loop0 it columns trailing suffix weights lane sum =
          AspisV2Prover.f5w24_prover.carried_claims_f5_loop3_loop0 it columns trailing suffix weights lane sum := by
      intro it lane sum
      unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3_loop0
        AspisV2Prover.f5w24_prover.carried_claims_f5_loop3_loop0
      refine loop_eq_of_inv_nat _ _ (fun s => s.1.end.val - s.1.start.val)
        (fun s => s.2.1 = columns) ?_ ?_ (it.end.val - it.start.val) (it, columns, sum) le_rfl rfl
      · rintro ⟨it1, cols1, sm⟩ rfl
        unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3_loop0.body
          AspisV2Prover.f5w24_prover.carried_claims_f5_loop3_loop0.body
        simp only [eq_f5w24_prover_ColumnsRef_get, eq_aspis_core_field_quintic_Quintic_mul,
          eq_aspis_core_field_quintic_Quintic_add]
        apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
        cases opt with
        | none => rfl
        | some p =>
          dsimp only
          simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
          split_ifs
          · refine congrArg (fun x => Bind.bind (m := Result) x _) ?_
            apply bind_congr_ok; intro q hq
            apply bind_congr_ok; intro a ha
            apply bind_congr_ok; intro m hm
            rw [Quintic_mul_m31_eq_of_canon q m (hw q (vec_idx_mem hq))
              (hbase a (arr_idx_mem ha) m (arr_idx_mem hm))]
          · rfl
      · rintro ⟨it1, cols1, sm⟩ ⟨it', cols', sm'⟩ rfl hbody
        unfold AspisV2Prover.f5w24_prover.carried_claims_f5_loop3_loop0.body at hbody
        obtain ⟨⟨opt, it2⟩, hnext, hbody⟩ := bind_ok_iff hbody
        simp only [Aeneas.Std.uncurry] at hbody
        cases opt with
        | none => simp only [Result.ok.injEq] at hbody; cases hbody
        | some p =>
          obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
          simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
          obtain ⟨⟨cols2, v⟩, hv, hbody⟩ := bind_ok_iff hbody
          simp only [Aeneas.Std.uncurry] at hbody
          obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
          simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
          rcases hbody with ⟨rfl, rfl, rfl⟩
          have hceq : cols2 = cols1 := by
            split_ifs at hv
            · obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              simp only [Result.ok.injEq, Prod.mk.injEq] at hv; exact hv.1.symm
            · obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              simp only [Result.ok.injEq, Prod.mk.injEq] at hv; exact hv.1.symm
          exact ⟨hceq, by dsimp only; rw [hend1, hst1]; omega⟩
    have hinner_cols : ∀ it lane sum cols' sum',
        AspisV2Prover.f5w24_prover.carried_claims_f5_loop3_loop0 it columns trailing suffix weights lane sum =
          Result.ok (cols', sum') → cols' = columns := by
      intro it lane sum cols' sum' hloop
      unfold AspisV2Prover.f5w24_prover.carried_claims_f5_loop3_loop0 at hloop
      refine loop_inv_nat _ (fun s => s.1.end.val - s.1.start.val)
        (fun s => s.2.1 = columns) (fun r => r.1 = columns)
        ?_ (it.end.val - it.start.val) (it, columns, sum) le_rfl rfl (cols', sum') hloop
      rintro ⟨it1, cols1, sm⟩ rfl
      constructor
      · rintro ⟨it', c', s'⟩ hbody
        unfold AspisV2Prover.f5w24_prover.carried_claims_f5_loop3_loop0.body at hbody
        obtain ⟨⟨opt, it2⟩, hnext, hbody⟩ := bind_ok_iff hbody
        simp only [Aeneas.Std.uncurry] at hbody
        cases opt with
        | none => simp only [Result.ok.injEq] at hbody; cases hbody
        | some p =>
          obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
          simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
          obtain ⟨⟨cols2, v⟩, hv, hbody⟩ := bind_ok_iff hbody
          simp only [Aeneas.Std.uncurry] at hbody
          obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
          simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
          rcases hbody with ⟨rfl, rfl, rfl⟩
          have hceq : cols2 = cols1 := by
            split_ifs at hv
            · obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              simp only [Result.ok.injEq, Prod.mk.injEq] at hv; exact hv.1.symm
            · obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              obtain ⟨_, _, hv⟩ := bind_ok_iff hv
              simp only [Result.ok.injEq, Prod.mk.injEq] at hv; exact hv.1.symm
          exact ⟨hceq, by dsimp only; rw [hend1, hst1]; omega⟩
      · rintro ⟨c', s'⟩ hbody
        unfold AspisV2Prover.f5w24_prover.carried_claims_f5_loop3_loop0.body at hbody
        obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
        simp only [Aeneas.Std.uncurry] at hbody
        cases opt with
        | none => simp only [Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq] at hbody; exact hbody.1.symm
        | some _ =>
          simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
          obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
          obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
          simp only [Result.ok.injEq] at hbody; cases hbody
    unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3
      AspisV2Prover.f5w24_prover.carried_claims_f5_loop3
    refine loop_eq_of_inv_nat _ _ (fun s => s.1.end.val - s.1.start.val)
      (fun s => s.2.1 = columns) ?_ ?_ (iter.end.val - iter.start.val) (iter, columns, out) le_rfl rfl
    · rintro ⟨it1, cols1, o1⟩ rfl
      unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5_loop3.body
        AspisV2Prover.f5w24_prover.carried_claims_f5_loop3.body
      simp only [eq_aspis_core_field_quintic_Quintic_ZERO]
      apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
      cases opt with
      | none => rfl
      | some lane => dsimp only; rw [hinner_eq _ lane Quintic.ZERO]
    · rintro ⟨it1, cols1, o1⟩ ⟨it', cols', o'⟩ rfl hbody
      unfold AspisV2Prover.f5w24_prover.carried_claims_f5_loop3.body at hbody
      obtain ⟨⟨opt, it2⟩, hnext, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq] at hbody; cases hbody
      | some lane =>
        obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
        obtain ⟨⟨cols2, sum⟩, hsum, hbody⟩ := bind_ok_iff hbody
        simp only [Aeneas.Std.uncurry] at hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
        rcases hbody with ⟨rfl, rfl, rfl⟩
        exact ⟨hinner_cols _ lane Quintic.ZERO cols2 sum hsum, by dsimp only; rw [hend1, hst1]; omega⟩
  unfold AspisV2ProverPin8.f5w24_prover.carried_claims_f5
    AspisV2Prover.f5w24_prover.carried_claims_f5
  simp only [eq_f5w24_prover_carried_claims_f5_loop0, eq_f5w24_prover_carried_claims_f5_loop1,
    eq_f5w24_prover_carried_claims_f5_loop2, eq_aspis_core_field_quintic_Quintic_ONE,
    eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_format_COLS]
  apply bind_congr_ok; intro trailing _
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  apply bind_congr_ok; intro suffix _
  apply bind_congr_ok; intro weights1 hw1
  have hw1_c : ∀ w ∈ weights1.val, CanonQ w := fun w hw => by
    rcases vec_push_mem hw1 w hw with rfl | hw0
    · exact Quintic_ONE_canon
    · simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new] at hw0
  apply bind_congr_ok; intro weights2 hw2
  exact hloop3_eq _ trailing suffix weights2 _ (carried_claims_f5_loop2_canon q _ weights1 weights2 hw1_c hw2)

theorem point_claims_f5_eq_of_base_canon
    (columns : AspisV2Prover.f5w24_prover.ColumnsRef) (alpha : Array Quintic 10#usize)
    (hbase : ∀ col ∈ columns.base.val, ∀ m ∈ col.val, m.val < 2147483648) :
    AspisV2ProverPin8.f5w24_prover.point_claims_f5 columns alpha =
      AspisV2Prover.f5w24_prover.point_claims_f5 columns alpha := by
  unfold AspisV2ProverPin8.f5w24_prover.point_claims_f5
    AspisV2Prover.f5w24_prover.point_claims_f5
  simp only [eq_aspis_statement_pool_v1_f5_poseidon_successor_point_f,
    eq_aspis_statement_pool_v1_f5_poseidon_xor12_point_f]
  apply bind_congr_ok; intro a _
  apply bind_congr_ok; intro a1 _
  apply bind_congr_ok; intro a2 _
  rw [carried_claims_f5_eq_of_base_canon columns a2 hbase]
  apply bind_congr_ok; intro a3 _
  apply bind_congr_ok; intro a4 _
  rw [carried_claims_f5_eq_of_base_canon columns a4 hbase]
  apply bind_congr_ok; intro a5 _
  apply bind_congr_ok; intro a6 _
  rw [carried_claims_f5_eq_of_base_canon columns a6 hbase]

/-! ### 5. `f5w24_prover.claim_payload` -/

private theorem claim_payload_loop0_canon (alpha : Array Quintic 10#usize) :
    ∀ iter ap ap',
      (∀ row ∈ ap.val, ∀ q ∈ row.val, CanonQ q) →
      AspisV2Prover.f5w24_prover.claim_payload_loop0 iter alpha ap = Result.ok ap' →
      ∀ row ∈ ap'.val, ∀ q ∈ row.val, CanonQ q := by
  have hinner : ∀ iter ap i p ap',
      (∀ row ∈ ap.val, ∀ q ∈ row.val, CanonQ q) → CanonQ p →
      AspisV2Prover.f5w24_prover.claim_payload_loop0_loop0 iter alpha ap i p = Result.ok ap' →
      ∀ row ∈ ap'.val, ∀ q ∈ row.val, CanonQ q := by
    intro iter ap i p ap' hap hp hloop
    unfold AspisV2Prover.f5w24_prover.claim_payload_loop0_loop0 at hloop
    refine loop_inv_nat _ (fun s => s.1.end.val - s.1.start.val)
      (fun s => (∀ row ∈ s.2.1.val, ∀ q ∈ row.val, CanonQ q) ∧ CanonQ s.2.2)
      (fun r => ∀ row ∈ r.val, ∀ q ∈ row.val, CanonQ q)
      ?_ (iter.end.val - iter.start.val) (iter, ap, p) le_rfl ⟨hap, hp⟩ ap' hloop
    rintro ⟨it, cur, pc⟩ ⟨hcur, hpc⟩
    constructor
    · rintro ⟨it', cur', pc'⟩ hbody
      unfold AspisV2Prover.f5w24_prover.claim_payload_loop0_loop0.body at hbody
      obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq] at hbody; cases hbody
      | some j =>
        obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
        obtain ⟨⟨a, back⟩, hmut, hbody⟩ := bind_ok_iff hbody
        simp only [Aeneas.Std.uncurry] at hbody
        obtain ⟨a1, ha1, hbody⟩ := bind_ok_iff hbody
        obtain ⟨q, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨p1, hp1, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
        rcases hbody with ⟨rfl, rfl, rfl⟩
        have ⟨ha_mem, hback⟩ := arr_index_mut_mem hmut
        refine ⟨⟨fun row hrow x hx => ?_, Quintic_mul_canon' pc q p1 hp1⟩, by dsimp only; rw [hend1, hst1]; omega⟩
        rcases hback a1 row hrow with rfl | hrow0
        · rcases arr_update_mem ha1 x hx with rfl | hx0
          · exact hpc
          · exact hcur a ha_mem x hx0
        · exact hcur row hrow0 x hx
    · intro r hbody
      unfold AspisV2Prover.f5w24_prover.claim_payload_loop0_loop0.body at hbody
      obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hcur
      | some _ =>
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq] at hbody; cases hbody
  intro iter ap ap' hap hloop
  unfold AspisV2Prover.f5w24_prover.claim_payload_loop0 at hloop
  refine loop_inv_nat _ (fun s => s.1.end.val - s.1.start.val)
    (fun s => ∀ row ∈ s.2.val, ∀ q ∈ row.val, CanonQ q)
    (fun r => ∀ row ∈ r.val, ∀ q ∈ row.val, CanonQ q)
    ?_ (iter.end.val - iter.start.val) (iter, ap) le_rfl hap ap' hloop
  rintro ⟨it, cur⟩ hcur
  constructor
  · rintro ⟨it', cur'⟩ hbody
    unfold AspisV2Prover.f5w24_prover.claim_payload_loop0.body at hbody
    obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
    simp only [Aeneas.Std.uncurry] at hbody
    cases opt with
    | none => simp only [Result.ok.injEq] at hbody; cases hbody
    | some i =>
      obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
      obtain ⟨ap1, hap1, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl⟩
      exact ⟨hinner _ cur i Quintic.ONE ap1 hcur Quintic_ONE_canon hap1, by dsimp only; rw [hend1, hst1]; omega⟩
  · intro r hbody
    unfold AspisV2Prover.f5w24_prover.claim_payload_loop0.body at hbody
    obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
    simp only [Aeneas.Std.uncurry] at hbody
    cases opt with
    | none => simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hcur
    | some _ =>
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq] at hbody; cases hbody

theorem claim_payload_eq_of_base_canon
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (alpha : Array Quintic 10#usize)
    (claims : Array (Array Quintic 30#usize) 3#usize)
    (hbase : ∀ col ∈ base_coeffs.val, ∀ m ∈ col.val, m.val < 2147483648) :
    AspisV2ProverPin8.f5w24_prover.claim_payload base_coeffs h1_coeffs h2_coeffs d_coeffs alpha claims =
      AspisV2Prover.f5w24_prover.claim_payload base_coeffs h1_coeffs h2_coeffs d_coeffs alpha claims := by
  have hloop1_eq : ∀ iter alpha_pows extras,
      (∀ row ∈ alpha_pows.val, ∀ q ∈ row.val, CanonQ q) →
      AspisV2ProverPin8.f5w24_prover.claim_payload_loop1 iter base_coeffs h1_coeffs h2_coeffs d_coeffs alpha_pows extras =
        AspisV2Prover.f5w24_prover.claim_payload_loop1 iter base_coeffs h1_coeffs h2_coeffs d_coeffs alpha_pows extras := by
    intro iter alpha_pows extras hap
    have hinner : ∀ coeff, (∀ m ∈ coeff.val, m.val < 2147483648) →
        ∀ it sum i start,
        AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0_loop0 it alpha_pows sum coeff i start =
          AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0_loop0 it alpha_pows sum coeff i start := by
      intro coeff hcoeff it sum i start
      unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0_loop0
        AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0_loop0
      apply loop_congr; rintro ⟨it1, sm⟩
      unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0_loop0.body
        AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0_loop0.body
      simp only [eq_aspis_core_field_quintic_Quintic_add]
      apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
      cases opt with
      | none => rfl
      | some j =>
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        apply bind_congr_ok; intro _ _
        apply bind_congr_ok; intro a ha
        apply bind_congr_ok; intro q hq
        apply bind_congr_ok; intro m hm
        rw [Quintic_mul_m31_eq_of_canon q m (hap a (arr_idx_mem ha) q (arr_idx_mem hq))
          (hcoeff m (arr_idx_mem hm))]
    have hmid : ∀ coeff, (∀ m ∈ coeff.val, m.val < 2147483648) →
        ∀ it sum,
        AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0 it alpha_pows sum coeff =
          AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0 it alpha_pows sum coeff := by
      intro coeff hcoeff it sum
      unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0
        AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0
      apply loop_congr; rintro ⟨it1, sm⟩
      unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1_loop0.body
        AspisV2Prover.f5w24_prover.claim_payload_loop1_loop0.body
      apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
      cases opt with
      | none => rfl
      | some i =>
        apply bind_congr_ok; intro start _
        rw [hinner coeff hcoeff _ sm i start]
    unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1
      AspisV2Prover.f5w24_prover.claim_payload_loop1
    apply loop_congr; rintro ⟨it1, ex⟩
    unfold AspisV2ProverPin8.f5w24_prover.claim_payload_loop1.body
      AspisV2Prover.f5w24_prover.claim_payload_loop1.body
    simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_prover_claim_payload_loop1_loop1]
    apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
    cases opt with
    | none => rfl
    | some l =>
      dsimp only
      split_ifs
      · apply bind_congr_ok; intro coeff hcoeff
        rw [hmid coeff (hbase coeff (arr_idx_mem hcoeff))]
      · rfl
  unfold AspisV2ProverPin8.f5w24_prover.claim_payload
    AspisV2Prover.f5w24_prover.claim_payload
  simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_f5w24_prover_claim_payload_loop0,
    eq_f5w24_format_COLS, eq_f5w24_format_F_BYTES, eq_f5w24_prover_claim_payload_loop2,
    eq_f5w24_prover_claim_payload_loop3]
  let a0 : Array Quintic 28#usize := Array.repeat 28#usize Quintic.ZERO
  let ap0 : Array (Array Quintic 28#usize) 10#usize := Array.repeat 10#usize a0
  have hinit : ∀ row ∈ ap0.val, ∀ q ∈ row.val, CanonQ q := by
    intro row hrow q hq
    rw [show ap0 = Array.repeat 10#usize a0 from rfl, Array.repeat_val, List.mem_replicate] at hrow
    rcases hrow with ⟨_, rfl⟩
    rw [show a0 = Array.repeat 28#usize Quintic.ZERO from rfl, Array.repeat_val, List.mem_replicate] at hq
    exact hq.2 ▸ Quintic_ZERO_canon
  apply bind_congr_ok; intro alpha_pows1 hap1
  have hcap := claim_payload_loop0_canon alpha _ _ alpha_pows1 hinit hap1
  rw [hloop1_eq _ alpha_pows1 _ hcap]

/-! ### 6. `f5w24_copy.build_copy_helper_f5w24.slice_sum` & single-cell `mul_m31` -/

theorem slice_sum_eq_of_canon
    (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (powers : Array Quintic 24#usize) (row start len : Usize)
    (hpow : ∀ q ∈ powers.val, CanonQ q)
    (htr : ∀ col ∈ trace_state.val, ∀ m ∈ col.val, m.val < 2147483648) :
    AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
      trace_state powers row start len =
      AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
        trace_state powers row start len := by
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
    AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum
  simp only [eq_aspis_core_field_quintic_Quintic_ZERO]
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum_loop
    AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum_loop
  apply loop_congr; rintro ⟨acc, k⟩
  unfold AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum_loop.body
    AspisV2Prover.aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24.slice_sum_loop.body
  simp only [eq_aspis_core_field_quintic_Quintic_add]
  split_ifs
  · apply bind_congr_ok; intro q hq
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
    apply bind_congr_ok; intro v hv
    apply bind_congr_ok; intro m hm
    rw [Quintic_mul_m31_eq_of_canon q m (hpow q (arr_idx_mem hq))
      (htr v (arr_idx_mem hv) m (vec_idx_mem hm))]
  · rfl

theorem single_cell_mul_m31_eq_of_canon
    (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (powers : Array Quintic 24#usize) (col row : Usize)
    (hpow : ∀ q ∈ powers.val, CanonQ q)
    (htr : ∀ c ∈ trace_state.val, ∀ m ∈ c.val, m.val < 2147483648) :
    (do
      let q ← Array.index_usize powers 0#usize
      let v ← Array.index_usize trace_state col
      let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v row
      AspisV2ProverPin8.aspis_core.field.quintic.Quintic.mul_m31 q m) =
    (do
      let q ← Array.index_usize powers 0#usize
      let v ← Array.index_usize trace_state col
      let m ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice M31) v row
      Quintic.mul_m31 q m) := by
  apply bind_congr_ok; intro q hq
  apply bind_congr_ok; intro v hv
  apply bind_congr_ok; intro m hm
  exact Quintic_mul_m31_eq_of_canon q m (hpow q (arr_idx_mem hq))
    (htr v (arr_idx_mem hv) m (vec_idx_mem hm))

end V2.NKWallet.Arith.Pin9ProverHelpers
