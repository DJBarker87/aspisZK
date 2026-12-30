import nkwallet.arith.Pin9ProverCanon

/-!
# V2-PIN-9 Prover Helper Wrappers — Part B (`Pin9ProverHelpersB`)

Canonical-input equality lemmas between `AspisV2ProverPin8` (V2-PIN-9) and
`AspisV2Prover` (V2-PIN-7) for:
7.  `f5w24_prover.combine`
8.  `f5w24_prover.eval_at_ood`
9.  `f5w24_prover.open_fibre_f5`, `eval_q1_at_g`, `append_openings`
10. `f5w24_rank.ranks_joint_g_loop5`
11. `f5w24_one_tx.line_sums_half_g` and `line_sums_and_cubic_g`
12. `f5w24_one_tx.build_certificate_and_hints_f5_loop2`
13. `f5w24_one_tx.build_certificate_and_hints_f5_loop4`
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

/-! ### 7. `f5w24_prover.combine` -/

theorem combine_eq_of_canon
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (gp : Array Decic 30#usize)
    (hbase : ∀ col ∈ base_coeffs.val, ∀ m ∈ col.val, m.val < 2147483648)
    (hgp : ∀ d ∈ gp.val, CanonD d) :
    AspisV2ProverPin8.f5w24_prover.combine base_coeffs h1_coeffs h2_coeffs d_coeffs gp =
      AspisV2Prover.f5w24_prover.combine base_coeffs h1_coeffs h2_coeffs d_coeffs gp := by
  have hinner : ∀ it j acc,
      AspisV2ProverPin8.f5w24_prover.combine_loop0_loop0 it base_coeffs gp j acc =
        AspisV2Prover.f5w24_prover.combine_loop0_loop0 it base_coeffs gp j acc := by
    intro it j acc
    unfold AspisV2ProverPin8.f5w24_prover.combine_loop0_loop0
      AspisV2Prover.f5w24_prover.combine_loop0_loop0
    apply loop_congr; rintro ⟨it1, ac⟩
    unfold AspisV2ProverPin8.f5w24_prover.combine_loop0_loop0.body
      AspisV2Prover.f5w24_prover.combine_loop0_loop0.body
    simp only [eq_aspis_core_field_decic_Decic_add]
    apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
    cases opt with
    | none => rfl
    | some l =>
      apply bind_congr_ok; intro d hd
      apply bind_congr_ok; intro a ha
      apply bind_congr_ok; intro m hm
      rw [Decic_mul_m31_eq_of_canon d m (hgp d (arr_idx_mem hd))
        (hbase a (arr_idx_mem ha) m (arr_idx_mem hm))]
  unfold AspisV2ProverPin8.f5w24_prover.combine AspisV2Prover.f5w24_prover.combine
  simp only [eq_aspis_core_field_decic_Decic_Insts_CoreCloneClone,
    eq_aspis_core_field_decic_Decic_ZERO]
  apply bind_congr_ok; intro q _
  unfold AspisV2ProverPin8.f5w24_prover.combine_loop0 AspisV2Prover.f5w24_prover.combine_loop0
  apply loop_congr; rintro ⟨it, q1⟩
  unfold AspisV2ProverPin8.f5w24_prover.combine_loop0.body
    AspisV2Prover.f5w24_prover.combine_loop0.body
  simp only [eq_aspis_core_field_decic_Decic_from_m31, eq_aspis_core_field_decic_Decic_mul_f,
    eq_aspis_core_field_decic_Decic_add]
  apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
  cases opt with
  | none => rfl
  | some j =>
    dsimp only
    simp only [hinner]

/-! ### 8. `f5w24_prover.eval_at_ood` -/

private theorem eval_at_ood_loop0_canon :
    ∀ basis width factor b',
      0 < width.val → (∀ q ∈ basis.val, CanonQ q) →
      AspisV2Prover.f5w24_prover.eval_at_ood_loop0 basis width factor = Result.ok b' →
      ∀ q ∈ b'.val, CanonQ q := by
  have hinner : ∀ iter basis width factor b',
      (∀ q ∈ basis.val, CanonQ q) →
      AspisV2Prover.f5w24_prover.eval_at_ood_loop0_loop0 iter basis width factor = Result.ok b' →
      ∀ q ∈ b'.val, CanonQ q := by
    intro iter basis width factor b' hbas hloop
    unfold AspisV2Prover.f5w24_prover.eval_at_ood_loop0_loop0 at hloop
    refine loop_inv_nat _ (fun s => s.1.end.val - s.1.start.val)
      (fun s => ∀ q ∈ s.2.val, CanonQ q) (fun r => ∀ q ∈ r.val, CanonQ q)
      ?_ (iter.end.val - iter.start.val) (iter, basis) le_rfl hbas b' hloop
    rintro ⟨it, cur⟩ hcur
    constructor
    · rintro ⟨it', cur'⟩ hbody
      unfold AspisV2Prover.f5w24_prover.eval_at_ood_loop0_loop0.body at hbody
      obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq] at hbody; cases hbody
      | some j =>
        obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
        obtain ⟨q, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨q1, hq1, hbody⟩ := bind_ok_iff hbody
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
        obtain ⟨a, ha, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
        rcases hbody with ⟨rfl, rfl⟩
        refine ⟨fun y hy => ?_, by dsimp only; rw [hend1, hst1]; omega⟩
        rcases arr_update_mem ha y hy with rfl | hy0
        · exact Quintic_mul_canon' q factor y hq1
        · exact hcur y hy0
    · intro r hbody
      unfold AspisV2Prover.f5w24_prover.eval_at_ood_loop0_loop0.body at hbody
      obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hcur
      | some _ =>
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq] at hbody; cases hbody
  intro basis width factor b' hw0 hbas hloop
  unfold AspisV2Prover.f5w24_prover.eval_at_ood_loop0 at hloop
  refine loop_inv_nat _ (fun s => 512 - s.2.1.val)
    (fun s => 0 < s.2.1.val ∧ ∀ q ∈ s.1.val, CanonQ q)
    (fun r => ∀ q ∈ r.val, CanonQ q)
    ?_ (512 - width.val) (basis, width, factor) le_rfl ⟨hw0, hbas⟩ b' hloop
  rintro ⟨cur, w, fac⟩ ⟨hwpos, hcur⟩
  dsimp only at hwpos hcur
  constructor
  · rintro ⟨cur', w', fac'⟩ hbody
    dsimp only at hbody
    unfold AspisV2Prover.f5w24_prover.eval_at_ood_loop0.body at hbody
    split_ifs at hbody with hlt
    · have hwlt : w.val < 512 := hlt
      obtain ⟨b1, hb1, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl, rfl⟩
      have hmul : (Std.Usize.wrapping_mul w 2#usize).val = w.val * 2 := by
        rw [Std.Usize.wrapping_mul_val_eq, UScalar.size_def]
        have h2 : (2#usize).val = 2 := rfl
        have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
          cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
        rw [h2]; exact Nat.mod_eq_of_lt (by omega)
      exact ⟨⟨by dsimp only; rw [hmul]; omega, hinner _ cur w fac b1 hcur hb1⟩, by dsimp only; rw [hmul]; omega⟩
    · simp only [Result.ok.injEq] at hbody; cases hbody
  · intro r hbody
    dsimp only at hbody
    unfold AspisV2Prover.f5w24_prover.eval_at_ood_loop0.body at hbody
    split_ifs at hbody with hlt
    · obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq] at hbody; cases hbody
    · simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hcur

theorem eval_at_ood_eq_of_base_canon
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (pt : QuinticCirclePoint)
    (hbase : ∀ col ∈ base_coeffs.val, ∀ m ∈ col.val, m.val < 2147483648) :
    AspisV2ProverPin8.f5w24_prover.eval_at_ood base_coeffs h1_coeffs h2_coeffs d_coeffs pt =
      AspisV2Prover.f5w24_prover.eval_at_ood base_coeffs h1_coeffs h2_coeffs d_coeffs pt := by
  have hloop1_eq : ∀ iter basis out,
      (∀ q ∈ basis.val, CanonQ q) →
      AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1 iter base_coeffs h1_coeffs h2_coeffs d_coeffs pt.y basis out =
        AspisV2Prover.f5w24_prover.eval_at_ood_loop1 iter base_coeffs h1_coeffs h2_coeffs d_coeffs pt.y basis out := by
    intro iter basis out hbas
    have hinner : ∀ col, (∀ m ∈ col.val, m.val < 2147483648) →
        ∀ it p0 p1,
        AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1_loop0 it basis p0 p1 col =
          AspisV2Prover.f5w24_prover.eval_at_ood_loop1_loop0 it basis p0 p1 col := by
      intro col hcol it p0 p1
      unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1_loop0
        AspisV2Prover.f5w24_prover.eval_at_ood_loop1_loop0
      apply loop_congr; rintro ⟨it1, x0, x1⟩
      unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1_loop0.body
        AspisV2Prover.f5w24_prover.eval_at_ood_loop1_loop0.body
      simp only [eq_aspis_core_field_quintic_Quintic_add]
      apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
      cases opt with
      | none => rfl
      | some k =>
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        apply bind_congr_ok; intro q hq
        apply bind_congr_ok; intro m hm
        rw [Quintic_mul_m31_eq_of_canon q m (hbas q (arr_idx_mem hq)) (hcol m (arr_idx_mem hm))]
        apply bind_congr_ok; intro _ _
        apply bind_congr_ok; intro _ _
        apply bind_congr_ok; intro m1 hm1
        rw [Quintic_mul_m31_eq_of_canon q m1 (hbas q (arr_idx_mem hq)) (hcol m1 (arr_idx_mem hm1))]
    unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1
      AspisV2Prover.f5w24_prover.eval_at_ood_loop1
    apply loop_congr; rintro ⟨it1, o1⟩
    unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood_loop1.body
      AspisV2Prover.f5w24_prover.eval_at_ood_loop1.body
    simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_mul,
      eq_aspis_core_field_quintic_Quintic_add, eq_f5w24_prover_eval_at_ood_loop1_loop1]
    apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
    cases opt with
    | none => rfl
    | some l =>
      dsimp only
      split_ifs
      · apply bind_congr_ok; intro col hcol
        rw [hinner col (hbase col (arr_idx_mem hcol))]
      · rfl
  unfold AspisV2ProverPin8.f5w24_prover.eval_at_ood AspisV2Prover.f5w24_prover.eval_at_ood
  simp only [eq_aspis_core_field_quintic_Quintic_ZERO, eq_aspis_core_field_quintic_Quintic_ONE,
    eq_f5w24_prover_eval_at_ood_loop0, eq_f5w24_format_COLS]
  have hbas0 : ∀ q ∈ (Array.repeat 512#usize Quintic.ONE).val, CanonQ q := fun q hq => by
    rw [Array.repeat_val, List.mem_replicate] at hq; exact hq.2 ▸ Quintic_ONE_canon
  apply bind_congr_ok; intro basis1 hb1
  exact hloop1_eq _ basis1 _ (eval_at_ood_loop0_canon _ 1#usize pt.x basis1 (by decide) hbas0 hb1)

/-! ### 9. `f5w24_prover.open_fibre_f5`, `eval_q1_at_g`, `append_openings` -/

private theorem open_fibre_f5_loop0_canon :
    ∀ iter basis x b',
      (∀ v ∈ basis.val, v.val < 2147483647) →
      AspisV2Prover.f5w24_prover.open_fibre_f5_loop0 iter basis x = Result.ok b' →
      ∀ v ∈ b'.val, v.val < 2147483647 := by
  have hinner : ∀ iter basis x n b',
      (∀ v ∈ basis.val, v.val < 2147483647) →
      AspisV2Prover.f5w24_prover.open_fibre_f5_loop0_loop0 iter basis x n = Result.ok b' →
      ∀ v ∈ b'.val, v.val < 2147483647 := by
    intro iter basis x n b' hbas hloop
    unfold AspisV2Prover.f5w24_prover.open_fibre_f5_loop0_loop0 at hloop
    refine loop_inv_nat _ (fun s => s.1.end.val - s.1.start.val)
      (fun s => ∀ v ∈ s.2.val, v.val < 2147483647)
      (fun r => ∀ v ∈ r.val, v.val < 2147483647)
      ?_ (iter.end.val - iter.start.val) (iter, basis) le_rfl hbas b' hloop
    rintro ⟨it, cur⟩ hcur
    constructor
    · rintro ⟨it', cur'⟩ hbody
      unfold AspisV2Prover.f5w24_prover.open_fibre_f5_loop0_loop0.body at hbody
      obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq] at hbody; cases hbody
      | some j =>
        obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
        obtain ⟨m, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨m1, hm1, hbody⟩ := bind_ok_iff hbody
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
        obtain ⟨a, ha, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
        rcases hbody with ⟨rfl, rfl⟩
        refine ⟨fun y hy => ?_, by dsimp only; rw [hend1, hst1]; omega⟩
        rcases arr_update_mem ha y hy with rfl | hy0
        · exact m31_mul_canon' hm1
        · exact hcur y hy0
    · intro r hbody
      unfold AspisV2Prover.f5w24_prover.open_fibre_f5_loop0_loop0.body at hbody
      obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hcur
      | some _ =>
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq] at hbody; cases hbody
  intro iter basis x b' hbas hloop
  unfold AspisV2Prover.f5w24_prover.open_fibre_f5_loop0 at hloop
  refine loop_inv_nat _ (fun s => (s.1.end.val - s.1.start.val).toNat)
    (fun s => ∀ v ∈ s.2.1.val, v.val < 2147483647)
    (fun r => ∀ v ∈ r.val, v.val < 2147483647)
    ?_ (iter.end.val - iter.start.val).toNat (iter, basis, x) le_rfl hbas b' hloop
  rintro ⟨it, cur, xc⟩ hcur
  constructor
  · rintro ⟨it', cur', xc'⟩ hbody
    unfold AspisV2Prover.f5w24_prover.open_fibre_f5_loop0.body at hbody
    obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
    simp only [Aeneas.Std.uncurry] at hbody
    cases opt with
    | none => simp only [Result.ok.injEq] at hbody; cases hbody
    | some bit =>
      obtain ⟨_, hlt, hst1, hend1⟩ := i32_range_next_some hnext
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨bas1, hbas1, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl, rfl⟩
      exact ⟨hinner _ cur xc _ bas1 hcur hbas1, by dsimp only; rw [hend1, hst1]; omega⟩
  · intro r hbody
    unfold AspisV2Prover.f5w24_prover.open_fibre_f5_loop0.body at hbody
    obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
    simp only [Aeneas.Std.uncurry] at hbody
    cases opt with
    | none => simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hcur
    | some _ =>
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq] at hbody; cases hbody

theorem open_fibre_f5_eq_of_canon
    (u : AspisV2Prover.aspis_core.r0.domain.FibreIndex)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (hh1 : ∀ q ∈ h1_coeffs.val, CanonQ q)
    (hh2 : ∀ q ∈ h2_coeffs.val, CanonQ q)
    (hd : ∀ q ∈ d_coeffs.val, CanonQ q) :
    AspisV2ProverPin8.f5w24_prover.open_fibre_f5 u base_coeffs h1_coeffs h2_coeffs d_coeffs =
      AspisV2Prover.f5w24_prover.open_fibre_f5 u base_coeffs h1_coeffs h2_coeffs d_coeffs := by
  have heval : ∀ basis pt coeff,
      (∀ v ∈ basis.val, v.val < 2147483647) → (∀ q ∈ coeff.val, CanonQ q) →
      AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col basis pt coeff =
        AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col basis pt coeff := by
    intro basis pt coeff hbas hcoeff
    have hinner : ∀ it ch j (b : M31), b.val < 2147483647 →
        AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0 it coeff ch j b =
          AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0 it coeff ch j b := by
      intro it ch j b hb
      unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0
        AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0
      apply loop_congr; rintro ⟨it1, c1⟩
      unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0.body
        AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0_loop0.body
      simp only [eq_aspis_core_field_quintic_Quintic_add]
      apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
      cases opt with
      | none => rfl
      | some k =>
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        apply bind_congr_ok; intro _ _
        apply bind_congr_ok; intro q1 hq1
        rw [Quintic_mul_m31_eq_of_canon q1 b (hcoeff q1 (arr_idx_mem hq1)) (by omega)]
    have houter : ∀ it ch,
        AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0 it basis coeff ch =
          AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0 it basis coeff ch := by
      intro it ch
      unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0
        AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0
      apply loop_congr; rintro ⟨it1, c1⟩
      unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col_loop0.body
        AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col_loop0.body
      apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
      cases opt with
      | none => rfl
      | some j =>
        apply bind_congr_ok; intro b hb
        rw [hinner _ c1 j b (hbas b (arr_idx_mem hb))]
    unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5.eval_f_col
      AspisV2Prover.f5w24_prover.open_fibre_f5.eval_f_col
    simp only [eq_aspis_core_field_quintic_Quintic_ZERO, houter,
      eq_aspis_core_field_quintic_Quintic_from_m31,
      eq_aspis_core_r0_fold_phi_inverse,
      eq_aspis_core_field_quintic_Quintic_Insts_Aspis_coreR0ScalarCodeField]
  unfold AspisV2ProverPin8.f5w24_prover.open_fibre_f5
    AspisV2Prover.f5w24_prover.open_fibre_f5
  simp only [eq_aspis_core_r0_domain_fibre_point,
    eq_aspis_core_field_M31_Insts_Aspis_coreR0ScalarCodeField,
    eq_aspis_core_field_M31_ONE, eq_aspis_core_field_M31_mul,
    eq_aspis_core_field_M31_double, eq_aspis_core_field_M31_sub,
    eq_f5w24_prover_open_fibre_f5_loop0, eq_f5w24_prover_open_fibre_f5_loop1,
    eq_f5w24_prover_open_fibre_f5_loop2, eq_f5w24_prover_open_fibre_f5_loop3]
  apply bind_congr_ok; intro pt _
  apply bind_congr_ok; intro m _
  apply bind_congr_ok; intro m1 _
  apply bind_congr_ok; intro x _
  have hinit : ∀ v ∈ (Array.repeat 256#usize M31.ONE).val, v.val < 2147483647 := by
    intro v hv; rw [Array.repeat_val, List.mem_replicate] at hv; exact hv.2 ▸ m31_one_lt
  apply bind_congr_ok; intro basis1 hb1
  have hb1_c := open_fibre_f5_loop0_canon _ _ x basis1 hinit hb1
  apply bind_congr_ok; intro c1_buf1 _
  rw [heval basis1 pt d_coeffs hb1_c hd, heval basis1 pt h1_coeffs hb1_c hh1,
      heval basis1 pt h2_coeffs hb1_c hh2]

private theorem eval_q1_at_g_loop0_canon :
    ∀ iter basis x b',
      (∀ v ∈ basis.val, v.val < 2147483647) →
      AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0 iter basis x = Result.ok b' →
      ∀ v ∈ b'.val, v.val < 2147483647 := by
  have hinner : ∀ iter basis x n b',
      (∀ v ∈ basis.val, v.val < 2147483647) →
      AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0_loop0 iter basis x n = Result.ok b' →
      ∀ v ∈ b'.val, v.val < 2147483647 := by
    intro iter basis x n b' hbas hloop
    unfold AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0_loop0 at hloop
    refine loop_inv_nat _ (fun s => s.1.end.val - s.1.start.val)
      (fun s => ∀ v ∈ s.2.val, v.val < 2147483647)
      (fun r => ∀ v ∈ r.val, v.val < 2147483647)
      ?_ (iter.end.val - iter.start.val) (iter, basis) le_rfl hbas b' hloop
    rintro ⟨it, cur⟩ hcur
    constructor
    · rintro ⟨it', cur'⟩ hbody
      unfold AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0_loop0.body at hbody
      obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq] at hbody; cases hbody
      | some j =>
        obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
        obtain ⟨m, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨m1, hm1, hbody⟩ := bind_ok_iff hbody
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
        obtain ⟨a, ha, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
        rcases hbody with ⟨rfl, rfl⟩
        refine ⟨fun y hy => ?_, by dsimp only; rw [hend1, hst1]; omega⟩
        rcases arr_update_mem ha y hy with rfl | hy0
        · exact m31_mul_canon' hm1
        · exact hcur y hy0
    · intro r hbody
      unfold AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0_loop0.body at hbody
      obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hcur
      | some _ =>
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq] at hbody; cases hbody
  intro iter basis x b' hbas hloop
  unfold AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0 at hloop
  refine loop_inv_nat _ (fun s => (s.1.end.val - s.1.start.val).toNat)
    (fun s => ∀ v ∈ s.2.1.val, v.val < 2147483647)
    (fun r => ∀ v ∈ r.val, v.val < 2147483647)
    ?_ (iter.end.val - iter.start.val).toNat (iter, basis, x) le_rfl hbas b' hloop
  rintro ⟨it, cur, xc⟩ hcur
  constructor
  · rintro ⟨it', cur', xc'⟩ hbody
    unfold AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0.body at hbody
    obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
    simp only [Aeneas.Std.uncurry] at hbody
    cases opt with
    | none => simp only [Result.ok.injEq] at hbody; cases hbody
    | some bit =>
      obtain ⟨_, hlt, hst1, hend1⟩ := i32_range_next_some hnext
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨bas1, hbas1, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl, rfl⟩
      exact ⟨hinner _ cur xc _ bas1 hcur hbas1, by dsimp only; rw [hend1, hst1]; omega⟩
  · intro r hbody
    unfold AspisV2Prover.f5w24_prover.eval_q1_at_g_loop0.body at hbody
    obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
    simp only [Aeneas.Std.uncurry] at hbody
    cases opt with
    | none => simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hcur
    | some _ =>
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq] at hbody; cases hbody

theorem eval_q1_at_g_eq_of_canon
    (q1 : Slice Decic) (u_idx : Usize)
    (hq1 : ∀ d ∈ q1.val, CanonD d) :
    AspisV2ProverPin8.f5w24_prover.eval_q1_at_g q1 u_idx =
      AspisV2Prover.f5w24_prover.eval_q1_at_g q1 u_idx := by
  have hloop1 : ∀ iter basis acc,
      (∀ v ∈ basis.val, v.val < 2147483647) →
      AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop1 iter q1 basis acc =
        AspisV2Prover.f5w24_prover.eval_q1_at_g_loop1 iter q1 basis acc := by
    intro iter basis acc hbas
    unfold AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop1
      AspisV2Prover.f5w24_prover.eval_q1_at_g_loop1
    apply loop_congr; rintro ⟨it1, ac⟩
    unfold AspisV2ProverPin8.f5w24_prover.eval_q1_at_g_loop1.body
      AspisV2Prover.f5w24_prover.eval_q1_at_g_loop1.body
    simp only [eq_aspis_core_field_decic_Decic_add]
    apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
    cases opt with
    | none => rfl
    | some j =>
      apply bind_congr_ok; intro d hd
      apply bind_congr_ok; intro m hm
      rw [Decic_mul_m31_eq_of_canon d m (hq1 d (slice_idx_mem hd))
        (by have := hbas m (arr_idx_mem hm); omega)]
  unfold AspisV2ProverPin8.f5w24_prover.eval_q1_at_g AspisV2Prover.f5w24_prover.eval_q1_at_g
  simp only [eq_aspis_core_r0_domain_FibreIndex_new,
    eq_aspis_core_r0_Error_Insts_CoreFmtDebug, eq_fast_domain_line_node,
    eq_aspis_core_field_M31_ONE, eq_f5w24_prover_eval_q1_at_g_loop0,
    eq_aspis_core_field_decic_Decic_ZERO]
  apply bind_congr_ok; intro r _
  apply bind_congr_ok; intro fi _
  apply bind_congr_ok; intro x0 _
  have hinit : ∀ v ∈ (Array.repeat 256#usize M31.ONE).val, v.val < 2147483647 := by
    intro v hv; rw [Array.repeat_val, List.mem_replicate] at hv; exact hv.2 ▸ m31_one_lt
  apply bind_congr_ok; intro basis1 hb1
  exact hloop1 _ basis1 _ (eval_q1_at_g_loop0_canon _ _ x0 basis1 hinit hb1)

theorem append_openings_eq_of_canon
    {H : Type} (inst : AspisV2Prover.aspis_core.digest.Digest32 H) (hash : H)
    (pref : alloc.vec.Vec U8) (queries : Array Std.U32 21#usize)
    (base_coeffs : Array (Array M31 1024#usize) 27#usize)
    (h1_coeffs h2_coeffs d_coeffs : Array Quintic 1024#usize)
    (q1 : Slice Decic)
    (c1_salt_seed c2_salt_seed folded_salt_seed : Array U8 32#usize)
    (hh1 : ∀ q ∈ h1_coeffs.val, CanonQ q)
    (hh2 : ∀ q ∈ h2_coeffs.val, CanonQ q)
    (hd : ∀ q ∈ d_coeffs.val, CanonQ q)
    (hq1 : ∀ d ∈ q1.val, CanonD d) :
    AspisV2ProverPin8.f5w24_prover.append_openings inst hash pref queries base_coeffs
      h1_coeffs h2_coeffs d_coeffs q1 c1_salt_seed c2_salt_seed folded_salt_seed =
      AspisV2Prover.f5w24_prover.append_openings inst hash pref queries base_coeffs
        h1_coeffs h2_coeffs d_coeffs q1 c1_salt_seed c2_salt_seed folded_salt_seed := by
  have hinner : ∀ it p f_idx,
      AspisV2ProverPin8.f5w24_prover.append_openings_loop0_loop0 it p q1 f_idx =
        AspisV2Prover.f5w24_prover.append_openings_loop0_loop0 it p q1 f_idx := by
    intro it p f_idx
    unfold AspisV2ProverPin8.f5w24_prover.append_openings_loop0_loop0
      AspisV2Prover.f5w24_prover.append_openings_loop0_loop0
    apply loop_congr; rintro ⟨it1, p1⟩
    unfold AspisV2ProverPin8.f5w24_prover.append_openings_loop0_loop0.body
      AspisV2Prover.f5w24_prover.append_openings_loop0_loop0.body
    simp only [eq_aspis_core_field_decic_Decic_to_le_bytes]
    apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
    cases opt with
    | none => rfl
    | some s =>
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, eval_q1_at_g_eq_of_canon q1 _ hq1]
  have houter : ∀ p qi,
      AspisV2ProverPin8.f5w24_prover.append_openings_loop0 inst hash p queries base_coeffs
        h1_coeffs h2_coeffs d_coeffs q1 c1_salt_seed c2_salt_seed folded_salt_seed qi =
        AspisV2Prover.f5w24_prover.append_openings_loop0 inst hash p queries base_coeffs
          h1_coeffs h2_coeffs d_coeffs q1 c1_salt_seed c2_salt_seed folded_salt_seed qi := by
    intro p qi
    unfold AspisV2ProverPin8.f5w24_prover.append_openings_loop0
      AspisV2Prover.f5w24_prover.append_openings_loop0
    apply loop_congr; rintro ⟨p1, qi1⟩
    unfold AspisV2ProverPin8.f5w24_prover.append_openings_loop0.body
      AspisV2Prover.f5w24_prover.append_openings_loop0.body
    simp only [eq_f5w24_format_QUERIES, eq_aspis_core_r0_domain_FibreIndex_new,
      eq_aspis_core_r0_domain_FibreIndex_get, eq_f5w24_prover_salt_at, hinner]
    split_ifs
    · apply bind_congr_ok; intro _ _
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
      apply bind_congr_ok; intro r _
      cases r with
      | Err _ => rfl
      | Ok u =>
        dsimp only
        rw [open_fibre_f5_eq_of_canon u base_coeffs h1_coeffs h2_coeffs d_coeffs hh1 hh2 hd]
    · rfl
  unfold AspisV2ProverPin8.f5w24_prover.append_openings
    AspisV2Prover.f5w24_prover.append_openings
  simp only [houter, eq_f5w24_format_QUERIES]

/-! ### 10. `f5w24_rank.ranks_joint_g_loop5` -/

private theorem basis_m31_canon (x : M31) :
    ∀ v, AspisV2Prover.f5w24_rank.basis_m31 x = Result.ok v →
      ∀ m ∈ v.val, m.val < 2147483647 := by
  have hinner : ∀ iter x0 v v',
      (∀ m ∈ v.val, m.val < 2147483647) →
      AspisV2Prover.f5w24_rank.basis_m31_loop0_loop0 iter x0 v = Result.ok v' →
      ∀ m ∈ v'.val, m.val < 2147483647 := by
    intro iter x0 v v' hv hloop
    unfold AspisV2Prover.f5w24_rank.basis_m31_loop0_loop0 at hloop
    refine loop_inv_nat _ (fun s => s.1.end.val - s.1.start.val)
      (fun s => ∀ m ∈ s.2.val, m.val < 2147483647)
      (fun r => ∀ m ∈ r.val, m.val < 2147483647)
      ?_ (iter.end.val - iter.start.val) (iter, v) le_rfl hv v' hloop
    rintro ⟨it, cur⟩ hcur
    constructor
    · rintro ⟨it', cur'⟩ hbody
      unfold AspisV2Prover.f5w24_rank.basis_m31_loop0_loop0.body at hbody
      obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq] at hbody; cases hbody
      | some j =>
        obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
        obtain ⟨m, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨m1, hm1, hbody⟩ := bind_ok_iff hbody
        obtain ⟨v1, hv1, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
        rcases hbody with ⟨rfl, rfl⟩
        refine ⟨fun y hy => ?_, by dsimp only; rw [hend1, hst1]; omega⟩
        rcases vec_push_mem hv1 y hy with rfl | hy0
        · exact m31_mul_canon' hm1
        · exact hcur y hy0
    · intro r hbody
      unfold AspisV2Prover.f5w24_rank.basis_m31_loop0_loop0.body at hbody
      obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hcur
      | some _ =>
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq] at hbody; cases hbody
  intro v hv
  unfold AspisV2Prover.f5w24_rank.basis_m31 at hv
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hv
  unfold AspisV2Prover.f5w24_rank.basis_m31_loop0 at hv
  have hinit : ∀ m ∈ (alloc.slice.Slice.into_vec
      (Array.to_slice (Array.make 1#usize [M31.ONE]))).val, m.val < 2147483647 := by
    intro m hm
    have hv1 : (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [M31.ONE]))).val = [M31.ONE] := by
      rw [show (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [M31.ONE]))).val =
          (Array.to_slice (Array.make 1#usize [M31.ONE])).val from rfl, Array.val_to_slice]
      rfl
    rw [hv1, List.mem_singleton] at hm
    exact hm ▸ m31_one_lt
  refine loop_inv_nat _ (fun s => (s.1.end.val - s.1.start.val).toNat)
    (fun s => ∀ m ∈ s.2.2.val, m.val < 2147483647)
    (fun r => ∀ m ∈ r.val, m.val < 2147483647)
    ?_ 8 (({ start := 0#i32, «end» := 8#i32 } : core.ops.range.Range I32), x, _) (by dsimp only; decide) hinit v hv
  rintro ⟨it, xc, cur⟩ hcur
  constructor
  · rintro ⟨it', xc', cur'⟩ hbody
    unfold AspisV2Prover.f5w24_rank.basis_m31_loop0.body at hbody
    obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
    simp only [Aeneas.Std.uncurry] at hbody
    cases opt with
    | none => simp only [Result.ok.injEq] at hbody; cases hbody
    | some _ =>
      obtain ⟨_, hlt, hst1, hend1⟩ := i32_range_next_some hnext
      obtain ⟨v1, hv1, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl, rfl⟩
      exact ⟨hinner _ xc cur v1 hcur hv1, by dsimp only; rw [hend1, hst1]; omega⟩
  · intro r hbody
    unfold AspisV2Prover.f5w24_rank.basis_m31_loop0.body at hbody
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

theorem ranks_joint_g_loop5_eq_of_canon
    (iter : core.ops.range.Range Usize)
    (g_ext : Array Decic 3#usize) (queries : Slice Std.U32)
    (m : alloc.vec.Vec Quintic) (row_idx : Usize)
    (buf_g : Array Decic 1024#usize) (a : Array Decic 4#usize)
    (ha : ∀ d ∈ a.val, CanonD d) :
    AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5 iter g_ext queries m row_idx buf_g a =
      AspisV2Prover.f5w24_rank.ranks_joint_g_loop5 iter g_ext queries m row_idx buf_g a := by
  have hinner : ∀ base, (∀ v ∈ base.val, v.val < 2147483647) →
      ∀ it m1 ri bg,
      AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0 it g_ext m1 ri bg a base =
        AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0 it g_ext m1 ri bg a base := by
    intro base hbase it m1 ri bg
    have hl3 : ∀ it3 bg3 s j,
        AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0 it3 bg3 a base s j =
          AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0 it3 bg3 a base s j := by
      intro it3 bg3 s j
      unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0
        AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0
      apply loop_congr; rintro ⟨it4, bg4⟩
      unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0.body
        AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0_loop0.body
      apply bind_congr_ok; rintro ⟨opt, it5⟩ _; simp only [Aeneas.Std.uncurry]
      cases opt with
      | none => rfl
      | some t =>
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
        apply bind_congr_ok; intro d hd
        apply bind_congr_ok; intro mv hmv
        rw [Decic_mul_m31_eq_of_canon d mv (ha d (arr_idx_mem hd))
          (by have := hbase mv (vec_idx_mem hmv); omega)]
    have hl2 : ∀ it2 bg2 s,
        AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0 it2 bg2 a base s =
          AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0 it2 bg2 a base s := by
      intro it2 bg2 s
      unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0
        AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0
      apply loop_congr; rintro ⟨it3, bg3⟩
      unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0_loop0.body
        AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0_loop0.body
      apply bind_congr_ok; rintro ⟨opt, it4⟩ _; simp only [Aeneas.Std.uncurry]
      cases opt with
      | none => rfl
      | some j => dsimp only; simp only [hl3]
    unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0
      AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0
    apply loop_congr; rintro ⟨it1, m2, ri2, bg2⟩
    unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5_loop0.body
      AspisV2Prover.f5w24_rank.ranks_joint_g_loop5_loop0.body
    simp only [eq_aspis_core_field_decic_Decic_Insts_CoreCloneClone,
      eq_aspis_core_field_decic_Decic_ZERO, eq_f5w24_rank_ranks_joint_g_push_batch_g]
    apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
    cases opt with
    | none => rfl
    | some s => dsimp only; simp only [hl2]
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5
    AspisV2Prover.f5w24_rank.ranks_joint_g_loop5
  apply loop_congr; rintro ⟨it1, m1, ri1, bg1⟩
  unfold AspisV2ProverPin8.f5w24_rank.ranks_joint_g_loop5.body
    AspisV2Prover.f5w24_rank.ranks_joint_g_loop5.body
  simp only [eq_aspis_core_r0_domain_FibreIndex_new,
    eq_aspis_core_r0_Error_Insts_CoreFmtDebug, eq_fast_domain_line_node,
    eq_f5w24_rank_basis_m31]
  apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
  cases opt with
  | none => rfl
  | some qi =>
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
    apply bind_congr_ok; intro u _
    apply bind_congr_ok; intro r _
    apply bind_congr_ok; intro fi _
    apply bind_congr_ok; intro m2 _
    apply bind_congr_ok; intro base hbase
    rw [hinner base (basis_m31_canon m2 base hbase)]

/-! ### 11. `line_sums_half_g` and `line_sums_and_cubic_g` -/

theorem line_sums_half_g_eq_of_canon
    (openings : Slice U8) (queries : Array Std.U32 21#usize)
    (geo : AspisV2Prover.f5w24_one_tx.QueryGeometryF5)
    (w : Array Quintic 21#usize)
    (line : Slice (Array Quintic 2#usize))
    (half_idx : Usize)
    (hopen : FoldedLeavesCanon openings) (hgeo : InversesCanon geo) :
    AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g openings queries geo w line half_idx =
      AspisV2Prover.f5w24_one_tx.line_sums_half_g openings queries geo w line half_idx := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_half_g
    AspisV2Prover.f5w24_one_tx.line_sums_half_g
  simp only [
    eq_aspis_core_field_quintic_Quintic_ZERO,
    line_sums_half_g_loop0_eq_of_canon openings queries geo half_idx hopen hgeo,
    eq_aspis_core_field_quintic_DenseDot_new,
    eq_f5w24_format_QUERIES,
    eq_f5w24_one_tx_line_sums_half_g_loop1,
    eq_f5w24_one_tx_line_sums_half_g_loop2,
    eq_f5w24_one_tx_line_sums_half_g_loop3,
    eq_f5w24_one_tx_line_sums_half_g_loop4,
    eq_f5w24_one_tx_line_sums_half_g_loop5,
    eq_aspis_core_field_quintic_DenseDot_finish]

theorem line_sums_and_cubic_g_eq_of_canon
    (openings : Slice U8) (queries : Array Std.U32 21#usize)
    (geo : AspisV2Prover.f5w24_one_tx.QueryGeometryF5)
    (w : Array Quintic 21#usize)
    (line : Slice (Array Quintic 2#usize))
    (alpha : Array Decic 2#usize) (merged : Array Decic 4#usize)
    (hopen : FoldedLeavesCanon openings) (hgeo : InversesCanon geo) :
    AspisV2ProverPin8.f5w24_one_tx.line_sums_and_cubic_g openings queries geo w line alpha merged =
      AspisV2Prover.f5w24_one_tx.line_sums_and_cubic_g openings queries geo w line alpha merged := by
  unfold AspisV2ProverPin8.f5w24_one_tx.line_sums_and_cubic_g
    AspisV2Prover.f5w24_one_tx.line_sums_and_cubic_g
  simp only [
    eq_f5w24_one_tx_cubic_g,
    line_sums_half_g_eq_of_canon openings queries geo w line 0#usize hopen hgeo,
    line_sums_half_g_eq_of_canon openings queries geo w line 1#usize hopen hgeo,
    eq_aspis_core_field_decic_Decic_new]

/-! ### 12. `build_certificate_and_hints_f5_loop2` -/

private theorem cert_loop2_loop0_canon :
    ∀ iter node basis n b',
      (∀ v ∈ basis.val, v.val < 2147483647) →
      AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0 iter node basis n = Result.ok b' →
      ∀ v ∈ b'.val, v.val < 2147483647 := by
  have hinner : ∀ iter node basis n b',
      (∀ v ∈ basis.val, v.val < 2147483647) →
      AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0 iter node basis n = Result.ok b' →
      ∀ v ∈ b'.val, v.val < 2147483647 := by
    intro iter node basis n b' hbas hloop
    unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0 at hloop
    refine loop_inv_nat _ (fun s => s.1.end.val - s.1.start.val)
      (fun s => ∀ v ∈ s.2.val, v.val < 2147483647)
      (fun r => ∀ v ∈ r.val, v.val < 2147483647)
      ?_ (iter.end.val - iter.start.val) (iter, basis) le_rfl hbas b' hloop
    rintro ⟨it, cur⟩ hcur
    constructor
    · rintro ⟨it', cur'⟩ hbody
      unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0.body at hbody
      obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq] at hbody; cases hbody
      | some j =>
        obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
        obtain ⟨m, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨m1, hm1, hbody⟩ := bind_ok_iff hbody
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
        obtain ⟨a, ha, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
        rcases hbody with ⟨rfl, rfl⟩
        refine ⟨fun y hy => ?_, by dsimp only; rw [hend1, hst1]; omega⟩
        rcases arr_update_mem ha y hy with rfl | hy0
        · exact m31_mul_canon' hm1
        · exact hcur y hy0
    · intro r hbody
      unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0_loop0.body at hbody
      obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.uncurry] at hbody
      cases opt with
      | none => simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hcur
      | some _ =>
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
        obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
        simp only [Result.ok.injEq] at hbody; cases hbody
  intro iter node basis n b' hbas hloop
  unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0 at hloop
  refine loop_inv_nat _ (fun s => (s.1.end.val - s.1.start.val).toNat)
    (fun s => ∀ v ∈ s.2.2.1.val, v.val < 2147483647)
    (fun r => ∀ v ∈ r.val, v.val < 2147483647)
    ?_ (iter.end.val - iter.start.val).toNat (iter, node, basis, n) le_rfl hbas b' hloop
  rintro ⟨it, nd, cur, nc⟩ hcur
  constructor
  · rintro ⟨it', nd', cur', nc'⟩ hbody
    unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0.body at hbody
    obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
    simp only [Aeneas.Std.uncurry] at hbody
    cases opt with
    | none => simp only [Result.ok.injEq] at hbody; cases hbody
    | some _ =>
      obtain ⟨_, hlt, hst1, hend1⟩ := i32_range_next_some hnext
      obtain ⟨bas1, hbas1, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Result.ok.injEq, ControlFlow.cont.injEq,
        Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨hinner _ nd cur nc bas1 hcur hbas1, by dsimp only; rw [hend1, hst1]; omega⟩
  · intro r hbody
    unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop0.body at hbody
    obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
    simp only [Aeneas.Std.uncurry] at hbody
    cases opt with
    | none => simp only [Result.ok.injEq, ControlFlow.done.injEq] at hbody; subst hbody; exact hcur
    | some _ =>
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Result.ok.injEq] at hbody; cases hbody

theorem build_certificate_and_hints_f5_loop2_eq_of_canon
    (iter : core.ops.range.Range Usize)
    (geo : AspisV2Prover.f5w24_one_tx.QueryGeometryF5)
    (w : Array Quintic 21#usize) (query : alloc.vec.Vec Quintic)
    (hw : ∀ q ∈ w.val, CanonQ q) :
    AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2 iter geo w query =
      AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2 iter geo w query := by
  have hinner : ∀ it q i basis,
      (∀ v ∈ basis.val, v.val < 2147483647) →
      AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1 it w q i basis =
        AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1 it w q i basis := by
    intro it q i basis hbas
    unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1
      AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1
    apply loop_congr; rintro ⟨it1, q1⟩
    unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1.body
      AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2_loop1.body
    simp only [eq_aspis_core_field_quintic_Quintic_add]
    apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
    cases opt with
    | none => rfl
    | some j =>
      apply bind_congr_ok; intro _ _
      apply bind_congr_ok; intro q2 hq2
      apply bind_congr_ok; intro m hm
      rw [Quintic_mul_m31_eq_of_canon q2 m (hw q2 (arr_idx_mem hq2))
        (by have := hbas m (arr_idx_mem hm); omega)]
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2
    AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2
  apply loop_congr; rintro ⟨it1, q1⟩
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop2.body
    AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop2.body
  simp only [eq_aspis_core_field_M31_mul, eq_aspis_core_field_M31_double,
    eq_aspis_core_field_M31_sub, eq_aspis_core_field_M31_ONE,
    eq_f5w24_one_tx_build_certificate_and_hints_f5_loop2_loop0]
  apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
  cases opt with
  | none => rfl
  | some i =>
    apply bind_congr_ok; intro _ _
    apply bind_congr_ok; intro _ _
    apply bind_congr_ok; intro _ _
    apply bind_congr_ok; intro node _
    have hinit : ∀ v ∈ (Array.repeat 64#usize M31.ONE).val, v.val < 2147483647 := by
      intro v hv; rw [Array.repeat_val, List.mem_replicate] at hv; exact hv.2 ▸ m31_one_lt
    apply bind_congr_ok; intro basis1 hb1
    rw [hinner _ q1 i basis1 (cert_loop2_loop0_canon _ node _ 1#usize basis1 hinit hb1)]

/-! ### 13. `build_certificate_and_hints_f5_loop4` -/

private theorem cert_loop4_loop0_canon :
    ∀ iter f u s0 s1 s2 r0 r1 r2,
      CanonD s0 → CanonD s1 → CanonD s2 →
      AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0 iter f u s0 s1 s2 =
        Result.ok (r0, r1, r2) →
      CanonD r0 ∧ CanonD r1 ∧ CanonD r2 := by
  intro iter f u s0 s1 s2 r0 r1 r2 h0 h1 h2 hloop
  unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0 at hloop
  refine loop_inv_nat _ (fun s => s.1.end.val - s.1.start.val)
    (fun s => CanonD s.2.1 ∧ CanonD s.2.2.1 ∧ CanonD s.2.2.2)
    (fun r => CanonD r.1 ∧ CanonD r.2.1 ∧ CanonD r.2.2)
    ?_ (iter.end.val - iter.start.val) (iter, s0, s1, s2) le_rfl ⟨h0, h1, h2⟩ (r0, r1, r2) hloop
  rintro ⟨it, a0, a1, a2⟩ ⟨ca0, ca1, ca2⟩
  constructor
  · rintro ⟨it', b0, b1, b2⟩ hbody
    unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0.body at hbody
    obtain ⟨⟨opt, it1⟩, hnext, hbody⟩ := bind_ok_iff hbody
    simp only [Aeneas.Std.uncurry] at hbody
    cases opt with
    | none => simp only [Result.ok.injEq] at hbody; cases hbody
    | some m =>
      obtain ⟨_, hlt, hst1, hend1⟩ := usize_range_next_some hnext
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨d, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨d1, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨d2, hd2, hbody⟩ := bind_ok_iff hbody
      obtain ⟨s01, hs01, hbody⟩ := bind_ok_iff hbody
      obtain ⟨d3, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨d4, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨d5, hd5, hbody⟩ := bind_ok_iff hbody
      obtain ⟨s11, hs11, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨f2, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨u2, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨d12, hd12, hbody⟩ := bind_ok_iff hbody
      obtain ⟨s21, hs21, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq, ControlFlow.cont.injEq, Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨⟨Decic_add_canon a0 d2 ca0 (Decic_mul_canon d d1 d2 hd2) s01 hs01,
              Decic_add_canon a1 d5 ca1 (Decic_mul_canon d3 d4 d5 hd5) s11 hs11,
              Decic_add_canon a2 d12 ca2 (Decic_mul_canon f2 u2 d12 hd12) s21 hs21⟩,
             by dsimp only; rw [hend1, hst1]; omega⟩
  · rintro ⟨b0, b1, b2⟩ hbody
    unfold AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4_loop0.body at hbody
    obtain ⟨⟨opt, _⟩, _, hbody⟩ := bind_ok_iff hbody
    simp only [Aeneas.Std.uncurry] at hbody
    cases opt with
    | none =>
      simp only [Result.ok.injEq, ControlFlow.done.injEq, Prod.mk.injEq] at hbody
      rcases hbody with ⟨rfl, rfl, rfl⟩; exact ⟨ca0, ca1, ca2⟩
    | some _ =>
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      obtain ⟨_, _, hbody⟩ := bind_ok_iff hbody
      simp only [Result.ok.injEq] at hbody; cases hbody

theorem build_certificate_and_hints_f5_loop4_eq_of_inv_lt
    {H : Type} (inst : AspisV2Prover.aspis_core.digest.Digest32 H)
    (iter : core.ops.range.Range Usize)
    (f : alloc.vec.Vec Decic)
    (t : AspisV2Prover.f5w24_verify.TranscriptF5 H)
    (u : alloc.vec.Vec Decic) (i : Std.U32) (cert : alloc.vec.Vec U8)
    (hi : i.val < 2147483648) :
    AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4 inst iter f t u i cert =
      AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4 inst iter f t u i cert := by
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4
    AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4
  apply loop_congr; rintro ⟨it1, f1, t1, u1, c1⟩
  unfold AspisV2ProverPin8.f5w24_one_tx.build_certificate_and_hints_f5_loop4.body
    AspisV2Prover.f5w24_one_tx.build_certificate_and_hints_f5_loop4.body
  simp only [eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop0,
    eq_aspis_core_field_decic_Decic_ZERO, eq_aspis_core_field_decic_Decic_sub,
    eq_aspis_core_field_decic_Decic_add, eq_aspis_core_field_decic_Decic_to_le_bytes,
    eq_f5w24_one_tx_ROW_ROUND, eq_f5w24_verify_TranscriptF5_scalar_f,
    eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop1,
    eq_f5w24_one_tx_build_certificate_and_hints_f5_loop4_loop2]
  apply bind_congr_ok; rintro ⟨opt, it2⟩ _; simp only [Aeneas.Std.uncurry]
  cases opt with
  | none => rfl
  | some b =>
    apply bind_congr_ok; intro n _
    apply bind_congr_ok; rintro ⟨s0, s1, s2⟩ hs; simp only [Aeneas.Std.uncurry]
    have ⟨cs0, cs1, cs2⟩ := cert_loop4_loop0_canon _ f1 u1 _ _ _ s0 s1 s2
      Decic_ZERO_canon Decic_ZERO_canon Decic_ZERO_canon hs
    apply bind_congr_ok; intro d hd
    have cd := Decic_sub_canon s2 s1 cs2 cs1 d hd
    apply bind_congr_ok; intro d1 hd1
    have cd1 := Decic_sub_canon d s1 cd cs1 d1 hd1
    apply bind_congr_ok; intro d2 hd2
    have cd2 := Decic_add_canon d1 s0 cd1 cs0 d2 hd2
    rw [Decic_mul_m31_eq_of_canon d2 i cd2 hi]

end V2.NKWallet.Arith.Pin9ProverHelpers
