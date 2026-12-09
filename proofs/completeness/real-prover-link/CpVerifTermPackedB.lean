import CpVerifTermPackedA

/-!
# Semantic Packed Terminal Bridge — Part B (`ProverAspis` ↔ `AspisX1`)

Refinement of `ProverAspis` value lanes (`reconstruct_10`, `fee_conservation.partial_range`,
`add_value_lanes` with pin3 `fee_amount`) against `AspisRefine.Semantic`.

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
namespace PackedBridge

/-! ## 4. Value Lanes (`add_value_lanes`, `add_value_lanes_loop3`) -/

private theorem pa_reconstruct_10_step_eq
    (a : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (acc : ProverAspis.aspis_core.field.QM31) (idx : Usize) :
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body
      (mapArray trQM31 a) (trQM31 acc) idx =
    mapRes (mapCF2 (fun p => (trQM31 p.1, p.2)) trQM31)
      (ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body
        a acc idx) := by
  unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body
    AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body
  simp only [lift, bind_tc_eq]
  split_ifs
  · simp only [bind_ok, mapRes_bind]
    rw [pa_qm31_add_eq_x1, mapRes_bind_left]
    congr 1; funext q
    rw [array_index_usize_map, mapRes_bind_left]
    congr 1; funext q1
    rw [pa_qm31_add_eq_x1, mapRes_bind_left]
    congr 1; funext acc1
    simp [mapRes_ok, mapCF2]
  · simp [mapRes_ok, mapCF2]

private theorem pa_add_value_loop0_eq_x1
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (ho : CanonOpenings o) :
    ∀ (k : Nat) (idx : Usize) (hk : idx.val + k = 10)
      (rng : Array ProverAspis.aspis_core.field.QM31 33#usize),
      (∀ j : Fin 33, PVQM31.CanonQM31 (rng.val[j.val]'(by rw [rng.property]; scalar_tac))) →
      ∃ out : Array ProverAspis.aspis_core.field.QM31 33#usize,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0
          o rng idx = ok (o, out) ∧
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0
          (trOpenings o) (mapArray trQM31 rng) idx = ok (trOpenings o, mapArray trQM31 out) ∧
        (∀ j : Fin 33, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac))) := by
  intro k; induction k with
  | zero =>
    intro idx hk rng crng
    refine ⟨rng, ?_, ?_, crng⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0
      rw [loop.eq_1]
      simp [uncurry, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0.body,
        show ¬(idx < 10#usize) from by intro h; scalar_tac]
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0
      rw [loop.eq_1]
      simp [uncurry, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0.body,
        show ¬(idx < 10#usize) from by intro h; scalar_tac]
  | succ k ih =>
    intro idx hk rng crng
    have hlt : idx < 10#usize := by scalar_tac
    let q := o.z.val[idx.val]'(by rw [o.z.property]; scalar_tac)
    obtain ⟨q1, hq1_pa, hq1_x1, cq1⟩ := pa_qm31_square_eq_x1 q (ho.1 ⟨idx.val, by omega⟩)
    obtain ⟨q2, hq2_pa, cq2, _⟩ := pa_qm31_sub_refines q1 q cq1 (ho.1 ⟨idx.val, by omega⟩)
    have hq2_x1 : AspisX1.aspis_core.field.QM31.sub (trQM31 q1) (trQM31 q) = ok (trQM31 q2) := by
      rw [pa_qm31_sub_eq_x1, hq2_pa, mapRes_ok]
    obtain ⟨rng1, hrng1, erng1⟩ := array_update_eq rng idx q2 (by scalar_tac)
    have hrng1_x1 : Array.update (mapArray trQM31 rng) idx (trQM31 q2) = ok (mapArray trQM31 rng1) := by
      rw [array_update_map, hrng1, mapRes_ok]
    have crng1 : ∀ j : Fin 33, PVQM31.CanonQM31 (rng1.val[j.val]'(by rw [rng1.property]; scalar_tac)) := by
      intro j; rw [erng1 j]; split_ifs; exact cq2; exact crng j
    have hidx1_val : (Std.Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
      usize_wrapping_add_val idx 1#usize (by scalar_tac)
    obtain ⟨out, hpa, hx1, cout⟩ := ih (Std.Usize.wrapping_add idx 1#usize) (by omega) rng1 crng1
    refine ⟨out, ?_, ?_, cout⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0
      rw [loop.eq_1]
      have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0.body
          o rng idx = ok (.cont (rng1, Std.Usize.wrapping_add idx 1#usize)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0.body
        have hiz : Array.index_usize o.z idx = ok q := array_index_usize_eq o.z idx (by scalar_tac)
        simp only [hlt, ↓reduceIte, hiz, hq1_pa, hq2_pa, hrng1, lift, bind_tc_eq, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hpa
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0
      rw [loop.eq_1]
      have hbody : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0.body
          (trOpenings o) (mapArray trQM31 rng) idx =
          ok (.cont (mapArray trQM31 rng1, Std.Usize.wrapping_add idx 1#usize)) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop0.body
        have hiz : Array.index_usize (trOpenings o).z idx = ok (trQM31 q) := by
          simp only [trOpenings]; rw [array_index_usize_map, array_index_usize_eq o.z idx (by scalar_tac), mapRes_ok]
        simp only [hlt, ↓reduceIte, hiz, hq1_x1, hq2_x1, hrng1_x1, lift, bind_tc_eq, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hx1

private theorem pa_add_value_loop1_eq_x1
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (ho : CanonOpenings o) :
    ∀ (k : Nat) (idx : Usize) (hk : idx.val + k = 10)
      (rng : Array ProverAspis.aspis_core.field.QM31 33#usize),
      (∀ j : Fin 33, PVQM31.CanonQM31 (rng.val[j.val]'(by rw [rng.property]; scalar_tac))) →
      ∃ out : Array ProverAspis.aspis_core.field.QM31 33#usize,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1
          o rng idx = ok (o, out) ∧
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1
          (trOpenings o) (mapArray trQM31 rng) idx = ok (trOpenings o, mapArray trQM31 out) ∧
        (∀ j : Fin 33, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac))) := by
  intro k; induction k with
  | zero =>
    intro idx hk rng crng
    refine ⟨rng, ?_, ?_, crng⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1
      rw [loop.eq_1]
      simp [uncurry, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1.body,
        show ¬(idx < 10#usize) from by intro h; scalar_tac]
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1
      rw [loop.eq_1]
      simp [uncurry, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1.body,
        show ¬(idx < 10#usize) from by intro h; scalar_tac]
  | succ k ih =>
    intro idx hk rng crng
    have hlt : idx < 10#usize := by scalar_tac
    let q := o.succ_z.val[idx.val]'(by rw [o.succ_z.property]; scalar_tac)
    obtain ⟨q1, hq1_pa, hq1_x1, cq1⟩ := pa_qm31_square_eq_x1 q (ho.2.1 ⟨idx.val, by omega⟩)
    obtain ⟨q2, hq2_pa, cq2, _⟩ := pa_qm31_sub_refines q1 q cq1 (ho.2.1 ⟨idx.val, by omega⟩)
    have hq2_x1 : AspisX1.aspis_core.field.QM31.sub (trQM31 q1) (trQM31 q) = ok (trQM31 q2) := by
      rw [pa_qm31_sub_eq_x1, hq2_pa, mapRes_ok]
    have hi10_val : (Std.Usize.wrapping_add 10#usize idx).val = 10 + idx.val :=
      usize_wrapping_add_val 10#usize idx (by scalar_tac)
    obtain ⟨rng1, hrng1, erng1⟩ := array_update_eq rng (Std.Usize.wrapping_add 10#usize idx) q2 (by rw [hi10_val]; scalar_tac)
    have hrng1_x1 : Array.update (mapArray trQM31 rng) (Std.Usize.wrapping_add 10#usize idx) (trQM31 q2) =
        ok (mapArray trQM31 rng1) := by
      rw [array_update_map, hrng1, mapRes_ok]
    have crng1 : ∀ j : Fin 33, PVQM31.CanonQM31 (rng1.val[j.val]'(by rw [rng1.property]; scalar_tac)) := by
      intro j; rw [erng1 j]; split_ifs; exact cq2; exact crng j
    have hidx1_val : (Std.Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
      usize_wrapping_add_val idx 1#usize (by scalar_tac)
    obtain ⟨out, hpa, hx1, cout⟩ := ih (Std.Usize.wrapping_add idx 1#usize) (by omega) rng1 crng1
    refine ⟨out, ?_, ?_, cout⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1
      rw [loop.eq_1]
      have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1.body
          o rng idx = ok (.cont (rng1, Std.Usize.wrapping_add idx 1#usize)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1.body
        have hiz : Array.index_usize o.succ_z idx = ok q := array_index_usize_eq o.succ_z idx (by scalar_tac)
        simp only [hlt, ↓reduceIte, hiz, hq1_pa, hq2_pa, hrng1, lift, bind_tc_eq, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hpa
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1
      rw [loop.eq_1]
      have hbody : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1.body
          (trOpenings o) (mapArray trQM31 rng) idx =
          ok (.cont (mapArray trQM31 rng1, Std.Usize.wrapping_add idx 1#usize)) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop1.body
        have hiz : Array.index_usize (trOpenings o).succ_z idx = ok (trQM31 q) := by
          simp only [trOpenings]; rw [array_index_usize_map, array_index_usize_eq o.succ_z idx (by scalar_tac), mapRes_ok]
        simp only [hlt, ↓reduceIte, hiz, hq1_x1, hq2_x1, hrng1_x1, lift, bind_tc_eq, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hx1

private theorem pa_add_value_loop2_eq_x1
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (ho : CanonOpenings o) :
    ∀ (k : Nat) (idx : Usize) (hk : idx.val + k = 10)
      (rng : Array ProverAspis.aspis_core.field.QM31 33#usize),
      (∀ j : Fin 33, PVQM31.CanonQM31 (rng.val[j.val]'(by rw [rng.property]; scalar_tac))) →
      ∃ out : Array ProverAspis.aspis_core.field.QM31 33#usize,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2
          o rng idx = ok (o, out) ∧
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2
          (trOpenings o) (mapArray trQM31 rng) idx = ok (trOpenings o, mapArray trQM31 out) ∧
        (∀ j : Fin 33, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac))) := by
  intro k; induction k with
  | zero =>
    intro idx hk rng crng
    refine ⟨rng, ?_, ?_, crng⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2
      rw [loop.eq_1]
      simp [uncurry, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body,
        show ¬(idx < 10#usize) from by intro h; scalar_tac]
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2
      rw [loop.eq_1]
      simp [uncurry, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body,
        show ¬(idx < 10#usize) from by intro h; scalar_tac]
  | succ k ih =>
    intro idx hk rng crng
    have hlt : idx < 10#usize := by scalar_tac
    let q := o.xor12_z.val[idx.val]'(by rw [o.xor12_z.property]; scalar_tac)
    obtain ⟨q1, hq1_pa, hq1_x1, cq1⟩ := pa_qm31_square_eq_x1 q (ho.2.2 ⟨idx.val, by omega⟩)
    obtain ⟨q2, hq2_pa, cq2, _⟩ := pa_qm31_sub_refines q1 q cq1 (ho.2.2 ⟨idx.val, by omega⟩)
    have hq2_x1 : AspisX1.aspis_core.field.QM31.sub (trQM31 q1) (trQM31 q) = ok (trQM31 q2) := by
      rw [pa_qm31_sub_eq_x1, hq2_pa, mapRes_ok]
    have hi20_val : (Std.Usize.wrapping_add 20#usize idx).val = 20 + idx.val :=
      usize_wrapping_add_val 20#usize idx (by scalar_tac)
    obtain ⟨rng1, hrng1, erng1⟩ := array_update_eq rng (Std.Usize.wrapping_add 20#usize idx) q2 (by rw [hi20_val]; scalar_tac)
    have hrng1_x1 : Array.update (mapArray trQM31 rng) (Std.Usize.wrapping_add 20#usize idx) (trQM31 q2) =
        ok (mapArray trQM31 rng1) := by
      rw [array_update_map, hrng1, mapRes_ok]
    have crng1 : ∀ j : Fin 33, PVQM31.CanonQM31 (rng1.val[j.val]'(by rw [rng1.property]; scalar_tac)) := by
      intro j; rw [erng1 j]; split_ifs; exact cq2; exact crng j
    have hidx1_val : (Std.Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
      usize_wrapping_add_val idx 1#usize (by scalar_tac)
    obtain ⟨out, hpa, hx1, cout⟩ := ih (Std.Usize.wrapping_add idx 1#usize) (by omega) rng1 crng1
    refine ⟨out, ?_, ?_, cout⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2
      rw [loop.eq_1]
      have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body
          o rng idx = ok (.cont (rng1, Std.Usize.wrapping_add idx 1#usize)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body
        have hiz : Array.index_usize o.xor12_z idx = ok q := array_index_usize_eq o.xor12_z idx (by scalar_tac)
        simp only [hlt, ↓reduceIte, hiz, hq1_pa, hq2_pa, hrng1, lift, bind_tc_eq, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hpa
    · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2
      rw [loop.eq_1]
      have hbody : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body
          (trOpenings o) (mapArray trQM31 rng) idx =
          ok (.cont (mapArray trQM31 rng1, Std.Usize.wrapping_add idx 1#usize)) := by
        unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop2.body
        have hiz : Array.index_usize (trOpenings o).xor12_z idx = ok (trQM31 q) := by
          simp only [trOpenings]; rw [array_index_usize_map, array_index_usize_eq o.xor12_z idx (by scalar_tac), mapRes_ok]
        simp only [hlt, ↓reduceIte, hiz, hq1_x1, hq2_x1, hrng1_x1, lift, bind_tc_eq, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hx1

private theorem pa_value_scale_loop_refines
    (orig : Slice ProverAspis.aspis_core.field.QM31)
    (factor : ProverAspis.aspis_core.field.QM31)
    (hfac : PVQM31.CanonQM31 factor)
    (horig : ∀ j : Fin orig.val.length, PVQM31.CanonQM31 orig.val[j.val]) :
    ∀ (k : Nat) (iter : core.slice.iter.IterMut ProverAspis.aspis_core.field.QM31)
      (back : core.slice.iter.IterMut ProverAspis.aspis_core.field.QM31 →
        core.slice.iter.IterMut ProverAspis.aspis_core.field.QM31)
      (hs : iter.slice = orig) (hk : iter.i + k = orig.val.length)
      (hback : ∀ im : core.slice.iter.IterMut ProverAspis.aspis_core.field.QM31,
        (him : im.slice.val.length = orig.val.length) →
        (∀ j : Fin orig.val.length, iter.i ≤ j.val →
          PVQM31.CanonQM31 (im.slice.val[j.val]'(by rw [him]; exact j.isLt)) ∧
          PVQM31.absQM31 (im.slice.val[j.val]'(by rw [him]; exact j.isLt)) =
            PVQM31.absQM31 factor * PVQM31.absQM31 orig.val[j.val]) →
        ∃ (hlen : (back im).slice.val.length = orig.val.length),
          ∀ j : Fin orig.val.length,
            PVQM31.CanonQM31 ((back im).slice.val[j.val]'(by rw [hlen]; exact j.isLt)) ∧
            PVQM31.absQM31 ((back im).slice.val[j.val]'(by rw [hlen]; exact j.isLt)) =
              PVQM31.absQM31 factor * PVQM31.absQM31 orig.val[j.val]),
      ∃ out outback,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3
          iter back factor = ok (out, outback) ∧
        ∃ (hlen : (outback out).slice.val.length = orig.val.length),
          ∀ j : Fin orig.val.length,
            PVQM31.CanonQM31 ((outback out).slice.val[j.val]'(by rw [hlen]; exact j.isLt)) ∧
            PVQM31.absQM31 ((outback out).slice.val[j.val]'(by rw [hlen]; exact j.isLt)) =
              PVQM31.absQM31 factor * PVQM31.absQM31 orig.val[j.val] := by
  intro k
  induction k with
  | zero =>
    intro iter back hs hk hback
    have hnot : ¬(iter.i < iter.slice.val.length) := by
      rw [hs]; omega
    obtain ⟨hlen, hspec⟩ := hback iter (by simp [hs]) (fun j hj => by omega)
    refine ⟨iter, back, ?_, hlen, hspec⟩
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3
    rw [loop.eq_1]
    simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3.body,
      core.slice.iter.IteratorIterMut.next, hnot]
  | succ k ih =>
    intro iter back hs hk hback
    have hlt : iter.i < iter.slice.val.length := by rw [hs]; omega
    have hilt : iter.i < orig.val.length := by omega
    have hcur_eq : iter.slice[iter.i]'(by rw [hs]; exact hilt) = orig.val[iter.i]'hilt := by
      cases hs; rfl
    obtain ⟨v, hv, cv, ev⟩ := pa_qm31_mul_refines factor (orig.val[iter.i]'hilt) hfac (horig ⟨iter.i, hilt⟩)
    let iter1 : core.slice.iter.IterMut ProverAspis.aspis_core.field.QM31 := { iter with i := iter.i + 1 }
    let next_back : core.slice.iter.IterMut ProverAspis.aspis_core.field.QM31 →
        Option ProverAspis.aspis_core.field.QM31 →
        core.slice.iter.IterMut ProverAspis.aspis_core.field.QM31 :=
      fun im x =>
        match x with
        | none => im
        | some a => { im with slice := im.slice.setAtNat iter.i a }
    have hback1 : ∀ im : core.slice.iter.IterMut ProverAspis.aspis_core.field.QM31,
        (him : im.slice.val.length = orig.val.length) →
        (∀ j : Fin orig.val.length, iter1.i ≤ j.val →
          PVQM31.CanonQM31 (im.slice.val[j.val]'(by rw [him]; exact j.isLt)) ∧
          PVQM31.absQM31 (im.slice.val[j.val]'(by rw [him]; exact j.isLt)) =
            PVQM31.absQM31 factor * PVQM31.absQM31 orig.val[j.val]) →
        ∃ (hlen : (back (next_back im (some v))).slice.val.length = orig.val.length),
          ∀ j : Fin orig.val.length,
            PVQM31.CanonQM31 ((back (next_back im (some v))).slice.val[j.val]'(by rw [hlen]; exact j.isLt)) ∧
            PVQM31.absQM31 ((back (next_back im (some v))).slice.val[j.val]'(by rw [hlen]; exact j.isLt)) =
              PVQM31.absQM31 factor * PVQM31.absQM31 orig.val[j.val] := by
      intro im himlen himspec
      have hnb_len : (next_back im (some v)).slice.val.length = orig.val.length := by
        simp [next_back, Slice.setAtNat, himlen]
      apply hback (next_back im (some v)) hnb_len
      intro j hj
      by_cases hjeq : j.val = iter.i
      · have hset : (next_back im (some v)).slice.val[j.val]'(by rw [hnb_len]; exact j.isLt) = v := by
          simp [next_back, Slice.setAtNat, hjeq, show iter.i < im.slice.val.length from by omega]
        rw [hset]
        refine ⟨cv, ?_⟩
        rw [ev]; congr 2; simp [hjeq]
      · have hset : (next_back im (some v)).slice.val[j.val]'(by rw [hnb_len]; exact j.isLt) =
            im.slice.val[j.val]'(by rw [himlen]; exact j.isLt) := by
          simp [next_back, Slice.setAtNat, Slice.from_val, List.getElem_set_ne (by omega : iter.i ≠ j.val)]
        rw [hset]
        exact himspec j (by dsimp [iter1]; omega)
    obtain ⟨out, outback, hout, hlen, hspec⟩ :=
      ih iter1 (fun im => back (next_back im (some v))) hs (by dsimp [iter1]; omega) hback1
    refine ⟨out, outback, ?_, hlen, hspec⟩
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3
    rw [loop.eq_1]
    have hlt_len : iter.i < iter.slice.len.val := by simp [Slice.len, Slice.length, hs]; omega
    have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3.body
        factor iter back = ok (.cont (iter1, fun im => back (next_back im (some v)))) := by
      unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes_loop3.body
      simp [core.slice.iter.IteratorIterMut.next, hlt, hlt_len, hcur_eq, hv, iter1, next_back]
    simp only [hbody, bind_ok]
    exact hout

private theorem pa_partial_range_loop_eq_x1
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (ho : CanonOpenings o) :
    ∀ (k : Nat) (s : Usize) (hk : s.val + k = 30)
      (res : Array ProverAspis.aspis_core.field.QM31 31#usize)
      (rec : ProverAspis.aspis_core.field.QM31),
      (∀ j : Fin 31, PVQM31.CanonQM31 (res.val[j.val]'(by rw [res.property]; scalar_tac))) →
      PVQM31.CanonQM31 rec →
      ∃ res_out rec_out,
        ProverAspis.aspis_statement.pool_v1.fee_conservation.partial_range_loop
          { start := s, «end» := 30#usize } o res rec = ok (o, res_out, rec_out) ∧
        AspisX1.aspis_statement.pool_v1.fee_conservation.partial_range_loop
          { start := s, «end» := 30#usize } (trOpenings o) (mapArray trQM31 res) (trQM31 rec) =
            ok (trOpenings o, mapArray trQM31 res_out, trQM31 rec_out) ∧
        (∀ j : Fin 31, PVQM31.CanonQM31 (res_out.val[j.val]'(by rw [res_out.property]; scalar_tac))) ∧
        PVQM31.CanonQM31 rec_out := by
  intro k; induction k with
  | zero =>
    intro s hk res rec cres crec
    have hnext := AspisRefine.usize_range_next_ge s 30#usize (by scalar_tac)
    refine ⟨res, rec, ?_, ?_, cres, crec⟩
    · unfold ProverAspis.aspis_statement.pool_v1.fee_conservation.partial_range_loop
      rw [loop.eq_1]
      simp [uncurry, ProverAspis.aspis_statement.pool_v1.fee_conservation.partial_range_loop.body, hnext]
    · unfold AspisX1.aspis_statement.pool_v1.fee_conservation.partial_range_loop
      rw [loop.eq_1]
      simp [uncurry, AspisX1.aspis_statement.pool_v1.fee_conservation.partial_range_loop.body, hnext]
  | succ k ih =>
    intro s hk res rec cres crec
    obtain ⟨t, et, hnext⟩ := AspisRefine.usize_range_next_lt s 30#usize (by scalar_tac)
    let rnext : core.ops.range.Range Usize := { start := t, «end» := 30#usize }
    have hval_ex : ∃ v : ProverAspis.aspis_core.field.QM31,
        (if s < 10#usize then do
            let i ← lift (Std.Usize.wrapping_add 3#usize s)
            let v1 ← Array.index_usize o.z i
            ok (o.z, o.succ_z, o.xor12_z, rnext, v1)
         else do
            let q ← if s < 24#usize then do
                let i ← lift (Std.Usize.wrapping_add 2#usize s)
                let i1 ← lift (Std.Usize.wrapping_sub i 10#usize)
                Array.index_usize o.succ_z i1
              else do
                let i ← lift (Std.Usize.wrapping_add 10#usize s)
                let i1 ← lift (Std.Usize.wrapping_sub i 24#usize)
                Array.index_usize o.xor12_z i1
            ok (o.z, o.succ_z, o.xor12_z, rnext, q)) =
          ok (o.z, o.succ_z, o.xor12_z, rnext, v) ∧
        (if s < 10#usize then do
            let i ← lift (Std.Usize.wrapping_add 3#usize s)
            let v1 ← Array.index_usize (trOpenings o).z i
            ok ((trOpenings o).z, (trOpenings o).succ_z, (trOpenings o).xor12_z, rnext, v1)
         else do
            let q ← if s < 24#usize then do
                let i ← lift (Std.Usize.wrapping_add 2#usize s)
                let i1 ← lift (Std.Usize.wrapping_sub i 10#usize)
                Array.index_usize (trOpenings o).succ_z i1
              else do
                let i ← lift (Std.Usize.wrapping_add 10#usize s)
                let i1 ← lift (Std.Usize.wrapping_sub i 24#usize)
                Array.index_usize (trOpenings o).xor12_z i1
            ok ((trOpenings o).z, (trOpenings o).succ_z, (trOpenings o).xor12_z, rnext, q)) =
          ok ((trOpenings o).z, (trOpenings o).succ_z, (trOpenings o).xor12_z, rnext, trQM31 v) ∧
        PVQM31.CanonQM31 v := by
      by_cases h10 : s < 10#usize
      · have h3s : (Std.Usize.wrapping_add 3#usize s).val = 3 + s.val :=
          usize_wrapping_add_val 3#usize s (by scalar_tac)
        have hlt16 : (Std.Usize.wrapping_add 3#usize s).val < 16 := by rw [h3s]; scalar_tac
        let v := o.z.val[(Std.Usize.wrapping_add 3#usize s).val]'(by rw [o.z.property]; scalar_tac)
        have hpa : Array.index_usize o.z (Std.Usize.wrapping_add 3#usize s) = ok v :=
          array_index_usize_eq o.z (Std.Usize.wrapping_add 3#usize s) (by scalar_tac)
        have hx1 : Array.index_usize (trOpenings o).z (Std.Usize.wrapping_add 3#usize s) = ok (trQM31 v) := by
          simp only [trOpenings]; rw [array_index_usize_map, hpa, mapRes_ok]
        refine ⟨v, ?_, ?_, ho.1 ⟨_, hlt16⟩⟩
        · simp only [h10, ↓reduceIte, lift, hpa, bind_ok]
        · simp only [h10, ↓reduceIte, lift, hx1, bind_ok]
      · by_cases h24 : s < 24#usize
        · have h2s : (Std.Usize.wrapping_add 2#usize s).val = 2 + s.val :=
            usize_wrapping_add_val 2#usize s (by scalar_tac)
          have hsub : (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 2#usize s) 10#usize).val = 2 + s.val - 10 := by
            rw [Usize.wrapping_sub_val_eq, h2s]
            have hge10 : 10 ≤ 2 + s.val := by scalar_tac
            have hlt16' : 2 + s.val - 10 < UScalar.size UScalarTy.Usize := usize_size_gt _ (by scalar_tac)
            have hsz := usize_size_gt 10 (by omega)
            have : (2 + s.val) + (UScalar.size UScalarTy.Usize - (10#usize).val) =
                UScalar.size UScalarTy.Usize + (2 + s.val - 10) := by scalar_tac
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt16']
          have hlt16 : (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 2#usize s) 10#usize).val < 16 := by
            rw [hsub]; scalar_tac
          let idx := Std.Usize.wrapping_sub (Std.Usize.wrapping_add 2#usize s) 10#usize
          let v := o.succ_z.val[idx.val]'(by rw [o.succ_z.property]; scalar_tac)
          have hpa : Array.index_usize o.succ_z (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 2#usize s) 10#usize) = ok v :=
            array_index_usize_eq o.succ_z idx (by scalar_tac)
          have hx1 : Array.index_usize (trOpenings o).succ_z (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 2#usize s) 10#usize) = ok (trQM31 v) := by
            simp only [trOpenings]; rw [array_index_usize_map, hpa, mapRes_ok]
          refine ⟨v, ?_, ?_, ho.2.1 ⟨_, hlt16⟩⟩
          · simp only [h10, h24, ↓reduceIte, lift, hpa, bind_ok]
          · simp only [h10, h24, ↓reduceIte, lift, hx1, bind_ok]
        · have h10s : (Std.Usize.wrapping_add 10#usize s).val = 10 + s.val :=
            usize_wrapping_add_val 10#usize s (by scalar_tac)
          have hsub : (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 10#usize s) 24#usize).val = 10 + s.val - 24 := by
            rw [Usize.wrapping_sub_val_eq, h10s]
            have hlt16' : 10 + s.val - 24 < UScalar.size UScalarTy.Usize := usize_size_gt _ (by scalar_tac)
            have hsz := usize_size_gt 24 (by omega)
            have : (10 + s.val) + (UScalar.size UScalarTy.Usize - (24#usize).val) =
                UScalar.size UScalarTy.Usize + (10 + s.val - 24) := by scalar_tac
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt16']
          have hlt16 : (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 10#usize s) 24#usize).val < 16 := by
            rw [hsub]; scalar_tac
          let idx := Std.Usize.wrapping_sub (Std.Usize.wrapping_add 10#usize s) 24#usize
          let v := o.xor12_z.val[idx.val]'(by rw [o.xor12_z.property]; scalar_tac)
          have hpa : Array.index_usize o.xor12_z (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 10#usize s) 24#usize) = ok v :=
            array_index_usize_eq o.xor12_z idx (by scalar_tac)
          have hx1 : Array.index_usize (trOpenings o).xor12_z (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 10#usize s) 24#usize) = ok (trQM31 v) := by
            simp only [trOpenings]; rw [array_index_usize_map, hpa, mapRes_ok]
          refine ⟨v, ?_, ?_, ho.2.2 ⟨_, hlt16⟩⟩
          · simp only [h10, h24, ↓reduceIte, lift, hpa, bind_ok]
          · simp only [h10, h24, ↓reduceIte, lift, hx1, bind_ok]
    obtain ⟨v, hv_pa, hv_x1, cv⟩ := hval_ex
    obtain ⟨q, hq_pa, hq_x1, cq⟩ := pa_qm31_square_eq_x1 v cv
    obtain ⟨q1, hq1_pa, cq1, _⟩ := pa_qm31_sub_refines q v cq cv
    have hq1_x1 : AspisX1.aspis_core.field.QM31.sub (trQM31 q) (trQM31 v) = ok (trQM31 q1) := by
      rw [pa_qm31_sub_eq_x1, hq1_pa, mapRes_ok]
    obtain ⟨res1, hres1, eres1⟩ := array_update_eq res s q1 (by scalar_tac)
    have hres1_x1 : Array.update (mapArray trQM31 res) s (trQM31 q1) = ok (mapArray trQM31 res1) := by
      rw [array_update_map, hres1, mapRes_ok]
    let sh := Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 s)
    have csh : PVQM31.CanonM31 sh := by
      have hcast : (UScalar.cast .U32 s : U32).val = s.val := by scalar_tac
      have hslt : s.val < 30 := by omega
      have hsh_val : sh.val = 2 ^ s.val := by
        simpa [sh, hcast] using AspisRefine.Semantic.shl1_val (UScalar.cast .U32 s) (by rw [hcast]; exact hslt)
      change sh.val < 2147483647
      rw [hsh_val]
      exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hslt) (by decide)
    obtain ⟨q2, hq2_pa, cq2, _⟩ := pa_qm31_mul_m31_refines v sh cv csh
    have hq2_x1 : AspisX1.aspis_core.field.QM31.mul_m31 (trQM31 v) sh = ok (trQM31 q2) := by
      rw [pa_qm31_mul_m31_eq_x1, hq2_pa, mapRes_ok]
    obtain ⟨rec1, hrec1_pa, crec1, _⟩ := pa_qm31_add_refines rec q2 crec cq2
    have hrec1_x1 : AspisX1.aspis_core.field.QM31.add (trQM31 rec) (trQM31 q2) = ok (trQM31 rec1) := by
      rw [pa_qm31_add_eq_x1, hrec1_pa, mapRes_ok]
    have cres1 : ∀ j : Fin 31, PVQM31.CanonQM31 (res1.val[j.val]'(by rw [res1.property]; scalar_tac)) := by
      intro j; rw [eres1 j]; split_ifs; exact cq1; exact cres j
    obtain ⟨res_out, rec_out, hpa, hx1, cres_out, crec_out⟩ := ih t (by omega) res1 rec1 cres1 crec1
    refine ⟨res_out, rec_out, ?_, ?_, cres_out, crec_out⟩
    · unfold ProverAspis.aspis_statement.pool_v1.fee_conservation.partial_range_loop
      rw [loop.eq_1]
      have hbody : ProverAspis.aspis_statement.pool_v1.fee_conservation.partial_range_loop.body
          { start := s, «end» := 30#usize } o res rec =
          ok (.cont ({ start := t, «end» := 30#usize }, o, res1, rec1)) := by
        unfold ProverAspis.aspis_statement.pool_v1.fee_conservation.partial_range_loop.body
        rw [hnext]
        simp only [lift, bind_ok]
        show (Aeneas.Std.bind (if s < 10#usize then
            do let value1 ← Array.index_usize o.z (Std.Usize.wrapping_add 3#usize s); ok (o.z, o.succ_z, o.xor12_z, rnext, value1)
          else
            do let value1 ← (if s < 24#usize then
                Array.index_usize o.succ_z (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 2#usize s) 10#usize)
              else
                Array.index_usize o.xor12_z (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 10#usize s) 24#usize))
               ok (o.z, o.succ_z, o.xor12_z, rnext, value1))
          (fun p => do
            let (a, a1, a2, iter2, value) := p
            let q ← ProverAspis.aspis_core.field.QM31.square value
            let q1 ← ProverAspis.aspis_core.field.QM31.sub q value
            let a3 ← Array.update res s q1
            let q2 ← ProverAspis.aspis_core.field.QM31.mul_m31 value (Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 s))
            let reconstructed1 ← ProverAspis.aspis_core.field.QM31.add rec q2
            ok (ControlFlow.cont (iter2, ({ z := a, succ_z := a1, xor12_z := a2 } : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings), a3, reconstructed1)))) =
          ok (ControlFlow.cont (rnext, o, res1, rec1))
        simp only [lift, bind_ok] at hv_pa
        rw [hv_pa, bind_ok]
        dsimp only [sh] at hq2_pa
        simp [hq_pa, hq1_pa, hres1, hq2_pa, hrec1_pa]
      simp only [hbody, bind_ok]; exact hpa
    · unfold AspisX1.aspis_statement.pool_v1.fee_conservation.partial_range_loop
      rw [loop.eq_1]
      have hbody : AspisX1.aspis_statement.pool_v1.fee_conservation.partial_range_loop.body
          { start := s, «end» := 30#usize } (trOpenings o) (mapArray trQM31 res) (trQM31 rec) =
          ok (.cont ({ start := t, «end» := 30#usize }, trOpenings o, mapArray trQM31 res1, trQM31 rec1)) := by
        unfold AspisX1.aspis_statement.pool_v1.fee_conservation.partial_range_loop.body
        rw [hnext]
        simp only [lift, bind_ok]
        show (Aeneas.Std.bind (if s < 10#usize then
            do let value1 ← Array.index_usize (trOpenings o).z (Std.Usize.wrapping_add 3#usize s)
               ok ((trOpenings o).z, (trOpenings o).succ_z, (trOpenings o).xor12_z, rnext, value1)
          else
            do let value1 ← (if s < 24#usize then
                Array.index_usize (trOpenings o).succ_z (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 2#usize s) 10#usize)
              else
                Array.index_usize (trOpenings o).xor12_z (Std.Usize.wrapping_sub (Std.Usize.wrapping_add 10#usize s) 24#usize))
               ok ((trOpenings o).z, (trOpenings o).succ_z, (trOpenings o).xor12_z, rnext, value1))
          (fun p => do
            let (a, a1, a2, iter2, value) := p
            let q ← AspisX1.aspis_core.field.QM31.square value
            let q1 ← AspisX1.aspis_core.field.QM31.sub q value
            let a3 ← Array.update (mapArray trQM31 res) s q1
            let q2 ← AspisX1.aspis_core.field.QM31.mul_m31 value (Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 s))
            let reconstructed1 ← AspisX1.aspis_core.field.QM31.add (trQM31 rec) q2
            ok (ControlFlow.cont (iter2, ({ z := a, succ_z := a1, xor12_z := a2 } : AspisX1.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings), a3, reconstructed1)))) =
          ok (ControlFlow.cont (rnext, trOpenings o, mapArray trQM31 res1, trQM31 rec1))
        simp only [lift, bind_ok] at hv_x1
        rw [hv_x1, bind_ok]
        dsimp only [sh] at hq2_x1
        simp [hq_x1, hq1_x1, hres1_x1, hq2_x1, hrec1_x1]
      simp only [hbody, bind_ok]; exact hx1

private theorem pa_partial_range_refines
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (ho : CanonOpenings o) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 31#usize,
      ProverAspis.aspis_statement.pool_v1.fee_conservation.partial_range o = ok out ∧
      (∀ j : Fin 31, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac))) ∧
      List.ofFn (fun j : Fin 31 => PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac))) =
        AspisRefine.Semantic.feePartialRange (AspisRefine.Semantic.semanticOpenings (trOpenings o)) := by
  have cz31 : ∀ j : Fin 31, PVQM31.CanonQM31
      ((Array.repeat 31#usize ProverAspis.aspis_core.field.QM31.ZERO).val[j.val]'(by
        rw [(Array.repeat 31#usize ProverAspis.aspis_core.field.QM31.ZERO).property]; scalar_tac)) := by
    intro j; simp only [Array.repeat, Array.from_val, List.getElem_replicate]; exact canon_qm31_zero
  obtain ⟨res1, rec1, hpa_l, hx1_l, cres1, crec1⟩ :=
    pa_partial_range_loop_eq_x1 o ho 30 0#usize rfl
      (Array.repeat 31#usize ProverAspis.aspis_core.field.QM31.ZERO)
      ProverAspis.aspis_core.field.QM31.ZERO cz31 canon_qm31_zero
  obtain ⟨q1, hq1_pa, cq1, _⟩ := pa_qm31_sub_refines
    (o.z.val[2]'(by rw [o.z.property]; scalar_tac)) rec1 (ho.1 2) crec1
  have hq1_x1 : AspisX1.aspis_core.field.QM31.sub
      (trQM31 (o.z.val[2]'(by rw [o.z.property]; scalar_tac))) (trQM31 rec1) = ok (trQM31 q1) := by
    rw [pa_qm31_sub_eq_x1, hq1_pa, mapRes_ok]
  obtain ⟨out, hout, eout⟩ := array_update_eq res1 30#usize q1 (by scalar_tac)
  have hout_x1 : Array.update (mapArray trQM31 res1) 30#usize (trQM31 q1) = ok (mapArray trQM31 out) := by
    rw [array_update_map, hout, mapRes_ok]
  have cout : ∀ j : Fin 31, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac)) := by
    intro j; rw [eout j]; split_ifs; exact cq1; exact cres1 j
  have hpa_full : ProverAspis.aspis_statement.pool_v1.fee_conservation.partial_range o = ok out := by
    unfold ProverAspis.aspis_statement.pool_v1.fee_conservation.partial_range
    have hiz2 : Array.index_usize o.z 2#usize = ok (o.z.val[2]'(by rw [o.z.property]; scalar_tac)) :=
      array_index_usize_eq o.z 2#usize (by scalar_tac)
    simp [hpa_l, hiz2, hq1_pa, hout]
  have hx1_full : AspisX1.aspis_statement.pool_v1.fee_conservation.partial_range (trOpenings o) =
      ok (mapArray trQM31 out) := by
    unfold AspisX1.aspis_statement.pool_v1.fee_conservation.partial_range
    rw [mapArray_repeat, trQM31_zero_l] at hx1_l
    have hiz2 : Array.index_usize (trOpenings o).z 2#usize =
        ok (trQM31 (o.z.val[2]'(by rw [o.z.property]; scalar_tac))) := by
      simp only [trOpenings]
      have h2 : Array.index_usize o.z 2#usize = ok (o.z.val[2]'(by rw [o.z.property]; scalar_tac)) :=
        array_index_usize_eq o.z 2#usize (by scalar_tac)
      rw [array_index_usize_map, h2, mapRes_ok]
    simp [hx1_l, hiz2, hq1_x1, hout_x1]
  obtain ⟨out_x1, hpr_x1, _, epr_x1⟩ := AspisRefine.Semantic.partial_range_refines (trOpenings o)
    (fun j => by simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.1 j))
    (fun j => by simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.2.1 j))
    (fun j => by simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.2.2 j))
  have heq_x1 : mapArray trQM31 out = out_x1 := ok_inj_l (hx1_full.symm.trans hpr_x1)
  refine ⟨out, hpa_full, cout, ?_⟩
  change _ = AspisRefine.Semantic.feePartialRange (AspisRefine.Semantic.semOpen (trOpenings o))
  rw [← epr_x1, ← heq_x1]
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_ofFn, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map, absQM31_tr]

private theorem packedWindow_map_mul (w : QM31Exact) (xs : List QM31Exact) (start g : Nat) :
    AspisRefine.Semantic.packedWindow (xs.map (w * ·)) start g =
      w * AspisRefine.Semantic.packedWindow xs start g := by
  unfold AspisRefine.Semantic.packedWindow R0P.poseidonPackingFormula
  have hterm : ∀ k : Fin 4,
      (if start ≤ 4 * g + k.val then ((xs.map (w * ·))[4 * g + k.val - start]?).getD 0 else 0) =
      w * (if start ≤ 4 * g + k.val then (xs[4 * g + k.val - start]?).getD 0 else 0) := by
    intro k
    split_ifs with h
    · rw [List.getElem?_map]
      cases xs[4 * g + k.val - start]? with
      | none => simp
      | some x => simp
    · simp
  simp only [hterm]
  ring

theorem pa_add_value_lanes_refines
    (fee_amount : U32) (hfee : PVQM31.CanonM31 fee_amount)
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (packed : Array ProverAspis.aspis_core.field.QM31 24#usize)
    (ho : CanonOpenings o) (hs : CanonSelectors s)
    (hpack : ∀ j : Fin 24, PVQM31.CanonQM31 (packed.val[j.val]'(by rw [packed.property]; scalar_tac))) :
    let row := R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s))
    let weight := ((0 + row 1008) + row 1010) + row 1012
    let model := AspisRefine.Semantic.semanticOpenings (trOpenings o)
    ∃ out : Array ProverAspis.aspis_core.field.QM31 24#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes
        fee_amount packed o s = ok out ∧
      (∀ j : Fin 24, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac))) ∧
      (∀ j : Fin 24,
        PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; scalar_tac)) =
          ((PVQM31.absQM31 (packed.val[j.val]'(by rw [packed.property]; scalar_tac)) +
            weight * AspisRefine.Semantic.packedWindow (R0P.valueRange model) 49 j.val) +
           row 1014 * AspisRefine.Semantic.packedWindow (AspisRefine.Semantic.feePartialRange model) 49 j.val) +
          AspisRefine.Semantic.packedWindow
            [row 1014 * ((model.z 0 - model.z 1) - model.z 2),
             row 1014 * ((model.succ 0 - model.succ 1) - (fee_amount.val : QM31Exact))] 82 j.val) := by
  dsimp only
  have hvb : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK = 63#usize := by
    simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK]
  have hm1008 : (Std.Usize.wrapping_mul 16#usize 63#usize).val = 1008 :=
    usize_wrapping_mul_val 16#usize 63#usize (by scalar_tac)
  have hm1008_eq : Std.Usize.wrapping_mul 16#usize 63#usize = 1008#usize :=
    UScalar.eq_of_val_eq (by rw [hm1008]; scalar_tac)
  have h1010 : Std.Usize.wrapping_add (Std.Usize.wrapping_mul 16#usize 63#usize) 2#usize = 1010#usize :=
    UScalar.eq_of_val_eq (by rw [usize_wrapping_add_val _ _ (by rw [hm1008]; scalar_tac), hm1008]; scalar_tac)
  have h1012 : Std.Usize.wrapping_add (Std.Usize.wrapping_mul 16#usize 63#usize) 4#usize = 1012#usize :=
    UScalar.eq_of_val_eq (by rw [usize_wrapping_add_val _ _ (by rw [hm1008]; scalar_tac), hm1008]; scalar_tac)
  have h1014 : Std.Usize.wrapping_add (Std.Usize.wrapping_mul 16#usize 63#usize) 6#usize = 1014#usize :=
    UScalar.eq_of_val_eq (by rw [usize_wrapping_add_val _ _ (by rw [hm1008]; scalar_tac), hm1008]; scalar_tac)
  obtain ⟨r0, hr0, cr0, er0⟩ := pa_selectors_row_refines s hs 1008#usize (by scalar_tac)
  obtain ⟨r1, hr1, cr1, er1⟩ := pa_selectors_row_refines s hs 1010#usize (by scalar_tac)
  obtain ⟨r2, hr2, cr2, er2⟩ := pa_selectors_row_refines s hs 1012#usize (by scalar_tac)
  let vsels : Array ProverAspis.aspis_core.field.QM31 3#usize := Array.make 3#usize [r0, r1, r2]
  obtain ⟨qa, hqa, cqa, eqa⟩ := pa_qm31_add_refines ProverAspis.aspis_core.field.QM31.ZERO r0 canon_qm31_zero cr0
  obtain ⟨qb, hqb, cqb, eqb⟩ := pa_qm31_add_refines qa r1 cqa cr1
  obtain ⟨rsel, hrsel, crsel, ersel⟩ := pa_qm31_add_refines qb r2 cqb cr2
  have cz33 : ∀ j : Fin 33, PVQM31.CanonQM31
      ((Array.repeat 33#usize ProverAspis.aspis_core.field.QM31.ZERO).val[j.val]'(by
        rw [(Array.repeat 33#usize ProverAspis.aspis_core.field.QM31.ZERO).property]; scalar_tac)) := by
    intro j; simp only [Array.repeat, Array.from_val, List.getElem_replicate]; exact canon_qm31_zero
  obtain ⟨rng1, hrng1_pa, hrng1_x1, crng1⟩ :=
    pa_add_value_loop0_eq_x1 o ho 10 0#usize rfl (Array.repeat 33#usize ProverAspis.aspis_core.field.QM31.ZERO) cz33
  obtain ⟨rng2, hrng2_pa, hrng2_x1, crng2⟩ := pa_add_value_loop1_eq_x1 o ho 10 0#usize rfl rng1 crng1
  obtain ⟨rng3, hrng3_pa, hrng3_x1, crng3⟩ := pa_add_value_loop2_eq_x1 o ho 10 0#usize rfl rng2 crng2
  obtain ⟨out_x1, hvr_x1, cvr_x1, evr_x1⟩ :=
    AspisRefine.Semantic.value_range_refines (trOpenings o)
      (fun j => by simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.1 j))
      (fun j => by simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.2.1 j))
      (fun j => by simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.2.2 j))
  have hrep33 : mapArray trQM31 (Array.repeat 33#usize ProverAspis.aspis_core.field.QM31.ZERO) =
      Array.repeat 33#usize AspisX1.aspis_core.field.QM31.ZERO := by
    rw [mapArray_repeat, trQM31_zero_l]
  rw [hrep33] at hrng1_x1
  obtain ⟨qz_x1, hqz_x1, cqz_x1, _⟩ := AspisRefine.Semantic.reconstruct10_refines (trOpenings o).z
    (fun j => by simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.1 j))
  obtain ⟨qu_x1, hqu_x1, cqu_x1, _⟩ := AspisRefine.Semantic.reconstruct10_refines (trOpenings o).succ_z
    (fun j => by simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.2.1 j))
  obtain ⟨qv_x1, hqv_x1, cqv_x1, _⟩ := AspisRefine.Semantic.reconstruct10_refines (trOpenings o).xor12_z
    (fun j => by simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.2.2 j))
  have unrec : ∀ (a : Array ProverAspis.aspis_core.field.QM31 16#usize) (y : AspisX1.aspis_core.field.QM31),
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10 (mapArray trQM31 a) = ok y →
      AspisRefine.CanonQM31 y →
      ∃ y_pa, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10 a = ok y_pa ∧
        trQM31 y_pa = y ∧ PVQM31.CanonQM31 y_pa := by
    intro a y hy cy
    unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop at hy
    have hi9_pa : Array.index_usize a 9#usize = ok (a.val[9]'(by rw [a.property]; scalar_tac)) :=
      array_index_usize_eq a 9#usize (by scalar_tac)
    have hi9_x1 : Array.index_usize (mapArray trQM31 a) 9#usize =
        ok (trQM31 (a.val[9]'(by rw [a.property]; scalar_tac))) := by
      rw [array_index_usize_map, hi9_pa, mapRes_ok]
    simp only [hi9_x1, bind_ok] at hy
    obtain ⟨y_pa, hpa, heq⟩ := loop_map_st_ok_rev
      (fun p : ProverAspis.aspis_core.field.QM31 × Usize => (trQM31 p.1, p.2))
      trQM31
      (fun (acc, idx) => ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body a acc idx)
      (fun (acc, idx) => AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body (mapArray trQM31 a) acc idx)
      (fun ⟨acc, idx⟩ cf2 h2 => by
        change AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body (mapArray trQM31 a) (trQM31 acc) idx = ok cf2 at h2
        rw [pa_reconstruct_10_step_eq] at h2
        cases h1 : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop.body a acc idx with
        | vis e k => rw [h1] at h2; simp [mapRes] at h2
        | div => rw [h1] at h2; simp [mapRes] at h2
        | ret cf1 => rw [h1, mapRes_ok] at h2; exact ⟨cf1, h1, ok_inj_l h2⟩)
      (a.val[9]'(by rw [a.property]; scalar_tac), 9#usize) y hy
    refine ⟨y_pa, ?_, heq, (canonQM31_iff _).mpr (by rw [heq]; exact cy)⟩
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.reconstruct_10_loop
    simp only [hi9_pa, bind_ok]
    exact hpa
  obtain ⟨q5, hq5, eq5_tr, cq5⟩ := unrec o.z qz_x1 hqz_x1 cqz_x1
  obtain ⟨q6, hq6, eq6_tr, cq6⟩ := unrec o.succ_z qu_x1 hqu_x1 cqu_x1
  obtain ⟨q9, hq9, eq9_tr, cq9⟩ := unrec o.xor12_z qv_x1 hqv_x1 cqv_x1
  have hsh10 : Std.U32.wrapping_shl 1#u32 10#u32 = 1024#u32 := by decide
  have hsh20 : Std.U32.wrapping_shl 1#u32 20#u32 = 1048576#u32 := by decide
  have c1024 : PVQM31.CanonM31 1024#u32 := by simp [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
  have c1048576 : PVQM31.CanonM31 1048576#u32 := by simp [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
  obtain ⟨q7, hq7, cq7, _⟩ := pa_qm31_mul_m31_refines q6 1024#u32 cq6 c1024
  obtain ⟨q8, hq8, cq8, _⟩ := pa_qm31_add_refines q5 q7 cq5 cq7
  obtain ⟨q10, hq10, cq10, _⟩ := pa_qm31_mul_m31_refines q9 1048576#u32 cq9 c1048576
  obtain ⟨rec, hrec, crec, _⟩ := pa_qm31_add_refines q8 q10 cq8 cq10
  obtain ⟨q12, hq12, cq12, _⟩ := pa_qm31_sub_refines
    (o.z.val[10]'(by rw [o.z.property]; scalar_tac)) rec (ho.1 10) crec
  obtain ⟨rng4, hrng4, erng4⟩ := array_update_eq rng3 30#usize q12 (by scalar_tac)
  obtain ⟨rng5, hrng5, erng5⟩ := array_update_eq rng4 31#usize
    (o.succ_z.val[10]'(by rw [o.succ_z.property]; scalar_tac)) (by scalar_tac)
  obtain ⟨rng6, hrng6, erng6⟩ := array_update_eq rng5 32#usize
    (o.xor12_z.val[10]'(by rw [o.xor12_z.property]; scalar_tac)) (by scalar_tac)
  have crng6 : ∀ j : Fin 33, PVQM31.CanonQM31 (rng6.val[j.val]'(by rw [rng6.property]; scalar_tac)) := by
    intro j; rw [erng6 j]; split_ifs
    · exact ho.2.2 10
    · rw [erng5 j]; split_ifs
      · exact ho.2.1 10
      · rw [erng4 j]; split_ifs
        · exact cq12
        · exact crng3 j
  have hrng6_eq_x1 : mapArray trQM31 rng6 = out_x1 := by
    have hx1_eval : AspisRefine.Semantic.valueRangeSource (trOpenings o) = ok (trOpenings o, mapArray trQM31 rng6) := by
      unfold AspisRefine.Semantic.valueRangeSource
      have h7x : AspisX1.aspis_core.field.QM31.mul_m31 qu_x1 1024#u32 = ok (trQM31 q7) := by
        rw [← eq6_tr, pa_qm31_mul_m31_eq_x1, hq7, mapRes_ok]
      have h8x : AspisX1.aspis_core.field.QM31.add qz_x1 (trQM31 q7) = ok (trQM31 q8) := by
        rw [← eq5_tr, pa_qm31_add_eq_x1, hq8, mapRes_ok]
      have h10x : AspisX1.aspis_core.field.QM31.mul_m31 qv_x1 1048576#u32 = ok (trQM31 q10) := by
        rw [← eq9_tr, pa_qm31_mul_m31_eq_x1, hq10, mapRes_ok]
      have hrecx : AspisX1.aspis_core.field.QM31.add (trQM31 q8) (trQM31 q10) = ok (trQM31 rec) := by
        rw [pa_qm31_add_eq_x1, hrec, mapRes_ok]
      have hiz10 : Array.index_usize (trOpenings o).z 10#usize = ok (trQM31 (o.z.val[10]'(by rw [o.z.property]; scalar_tac))) := by
        simp only [trOpenings]
        have h10 : Array.index_usize o.z 10#usize = ok (o.z.val[10]'(by rw [o.z.property]; scalar_tac)) :=
          array_index_usize_eq o.z 10#usize (by scalar_tac)
        rw [array_index_usize_map, h10, mapRes_ok]
      have his10 : Array.index_usize (trOpenings o).succ_z 10#usize = ok (trQM31 (o.succ_z.val[10]'(by rw [o.succ_z.property]; scalar_tac))) := by
        simp only [trOpenings]
        have h10 : Array.index_usize o.succ_z 10#usize = ok (o.succ_z.val[10]'(by rw [o.succ_z.property]; scalar_tac)) :=
          array_index_usize_eq o.succ_z 10#usize (by scalar_tac)
        rw [array_index_usize_map, h10, mapRes_ok]
      have hix10 : Array.index_usize (trOpenings o).xor12_z 10#usize = ok (trQM31 (o.xor12_z.val[10]'(by rw [o.xor12_z.property]; scalar_tac))) := by
        simp only [trOpenings]
        have h10 : Array.index_usize o.xor12_z 10#usize = ok (o.xor12_z.val[10]'(by rw [o.xor12_z.property]; scalar_tac)) :=
          array_index_usize_eq o.xor12_z 10#usize (by scalar_tac)
        rw [array_index_usize_map, h10, mapRes_ok]
      have h12x : AspisX1.aspis_core.field.QM31.sub (trQM31 (o.z.val[10]'(by rw [o.z.property]; scalar_tac))) (trQM31 rec) = ok (trQM31 q12) := by
        rw [pa_qm31_sub_eq_x1, hq12, mapRes_ok]
      have hu4 : Array.update (mapArray trQM31 rng3) 30#usize (trQM31 q12) = ok (mapArray trQM31 rng4) := by
        rw [array_update_map, hrng4, mapRes_ok]
      have hu5 : Array.update (mapArray trQM31 rng4) 31#usize (trQM31 (o.succ_z.val[10]'(by rw [o.succ_z.property]; scalar_tac))) = ok (mapArray trQM31 rng5) := by
        rw [array_update_map, hrng5, mapRes_ok]
      have hu6 : Array.update (mapArray trQM31 rng5) 32#usize (trQM31 (o.xor12_z.val[10]'(by rw [o.xor12_z.property]; scalar_tac))) = ok (mapArray trQM31 rng6) := by
        rw [array_update_map, hrng6, mapRes_ok]
      simp [hrng1_x1, hrng2_x1, hrng3_x1, hqz_x1, hqu_x1, hsh10, h7x, h8x, hqv_x1, hsh20,
        h10x, hrecx, hiz10, h12x, hu4, his10, hu5, hix10, hu6, lift]
    exact congrArg Prod.snd (ok_inj_l (hx1_eval.symm.trans hvr_x1))
  let origSlice := Array.to_slice rng6
  have horig_c : ∀ j : Fin origSlice.val.length, PVQM31.CanonQM31 origSlice.val[j.val] := by
    intro j
    have hj : j.val < 33 := by simpa [origSlice, Array.to_slice, Slice.from_val, rng6.property] using j.isLt
    simpa [origSlice, Array.to_slice, Slice.from_val] using crng6 ⟨j.val, hj⟩
  obtain ⟨im_out, back_out, hloop3, hlen3, hspec3⟩ :=
    pa_value_scale_loop_refines origSlice rsel crsel horig_c origSlice.val.length
      { slice := origSlice, i := 0 } id rfl (by simp) (fun im h1 h2 => ⟨h1, fun j => h2 j (Nat.zero_le _)⟩)
  let rng7 : Array ProverAspis.aspis_core.field.QM31 33#usize :=
    Array.from_slice rng6 (back_out im_out).slice
  have hrng7_val : rng7.val = (back_out im_out).slice.val := by
    simp [rng7, Array.from_slice, show (back_out im_out).slice.val.length = (33#usize).val from by
      simpa [origSlice, Array.to_slice, Slice.from_val, rng6.property] using hlen3]
  have crng7 : ∀ j : Fin 33, PVQM31.CanonQM31 (rng7.val[j.val]'(by rw [rng7.property]; scalar_tac)) := by
    intro j
    have hj : j.val < origSlice.val.length := by simpa [origSlice, Array.to_slice, Slice.from_val, rng6.property] using j.isLt
    have := (hspec3 ⟨j.val, hj⟩).1
    simpa [hrng7_val] using this
  have erng7 : (List.ofFn fun j : Fin (33#usize).val => PVQM31.absQM31 (rng7.val[j.val]'(by rw [rng7.property]; exact j.isLt))) =
      (R0P.valueRange (AspisRefine.Semantic.semanticOpenings (trOpenings o))).map (PVQM31.absQM31 rsel * ·) := by
    have hl_rng6 : (List.ofFn fun j : Fin (33#usize).val => PVQM31.absQM31 (rng6.val[j.val]'(by rw [rng6.property]; exact j.isLt))) =
        R0P.valueRange (AspisRefine.Semantic.semanticOpenings (trOpenings o)) := by
      rw [← hrng6_eq_x1] at evr_x1
      change _ = R0P.valueRange {
        z := fun j => AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt (trOpenings o).z j),
        succ := fun j => AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt (trOpenings o).succ_z j),
        xor12 := fun j => AspisRefine.absQM31 (AspisRefine.Semantic.arrayAt (trOpenings o).xor12_z j) }
      rw [← evr_x1]
      apply List.ext_getElem (by simp)
      intro n h1 h2
      simp only [List.getElem_ofFn, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map, absQM31_tr]
    rw [← hl_rng6, List.map_ofFn]
    congr 1; funext j
    have hj : j.val < origSlice.val.length := by simpa [origSlice, Array.to_slice, Slice.from_val, rng6.property] using j.isLt
    have := (hspec3 ⟨j.val, hj⟩).2
    simpa [hrng7_val, origSlice, Array.to_slice, Slice.from_val] using this
  obtain ⟨pk1, hpk1, cpk1, epk1⟩ :=
    pa_add_preweighted_refines rng7 packed 49#usize (by scalar_tac) (by scalar_tac) crng7 hpack
  obtain ⟨cons, hcons, ccons, econs⟩ := pa_selectors_row_refines s hs 1014#usize (by scalar_tac)
  obtain ⟨part, hpart, cpart, epart⟩ := pa_partial_range_refines o ho
  have hpart_elem : ∀ j : Fin (31#usize : Usize).val,
      ∃ y : ProverAspis.aspis_core.field.QM31,
        ProverAspis.aspis_core.field.QM31.mul cons (part.val[j.val]'(by rw [part.property]; exact j.isLt)) = ok y ∧
        PVQM31.CanonQM31 y ∧
        PVQM31.absQM31 y = PVQM31.absQM31 cons * PVQM31.absQM31 (part.val[j.val]'(by rw [part.property]; exact j.isLt)) :=
    fun j => pa_qm31_mul_refines cons _ ccons (cpart ⟨j.val, by scalar_tac⟩)
  choose part_fn hpart_mul cpart_fn epart_fn using hpart_elem
  obtain ⟨part1, hpart1, hpart1_get⟩ := pa_from_fn_eval 31#usize
    ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (cons, part) part_fn (fun i => by
      have hbi : (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac) : Usize).val = i.val := UScalar.ofNatCore_val_eq _
      have ha_idx : Array.index_usize part (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) =
          ok (part.val[i.val]'(by rw [part.property]; exact i.isLt)) := by
        simpa only [hbi] using array_index_usize_eq part (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac)) (by rw [hbi]; exact i.isLt)
      change (do
        let q1 ← part.index_usize (UScalar.ofNatCore i.val (by have := i.isLt; scalar_tac))
        let q2 ← cons.mul q1
        ok (q2, cons, part)) = ok (part_fn i, cons, part)
      rw [ha_idx, bind_ok, hpart_mul i, bind_ok])
  have cpart1 : ∀ j : Fin 31, PVQM31.CanonQM31 (part1.val[j.val]'(by rw [part1.property]; scalar_tac)) := by
    intro j
    rw [hpart1_get ⟨j.val, by scalar_tac⟩]
    exact cpart_fn ⟨j.val, by scalar_tac⟩
  have epart1 : (List.ofFn fun j : Fin (31#usize).val => PVQM31.absQM31 (part1.val[j.val]'(by rw [part1.property]; exact j.isLt))) =
      (AspisRefine.Semantic.feePartialRange (AspisRefine.Semantic.semanticOpenings (trOpenings o))).map (PVQM31.absQM31 cons * ·) := by
    rw [← epart, List.map_ofFn]
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp only [List.getElem_ofFn, Function.comp_apply]
    rw [hpart1_get ⟨n, by simp at h1; exact h1⟩]
    exact epart_fn ⟨n, by simp at h1; exact h1⟩
  obtain ⟨pk2, hpk2, cpk2, epk2⟩ :=
    pa_add_preweighted_refines part1 pk1 49#usize (by scalar_tac) (by scalar_tac) cpart1 cpk1
  obtain ⟨q17, hq17, cq17, eq17⟩ := pa_qm31_sub_refines (o.z.val[0]'(by rw [o.z.property]; scalar_tac))
    (o.z.val[1]'(by rw [o.z.property]; scalar_tac)) (ho.1 0) (ho.1 1)
  obtain ⟨q19, hq19, cq19, eq19⟩ := pa_qm31_sub_refines q17
    (o.z.val[2]'(by rw [o.z.property]; scalar_tac)) cq17 (ho.1 2)
  obtain ⟨q20, hq20, cq20, eq20⟩ := pa_qm31_mul_refines cons q19 ccons cq19
  obtain ⟨q23, hq23, cq23, eq23⟩ := pa_qm31_sub_refines (o.succ_z.val[0]'(by rw [o.succ_z.property]; scalar_tac))
    (o.succ_z.val[1]'(by rw [o.succ_z.property]; scalar_tac)) (ho.2.1 0) (ho.2.1 1)
  obtain ⟨q24, hq24, cq24, eq24⟩ := pa_sem_lift_m31_refines fee_amount hfee
  obtain ⟨q25, hq25, cq25, eq25⟩ := pa_qm31_sub_refines q23 q24 cq23 cq24
  obtain ⟨q26, hq26, cq26, eq26⟩ := pa_qm31_mul_refines cons q25 ccons cq25
  let pairs := Array.make 2#usize [q20, q26]
  have cpairs : ∀ j : Fin 2, PVQM31.CanonQM31 (pairs.val[j.val]'(by rw [pairs.property]; scalar_tac)) := by
    intro j; fin_cases j <;> simp [pairs, Array.make, Array.from_val, cq20, cq26]
  obtain ⟨out, hout, cout, eout⟩ :=
    pa_add_preweighted_refines pairs pk2 82#usize (by scalar_tac) (by scalar_tac) cpairs cpk2
  refine ⟨out, ?_, cout, ?_⟩
  · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes
    have hvs0 : Array.index_usize (Array.make 3#usize [r0, r1, r2]) 0#usize = ok r0 := by
      simpa [Array.make, Array.from_val] using array_index_usize_eq (Array.make 3#usize [r0, r1, r2]) 0#usize (by scalar_tac)
    have hvs1 : Array.index_usize (Array.make 3#usize [r0, r1, r2]) 1#usize = ok r1 := by
      simpa [Array.make, Array.from_val] using array_index_usize_eq (Array.make 3#usize [r0, r1, r2]) 1#usize (by scalar_tac)
    have hvs2 : Array.index_usize (Array.make 3#usize [r0, r1, r2]) 2#usize = ok r2 := by
      simpa [Array.make, Array.from_val] using array_index_usize_eq (Array.make 3#usize [r0, r1, r2]) 2#usize (by scalar_tac)
    have hiz0 : Array.index_usize o.z 0#usize = ok (o.z.val[0]'(by rw [o.z.property]; scalar_tac)) :=
      array_index_usize_eq o.z 0#usize (by scalar_tac)
    have hiz1 : Array.index_usize o.z 1#usize = ok (o.z.val[1]'(by rw [o.z.property]; scalar_tac)) :=
      array_index_usize_eq o.z 1#usize (by scalar_tac)
    have hiz2 : Array.index_usize o.z 2#usize = ok (o.z.val[2]'(by rw [o.z.property]; scalar_tac)) :=
      array_index_usize_eq o.z 2#usize (by scalar_tac)
    have hiz10 : Array.index_usize o.z 10#usize = ok (o.z.val[10]'(by rw [o.z.property]; scalar_tac)) :=
      array_index_usize_eq o.z 10#usize (by scalar_tac)
    have his0 : Array.index_usize o.succ_z 0#usize = ok (o.succ_z.val[0]'(by rw [o.succ_z.property]; scalar_tac)) :=
      array_index_usize_eq o.succ_z 0#usize (by scalar_tac)
    have his1 : Array.index_usize o.succ_z 1#usize = ok (o.succ_z.val[1]'(by rw [o.succ_z.property]; scalar_tac)) :=
      array_index_usize_eq o.succ_z 1#usize (by scalar_tac)
    have his10 : Array.index_usize o.succ_z 10#usize = ok (o.succ_z.val[10]'(by rw [o.succ_z.property]; scalar_tac)) :=
      array_index_usize_eq o.succ_z 10#usize (by scalar_tac)
    have hix10 : Array.index_usize o.xor12_z 10#usize = ok (o.xor12_z.val[10]'(by rw [o.xor12_z.property]; scalar_tac)) :=
      array_index_usize_eq o.xor12_z 10#usize (by scalar_tac)
    have hsz_pb : 2048 < UScalar.size .Usize := by
      have h32 : 2 ^ 32 ≤ UScalar.size .Usize := by
        cases System.Platform.numBits_eq with
        | inl h => rw [UScalar.size, UScalarTy.numBits, h]
        | inr h => rw [UScalar.size, UScalarTy.numBits, h]; decide
      omega
    have h1010_w : Usize.wrapping_add 1008#usize 2#usize = 1010#usize := by
      apply UScalar.eq_of_val_eq; rw [Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by change 1008 + 2 < UScalar.size .Usize; omega)
    have h1012_w : Usize.wrapping_add 1008#usize 4#usize = 1012#usize := by
      apply UScalar.eq_of_val_eq; rw [Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by change 1008 + 4 < UScalar.size .Usize; omega)
    have h1014_w : Usize.wrapping_add 1008#usize 6#usize = 1014#usize := by
      apply UScalar.eq_of_val_eq; rw [Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by change 1008 + 6 < UScalar.size .Usize; omega)
    simp [hvb, hm1008_eq, h1010_w, h1012_w, h1014_w, h1010, h1012, hr0, hr1, hr2, hvs0, hvs1, hvs2, hqa, hqb, hrsel, hrng1_pa, hrng2_pa, hrng3_pa,
      hq5, hq6, hsh10, hq7, hq8, hq9, hsh20, hq10, hrec, hiz10, hq12, hrng4, his10, hrng5, hix10, hrng6,
      MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
      core.slice.Slice.iter_mut, lift]
    simp [show (fun im1 : core.slice.iter.IterMut ProverAspis.aspis_core.field.QM31 => im1) = id from rfl,
      hloop3, hpk1, hvb, h1014_w, h1014, hcons, hpart, hpart1, hpk2, hiz0, hiz1, hiz2, his0, his1,
      hq17, hq19, hq20, hq23, hq24, hq25, hq26, hout, lift, origSlice, rng7, pairs]
  · intro j
    rw [eout j, epk2 j, epk1 j, erng7, epart1, packedWindow_map_mul, packedWindow_map_mul]
    simp only [show (49#usize).val = 49 from rfl, show (82#usize).val = 82 from rfl]
    have hpairs_list : (List.ofFn fun i : Fin (2#usize).val => PVQM31.absQM31 (pairs.val[i.val]'(by rw [pairs.property]; exact i.isLt))) =
        [PVQM31.absQM31 q20, PVQM31.absQM31 q26] := by
      simp [List.ofFn_succ, List.ofFn_zero, pairs, Array.make, Array.from_val]
    rw [hpairs_list, ersel, eqb, eqa, abs_qm31_zero, er0, er1, er2, eq20, eq26, eq25, eq24,
      semanticBase_eq_natCast, eq19, eq17, eq23, econs]
    simp only [AspisRefine.Semantic.semanticOpenings, trOpenings, AspisRefine.Semantic.arrayAt,
      mapArray_val, List.getElem_map, absQM31_tr]
    rfl

end PackedBridge
end CpVerif
