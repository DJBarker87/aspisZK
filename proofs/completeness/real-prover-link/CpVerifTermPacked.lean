import CpVerifTermPackedB
import AspisSemBPublicDigest

/-!
# Semantic Packed Terminal Bridge — Part B (`ProverAspis` ↔ `AspisX1`)

Refines `ProverAspis`'s `add_occupancy_lanes` (`occupancy_lanes_literal`),
`public_digest_lanes` (`add_digest_binding`, `public_digest_lanes_loop`), and the full
`semantic_packed` against `AspisRefine.Semantic.semanticPackedValue`, then composes with
`AspisRefine.Semantic.semantic_packed_refines` + `SemBFact_public_digest_packed` to prove
`pa_semantic_packed_eq_x1`.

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

/-! ## 5. Occupancy Lanes (`add_occupancy_lanes`, `occupancy_lanes_literal`) -/

private theorem pa_occupancy_lanes_literal_loop_refines
    (opened : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (one_minus both : ProverAspis.aspis_core.field.QM31)
    (ho : ∀ j : Fin 16, PVQM31.CanonQM31 (opened.val[j.val]'(by rw [opened.property]; exact j.isLt)))
    (hom : PVQM31.CanonQM31 one_minus) (hboth : PVQM31.CanonQM31 both) :
    ∀ (k : Nat) (s : Usize) (hk : s.val + k = 8)
      (acc : Array ProverAspis.aspis_core.field.QM31 12#usize),
      (∀ j : Fin 12, PVQM31.CanonQM31 (acc.val[j.val]'(by rw [acc.property]; exact j.isLt))) →
      (∀ j : Fin 8, j.val < s.val →
        PVQM31.absQM31 (acc.val[3 + j.val]'(by rw [acc.property]; scalar_tac)) =
          PVQM31.absQM31 both * (PVQM31.absQM31 one_minus *
            PVQM31.absQM31 (opened.val[2 + j.val]'(by rw [opened.property]; scalar_tac)))) →
      ∃ out : Array ProverAspis.aspis_core.field.QM31 12#usize,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop
          { start := s, «end» := 8#usize } opened one_minus acc both = ok out ∧
        (∀ j : Fin 12, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) ∧
        (∀ j : Fin 3, out.val[j.val]'(by rw [out.property]; scalar_tac) =
          acc.val[j.val]'(by rw [acc.property]; scalar_tac)) ∧
        (∀ j : Fin 8,
          PVQM31.absQM31 (out.val[3 + j.val]'(by rw [out.property]; scalar_tac)) =
            PVQM31.absQM31 both * (PVQM31.absQM31 one_minus *
              PVQM31.absQM31 (opened.val[2 + j.val]'(by rw [opened.property]; scalar_tac)))) := by
  intro k; induction k with
  | zero =>
    intro s hk acc cacc hinv
    refine ⟨acc, ?_, cacc, fun _ => rfl, fun j => hinv j (by omega)⟩
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop
    rw [loop.eq_1]
    have hge := AspisRefine.usize_range_next_ge s 8#usize (by scalar_tac)
    simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop.body, hge]
  | succ k ih =>
    intro s hk acc cacc hinv
    obtain ⟨t, et, hnext⟩ := AspisRefine.usize_range_next_lt s 8#usize (by scalar_tac)
    have h2s : (Std.Usize.wrapping_add 2#usize s).val = 2 + s.val :=
      usize_wrapping_add_val 2#usize s (by scalar_tac)
    have h3s : (Std.Usize.wrapping_add 3#usize s).val = 3 + s.val :=
      usize_wrapping_add_val 3#usize s (by scalar_tac)
    let q := opened.val[2 + s.val]'(by rw [opened.property]; scalar_tac)
    obtain ⟨q1, hq1, cq1, eq1⟩ := pa_qm31_mul_refines one_minus q hom (ho ⟨2 + s.val, by omega⟩)
    obtain ⟨q2, hq2, cq2, eq2⟩ := pa_qm31_mul_refines both q1 hboth cq1
    obtain ⟨acc1, hacc1, eacc1⟩ := array_update_eq acc (Std.Usize.wrapping_add 3#usize s) q2 (by rw [h3s]; scalar_tac)
    have cacc1 : ∀ j : Fin 12, PVQM31.CanonQM31 (acc1.val[j.val]'(by rw [acc1.property]; exact j.isLt)) := by
      intro j; rw [eacc1 j]; split_ifs; exact cq2; exact cacc j
    have hinv1 : ∀ j : Fin 8, j.val < t.val →
        PVQM31.absQM31 (acc1.val[3 + j.val]'(by rw [acc1.property]; scalar_tac)) =
          PVQM31.absQM31 both * (PVQM31.absQM31 one_minus *
            PVQM31.absQM31 (opened.val[2 + j.val]'(by rw [opened.property]; scalar_tac))) := by
      intro j hj
      have e1 := eacc1 ⟨3 + j.val, by scalar_tac⟩
      simp only [h3s] at e1
      rw [e1]
      by_cases hjs : j.val = s.val
      · simp only [show 3 + j.val = 3 + s.val from by omega, ↓reduceIte]
        rw [eq2, eq1]; simp only [q, hjs]
      · simp only [show ¬(3 + j.val = 3 + s.val) from by omega, ↓reduceIte]
        exact hinv j (by omega)
    obtain ⟨out, hout, cout, eout3, eout8⟩ :=
      ih t (by omega) acc1 cacc1 hinv1
    refine ⟨out, ?_, cout, ?_, eout8⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop
      rw [loop.eq_1]
      have hidx := array_index_usize_eq opened (Std.Usize.wrapping_add 2#usize s) (by rw [h2s]; scalar_tac)
      have hidx' : Array.index_usize opened (Std.Usize.wrapping_add 2#usize s) = ok q := by
        rw [hidx]; congr 1; simp only [q, h2s]
      have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop.body
          opened one_minus both { start := s, «end» := 8#usize } acc =
          ok (.cont ({ start := t, «end» := 8#usize }, acc1)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal_loop.body
        rw [hnext]
        simp [lift, hidx', hq1, hq2, hacc1]
      simp only [hbody, bind_ok]; exact hout
    · intro j
      rw [eout3 j]
      have e1 := eacc1 ⟨j.val, by scalar_tac⟩
      simp only [h3s, show ¬(j.val = 3 + s.val) from by omega, ↓reduceIte] at e1
      exact e1

theorem pa_add_occupancy_lanes_refines
    (p : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (packed : Array ProverAspis.aspis_core.field.QM31 24#usize)
    (ho : CanonOpenings o) (hs : CanonSelectors s)
    (hpack : ∀ j : Fin 24, PVQM31.CanonQM31 (packed.val[j.val]'(by rw [packed.property]; exact j.isLt))) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 24#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_occupancy_lanes
        packed p o s = ok out ∧
      (∀ j : Fin 24, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) ∧
      (∀ j : Fin 24,
        PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) =
          PVQM31.absQM31 (packed.val[j.val]'(by rw [packed.property]; exact j.isLt)) +
          AspisRefine.Semantic.packedWindow
            (R0P.occupancyLanesLiteral
              (R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 1017)
              (R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 1018)
              (R0P.occupancyExpected (AspisRefine.Semantic.absVariant (trCompiledVariant p.variant)))
              (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z) 0 j.val) := by
  have hin : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.INPUT_OCCUPANCY_ROW = ok 1017#usize := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.INPUT_OCCUPANCY_ROW
    have hm : (63#usize * 16#usize) = ok 1008#usize := by
      obtain ⟨r, hr, hrv⟩ := wp_to_ok_l (UScalar.mul_spec (x := 63#usize) (y := 16#usize) (by scalar_tac))
      have : r = 1008#usize := UScalar.eq_of_val_eq (by scalar_tac)
      rw [← this]; exact hr
    have ha : (1008#usize + 9#usize) = ok 1017#usize := by
      obtain ⟨r, hr, hrv⟩ := wp_to_ok_l (UScalar.add_spec (x := 1008#usize) (y := 9#usize) (by scalar_tac))
      have : r = 1017#usize := UScalar.eq_of_val_eq (by scalar_tac)
      rw [← this]; exact hr
    simp only [hm, ha, bind_ok]
  have hout_row : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.OUTPUT_OCCUPANCY_ROW = ok 1018#usize := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.OUTPUT_OCCUPANCY_ROW
    have hm : (63#usize * 16#usize) = ok 1008#usize := by
      obtain ⟨r, hr, hrv⟩ := wp_to_ok_l (UScalar.mul_spec (x := 63#usize) (y := 16#usize) (by scalar_tac))
      have : r = 1008#usize := UScalar.eq_of_val_eq (by scalar_tac)
      rw [← this]; exact hr
    have ha : (1008#usize + 10#usize) = ok 1018#usize := by
      obtain ⟨r, hr, hrv⟩ := wp_to_ok_l (UScalar.add_spec (x := 1008#usize) (y := 10#usize) (by scalar_tac))
      have : r = 1018#usize := UScalar.eq_of_val_eq (by scalar_tac)
      rw [← this]; exact hr
    simp only [hm, ha, bind_ok]
  obtain ⟨in_occ, hin_occ, cin_occ, ein_occ⟩ := pa_selectors_row_refines s hs 1017#usize (by scalar_tac)
  obtain ⟨out_occ, hout_occ, cout_occ, eout_occ⟩ := pa_selectors_row_refines s hs 1018#usize (by scalar_tac)
  have hexp : ∃ exp : U32,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.variant_expected_output p.variant = ok exp ∧
      PVQM31.CanonM31 exp ∧
      AspisRefine.Semantic.semanticBase exp =
        R0P.occupancyExpected (AspisRefine.Semantic.absVariant (trCompiledVariant p.variant)) := by
    cases p.variant with
    | PrivateTransfer =>
      refine ⟨1#u32, by simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.variant_expected_output, ProverAspis.aspis_core.field.M31.ONE],
        by simp [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P], ?_⟩
      ext <;> simp [AspisRefine.Semantic.semanticBase, AspisRefine.absM31, trCompiledVariant,
        AspisRefine.Semantic.absVariant, R0P.occupancyExpected, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    | Withdrawal =>
      refine ⟨0#u32, by simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.variant_expected_output, ProverAspis.aspis_core.field.M31.ZERO],
        by simp [PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P], ?_⟩
      ext <;> simp [AspisRefine.Semantic.semanticBase, AspisRefine.absM31, trCompiledVariant,
        AspisRefine.Semantic.absVariant, R0P.occupancyExpected]
  obtain ⟨exp, hexp_ok, cexp, eexp⟩ := hexp
  -- Evaluate `occupancy_lanes_literal`
  let occupied := o.z.val[0]'(by rw [o.z.property]; scalar_tac)
  let inverse := o.z.val[1]'(by rw [o.z.property]; scalar_tac)
  obtain ⟨om, hom, com, eom⟩ := pa_qm31_sub_refines ProverAspis.aspis_core.field.QM31.ONE occupied canon_qm31_one (ho.1 0)
  obtain ⟨both, hboth, cboth, eboth⟩ := pa_qm31_add_refines in_occ out_occ cin_occ cout_occ
  obtain ⟨q, hq, cq, eq⟩ := pa_qm31_sub_refines occupied ProverAspis.aspis_core.field.QM31.ONE (ho.1 0) canon_qm31_one
  obtain ⟨q1, hq1, cq1, eq1⟩ := pa_qm31_mul_refines occupied q (ho.1 0) cq
  obtain ⟨q2, hq2, cq2, eq2⟩ := pa_qm31_mul_refines both q1 cboth cq1
  obtain ⟨oc1, hoc1, eoc1⟩ := array_update_eq (Array.repeat 12#usize ProverAspis.aspis_core.field.QM31.ZERO) 0#usize q2 (by scalar_tac)
  obtain ⟨q4, hq4, cq4, eq4⟩ := pa_qm31_mul_refines (o.z.val[9]'(by rw [o.z.property]; scalar_tac)) inverse (ho.1 9) (ho.1 1)
  obtain ⟨q5, hq5, cq5, eq5⟩ := pa_qm31_sub_refines q4 occupied cq4 (ho.1 0)
  obtain ⟨q6, hq6, cq6, eq6⟩ := pa_qm31_mul_refines both q5 cboth cq5
  obtain ⟨oc2, hoc2, eoc2⟩ := array_update_eq oc1 1#usize q6 (by scalar_tac)
  obtain ⟨q7, hq7, cq7, eq7⟩ := pa_qm31_mul_refines om inverse com (ho.1 1)
  obtain ⟨q8, hq8, cq8, eq8⟩ := pa_qm31_mul_refines both q7 cboth cq7
  obtain ⟨oc3, hoc3, eoc3⟩ := array_update_eq oc2 2#usize q8 (by scalar_tac)
  have coc3 : ∀ j : Fin 12, PVQM31.CanonQM31 (oc3.val[j.val]'(by rw [oc3.property]; exact j.isLt)) := by
    intro j; rw [eoc3 j]; split_ifs
    · exact cq8
    · rw [eoc2 j]; split_ifs
      · exact cq6
      · rw [eoc1 j]; split_ifs
        · exact cq2
        · simp only [Array.repeat, Array.from_val, List.getElem_replicate]; exact canon_qm31_zero
  obtain ⟨oc4, hoc4, coc4, eoc4_3, eoc4_8⟩ :=
    pa_occupancy_lanes_literal_loop_refines o.z om both ho.1 com cboth 8 0#usize rfl oc3 coc3 (fun _ h => by scalar_tac)
  obtain ⟨q10, hq10, cq10, eq10⟩ := pa_qm31_mul_refines (o.z.val[10]'(by rw [o.z.property]; scalar_tac)) om (ho.1 10) com
  obtain ⟨q11, hq11, cq11, eq11⟩ := pa_qm31_mul_refines in_occ q10 cin_occ cq10
  obtain ⟨q12, hq12, cq12, eq12⟩ := pa_sem_lift_m31_refines exp cexp
  obtain ⟨q13, hq13, cq13, eq13⟩ := pa_qm31_sub_refines occupied q12 (ho.1 0) cq12
  obtain ⟨q14, hq14, cq14, eq14⟩ := pa_qm31_mul_refines out_occ q13 cout_occ cq13
  obtain ⟨q15, hq15, cq15, eq15⟩ := pa_qm31_add_refines q11 q14 cq11 cq14
  obtain ⟨oc5, hoc5, eoc5⟩ := array_update_eq oc4 11#usize q15 (by scalar_tac)
  have coc5 : ∀ j : Fin 12, PVQM31.CanonQM31 (oc5.val[j.val]'(by rw [oc5.property]; exact j.isLt)) := by
    intro j; rw [eoc5 j]; split_ifs; exact cq15; exact coc4 j
  have holl : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal
      in_occ out_occ exp o.z = ok oc5 := by
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.occupancy_lanes_literal
    have hdig : ProverAspis.aspis_statement.poseidon2.DIGEST_ELEMS = 8#usize := by
      simp [ProverAspis.aspis_statement.poseidon2.DIGEST_ELEMS]
    have hiz0 : Array.index_usize o.z 0#usize = ok occupied := array_index_usize_eq o.z 0#usize (by scalar_tac)
    have hiz1 : Array.index_usize o.z 1#usize = ok inverse := array_index_usize_eq o.z 1#usize (by scalar_tac)
    have hiz9 : Array.index_usize o.z 9#usize = ok (o.z.val[9]'(by rw [o.z.property]; scalar_tac)) := array_index_usize_eq o.z 9#usize (by scalar_tac)
    have hiz10 : Array.index_usize o.z 10#usize = ok (o.z.val[10]'(by rw [o.z.property]; scalar_tac)) := array_index_usize_eq o.z 10#usize (by scalar_tac)
    simp only [hiz0, hiz1, hom, hboth, hq, hq1, hq2, hoc1, hiz9, hq4, hq5, hq6, hoc2,
      hq7, hq8, hoc3, hdig, hoc4, hiz10, hq10, hq11, hq12, hq13, hq14, hq15, hoc5, bind_ok]
  obtain ⟨out, hout, cout, eout⟩ :=
    pa_add_preweighted_refines oc5 packed 0#usize (by scalar_tac) (by scalar_tac) coc5 hpack
  refine ⟨out, ?_, cout, ?_⟩
  · simp only [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_occupancy_lanes,
      hin, hin_occ, hout_row, hout_occ, hexp_ok, holl, hout, bind_ok]
  · intro j
    rw [eout j]
    simp only [show (0#usize).val = 0 from rfl]
    congr 1; congr 1
    have hlist : List.ofFn (fun i : Fin 12 => PVQM31.absQM31 (oc5.val[i.val]'(by rw [oc5.property]; exact i.isLt))) =
        R0P.occupancyLanesLiteral
          (R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 1017)
          (R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 1018)
          (R0P.occupancyExpected (AspisRefine.Semantic.absVariant (trCompiledVariant p.variant)))
          (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z := by
      have hz_eq : ∀ k : Fin 16, (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z k =
          PVQM31.absQM31 (o.z.val[k.val]'(by rw [o.z.property]; exact k.isLt)) := by
        intro k; simp [AspisRefine.Semantic.semanticOpenings, trOpenings, AspisRefine.Semantic.arrayAt,
          mapArray_val, absQM31_tr]
      apply List.ext_getElem
      · simp [R0P.occupancyLanesLiteral]
      · intro i hi1 hi2
        have hi : i < 12 := by simpa using hi1
        rw [List.getElem_ofFn]
        unfold R0P.occupancyLanesLiteral
        have e5 := eoc5 ⟨i, hi⟩
        by_cases h11 : i = 11
        · subst h11
          simp only [show (11#usize).val = 11 from rfl, ↓reduceIte] at e5
          rw [e5, eq15, eq11, eq10, eq14, eq13, eq12, eom, abs_qm31_one, ein_occ, eout_occ, eexp]
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
            show 11 - (3 + 8) = 0 from rfl, List.getElem_cons_zero, hz_eq]
          rfl
        · simp only [show (11#usize).val = 11 from rfl, h11, ↓reduceIte] at e5
          rw [e5]
          by_cases h3 : i < 3
          · rw [eoc4_3 ⟨i, h3⟩]
            have hget : i = 0 ∨ i = 1 ∨ i = 2 := by omega
            rcases hget with rfl | rfl | rfl
            · have ha := eoc3 ⟨0, by scalar_tac⟩; have hb := eoc2 ⟨0, by scalar_tac⟩; have hc := eoc1 ⟨0, by scalar_tac⟩
              simp only [show (2#usize).val = 2 from rfl, show (1#usize).val = 1 from rfl,
                show (0#usize).val = 0 from rfl, show ¬(0 = 2) from by omega, show ¬(0 = 1) from by omega,
                ↓reduceIte] at ha hb hc
              rw [ha, hb, hc, eq2, eq1, eq, eboth, abs_qm31_one, ein_occ, eout_occ]
              simp [hz_eq, occupied, inverse]
            · have ha := eoc3 ⟨1, by scalar_tac⟩; have hb := eoc2 ⟨1, by scalar_tac⟩
              simp only [show (2#usize).val = 2 from rfl, show (1#usize).val = 1 from rfl,
                show ¬(1 = 2) from by omega, ↓reduceIte] at ha hb
              rw [ha, hb, eq6, eq5, eq4, eboth, ein_occ, eout_occ]
              simp [hz_eq, occupied, inverse]
            · have ha := eoc3 ⟨2, by scalar_tac⟩
              simp only [show (2#usize).val = 2 from rfl, ↓reduceIte] at ha
              rw [ha, eq8, eq7, eom, eboth, abs_qm31_one, ein_occ, eout_occ]
              simp [hz_eq, occupied, inverse]
          · have hlt : i - 3 < 8 := by omega
            have e8 := eoc4_8 ⟨i - 3, hlt⟩
            simp only [show 3 + (i - 3) = i from by omega] at e8
            rw [e8, eboth, eom, abs_qm31_one, ein_occ, eout_occ]
            rw [List.getElem_append_left (by simp; omega)]
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_cons, List.length_nil, List.getElem_ofFn, hz_eq]
            congr 2
    exact hlist

/-! ## 6. Public Digest Lanes (`public_digest_lanes`, `add_digest_binding`) -/

private theorem pa_add_digest_binding_loop_refines
    (sel : ProverAspis.aspis_core.field.QM31)
    (opened : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (start : Usize) (hstart : start.val ≤ 8)
    (expected : Array U32 8#usize)
    (right_tweak : Bool)
    (target : Fin 8 → QM31Exact)
    (hsel : PVQM31.CanonQM31 sel)
    (ho : ∀ j : Fin 16, PVQM31.CanonQM31 (opened.val[j.val]'(by rw [opened.property]; exact j.isLt)))
    (hexp : ∀ j : Fin 8, PVQM31.CanonM31 (expected.val[j.val]'(by rw [expected.property]; exact j.isLt)))
    (htarget : ∀ j : Fin 8,
      if right_tweak = true ∧ j.val + 1 = 8 then
        ∃ t : U32,
          ProverAspis.aspis_core.field.M31.add
            (expected.val[j.val]'(by rw [expected.property]; exact j.isLt))
            ProverAspis.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK = ok t ∧
          PVQM31.CanonM31 t ∧ AspisRefine.Semantic.semanticBase t = target j
      else AspisRefine.Semantic.semanticBase (expected.val[j.val]'(by rw [expected.property]; exact j.isLt)) = target j) :
    ∀ (k : Nat) (s : Usize) (hk : s.val + k = 8)
      (acc : Array ProverAspis.aspis_core.field.QM31 8#usize),
      (∀ j : Fin 8, PVQM31.CanonQM31 (acc.val[j.val]'(by rw [acc.property]; exact j.isLt))) →
      ∃ out : Array ProverAspis.aspis_core.field.QM31 8#usize,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop
          { start := s, «end» := 8#usize } acc sel opened start expected right_tweak = ok out ∧
        (∀ j : Fin 8, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) ∧
        (∀ j : Fin 8,
          PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) =
            if s.val ≤ j.val then
              PVQM31.absQM31 (acc.val[j.val]'(by rw [acc.property]; exact j.isLt)) +
              PVQM31.absQM31 sel *
                (PVQM31.absQM31 (opened.val[start.val + j.val]'(by rw [opened.property]; scalar_tac)) - target j)
            else PVQM31.absQM31 (acc.val[j.val]'(by rw [acc.property]; exact j.isLt))) := by
  intro k; induction k with
  | zero =>
    intro s hk acc cacc
    refine ⟨acc, ?_, cacc, fun j => by rw [if_neg (by omega)]⟩
    unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop
    rw [loop.eq_1]
    have hge := AspisRefine.usize_range_next_ge s 8#usize (by scalar_tac)
    simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop.body, hge]
  | succ k ih =>
    intro s hk acc cacc
    obtain ⟨t, et, hnext⟩ := AspisRefine.usize_range_next_lt s 8#usize (by scalar_tac)
    have hs1_val : (Std.Usize.wrapping_add s 1#usize).val = s.val + 1 :=
      usize_wrapping_add_val s 1#usize (by scalar_tac)
    have hst_val : (Std.Usize.wrapping_add start s).val = start.val + s.val :=
      usize_wrapping_add_val start s (by scalar_tac)
    let exp_s := expected.val[s.val]'(by rw [expected.property]; scalar_tac)
    have hdig : ProverAspis.aspis_statement.poseidon2.DIGEST_ELEMS = 8#usize := by
      simp [ProverAspis.aspis_statement.poseidon2.DIGEST_ELEMS]
    -- Target after optional right tweak
    have ht1 : ∃ t1 : U32,
        (if right_tweak then
          do
            let i ← lift (Std.Usize.wrapping_add s 1#usize)
            let m ← if i = 8#usize then
                ProverAspis.aspis_core.field.M31.add exp_s
                  ProverAspis.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
              else ok exp_s
            ok (({ start := t, «end» := 8#usize } : core.ops.range.Range Usize), m)
         else ok (({ start := t, «end» := 8#usize } : core.ops.range.Range Usize), exp_s)) =
        ok (({ start := t, «end» := 8#usize } : core.ops.range.Range Usize), t1) ∧
        PVQM31.CanonM31 t1 ∧ AspisRefine.Semantic.semanticBase t1 = target ⟨s.val, by omega⟩ := by
      have ht := htarget ⟨s.val, by omega⟩
      cases right_tweak with
      | false =>
        simp only [Bool.false_eq_true, false_and, ↓reduceIte] at ht ⊢
        exact ⟨exp_s, rfl, hexp ⟨s.val, by omega⟩, ht⟩
      | true =>
        simp only [true_and, ↓reduceIte] at ht ⊢
        by_cases h7 : s.val + 1 = 8
        · simp only [h7, ↓reduceIte] at ht
          obtain ⟨t1', ht_ok, ct, et'⟩ := ht
          have heq8 : Std.Usize.wrapping_add s 1#usize = 8#usize := UScalar.eq_of_val_eq (by rw [hs1_val]; scalar_tac)
          exact ⟨t1', by dsimp only [exp_s]; simp [lift, heq8, ht_ok], ct, et'⟩
        · simp only [h7, ↓reduceIte] at ht
          have hne8 : Std.Usize.wrapping_add s 1#usize ≠ 8#usize := fun h => h7 (by rw [← hs1_val, h]; rfl)
          exact ⟨exp_s, by simp [lift, hne8], hexp ⟨s.val, by omega⟩, ht⟩
    obtain ⟨t1, ht1_ok, ct1, et1⟩ := ht1
    let q := acc.val[s.val]'(by rw [acc.property]; scalar_tac)
    let q1 := opened.val[start.val + s.val]'(by rw [opened.property]; scalar_tac)
    obtain ⟨q2, hq2, cq2, eq2⟩ := pa_sem_lift_m31_refines t1 ct1
    obtain ⟨q3, hq3, cq3, eq3⟩ := pa_qm31_sub_refines q1 q2 (ho ⟨start.val + s.val, by omega⟩) cq2
    obtain ⟨q4, hq4, cq4, eq4⟩ := pa_qm31_mul_refines sel q3 hsel cq3
    obtain ⟨q5, hq5, cq5, eq5⟩ := pa_qm31_add_refines q q4 (cacc ⟨s.val, by omega⟩) cq4
    obtain ⟨acc1, hacc1, eacc1⟩ := array_update_eq acc s q5 (by scalar_tac)
    have cacc1 : ∀ j : Fin 8, PVQM31.CanonQM31 (acc1.val[j.val]'(by rw [acc1.property]; exact j.isLt)) := by
      intro j; rw [eacc1 j]; split_ifs; exact cq5; exact cacc j
    obtain ⟨out, hout, cout, eout⟩ := ih t (by omega) acc1 cacc1
    refine ⟨out, ?_, cout, ?_⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop
      rw [loop.eq_1]
      have hidx_e : Array.index_usize expected s = ok exp_s := array_index_usize_eq expected s (by scalar_tac)
      have hidx_a : Array.index_usize acc s = ok q := array_index_usize_eq acc s (by scalar_tac)
      have hidx_o := array_index_usize_eq opened (Std.Usize.wrapping_add start s) (by rw [hst_val]; scalar_tac)
      have hidx_o' : Array.index_usize opened (Std.Usize.wrapping_add start s) = ok q1 := by
        rw [hidx_o]; congr 1; simp only [q1, hst_val]
      have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop.body
          sel opened start expected right_tweak { start := s, «end» := 8#usize } acc =
          ok (.cont ({ start := t, «end» := 8#usize }, acc1)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding_loop.body
        rw [hnext]
        simp only [lift, bind_ok] at ht1_ok
        simp [hidx_e, hdig, ht1_ok, hidx_a, lift, hidx_o', hq2, hq3, hq4, hq5, hacc1]
      simp only [hbody, bind_ok]; exact hout
    · intro j
      rw [eout j]
      by_cases hgt : s.val + 1 ≤ j.val
      · rw [if_pos (by omega), if_pos (by omega)]
        have e1 := eacc1 j
        simp only [show ¬(j.val = s.val) from by omega, ↓reduceIte] at e1
        rw [e1]
      · rw [if_neg (by omega)]
        rw [eacc1 j]
        by_cases hjeq : j.val = s.val
        · simp only [hjeq, le_refl, ↓reduceIte, eq5, eq4, eq3, eq2, et1]
          have hjfin : (⟨s.val, by omega⟩ : Fin 8) = j := Fin.ext hjeq.symm
          rw [hjfin]
        · simp only [hjeq, show ¬(s.val ≤ j.val) from by omega, ↓reduceIte]

private theorem pa_add_digest_binding_plain_refines
    (acc : Array ProverAspis.aspis_core.field.QM31 8#usize)
    (sel : ProverAspis.aspis_core.field.QM31)
    (opened : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (start : Usize) (hstart : start.val ≤ 8)
    (expected : Array U32 8#usize)
    (cacc : ∀ j : Fin 8, PVQM31.CanonQM31 (acc.val[j.val]'(by rw [acc.property]; exact j.isLt)))
    (hsel : PVQM31.CanonQM31 sel)
    (ho : ∀ j : Fin 16, PVQM31.CanonQM31 (opened.val[j.val]'(by rw [opened.property]; exact j.isLt)))
    (hexp : ∀ j : Fin 8, PVQM31.CanonM31 (expected.val[j.val]'(by rw [expected.property]; exact j.isLt))) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 8#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding
        acc sel opened start expected false = ok out ∧
      (∀ j : Fin 8, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) ∧
      (∀ j : Fin 8,
        PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) =
          R0P.digestAddBinding
            (fun l => PVQM31.absQM31 (acc.val[l.val]'(by rw [acc.property]; exact l.isLt)))
            (PVQM31.absQM31 sel)
            (fun l => PVQM31.absQM31 (opened.val[l.val]'(by rw [opened.property]; exact l.isLt)))
            ⟨start.val, by omega⟩
            (AspisRefine.Semantic.semanticDigest expected) j) := by
  have hdig : ProverAspis.aspis_statement.poseidon2.DIGEST_ELEMS = 8#usize := by
    simp [ProverAspis.aspis_statement.poseidon2.DIGEST_ELEMS]
  obtain ⟨out, hout, cout, eout⟩ := pa_add_digest_binding_loop_refines sel opened start hstart expected false
    (AspisRefine.Semantic.semanticDigest expected) hsel ho hexp
    (fun j => by simp [AspisRefine.Semantic.semanticDigest, AspisRefine.Semantic.arrayAt])
    8 0#usize rfl acc cacc
  refine ⟨out, ?_, cout, fun j => by simpa [R0P.digestAddBinding] using eout j⟩
  simp only [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding, hdig, hout]

private theorem pa_add_digest_binding_empty_right_refines
    (acc : Array ProverAspis.aspis_core.field.QM31 8#usize)
    (sel : ProverAspis.aspis_core.field.QM31)
    (opened : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (level : Fin 20)
    (expected : Array U32 8#usize)
    (cacc : ∀ j : Fin 8, PVQM31.CanonQM31 (acc.val[j.val]'(by rw [acc.property]; exact j.isLt)))
    (hsel : PVQM31.CanonQM31 sel)
    (ho : ∀ j : Fin 16, PVQM31.CanonQM31 (opened.val[j.val]'(by rw [opened.property]; exact j.isLt)))
    (hexp : ∀ j : Fin 8, PVQM31.CanonM31 (expected.val[j.val]'(by rw [expected.property]; exact j.isLt)))
    (heval : ∀ j : Fin 8, (expected.val[j.val]'(by rw [expected.property]; exact j.isLt)).val =
      R0P.emptyRootsNat level.castSucc j) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 8#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding
        acc sel opened 8#usize expected true = ok out ∧
      (∀ j : Fin 8, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) ∧
      (∀ j : Fin 8,
        PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) =
          R0P.digestAddBinding
            (fun l => PVQM31.absQM31 (acc.val[l.val]'(by rw [acc.property]; exact l.isLt)))
            (PVQM31.absQM31 sel)
            (fun l => PVQM31.absQM31 (opened.val[l.val]'(by rw [opened.property]; exact l.isLt)))
            ⟨8, by omega⟩
            (R0P.emptyRootRightTarget level) j) := by
  have hdig : ProverAspis.aspis_statement.poseidon2.DIGEST_ELEMS = 8#usize := by
    simp [ProverAspis.aspis_statement.poseidon2.DIGEST_ELEMS]
  have ctweak : PVQM31.CanonM31 ProverAspis.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK := by
    simp [ProverAspis.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK,
      PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P]
  have htarget : ∀ j : Fin 8,
      if true = true ∧ j.val + 1 = 8 then
        ∃ t : U32,
          ProverAspis.aspis_core.field.M31.add
            (expected.val[j.val]'(by rw [expected.property]; exact j.isLt))
            ProverAspis.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK = ok t ∧
          PVQM31.CanonM31 t ∧ AspisRefine.Semantic.semanticBase t = R0P.emptyRootRightTarget level j
      else AspisRefine.Semantic.semanticBase (expected.val[j.val]'(by rw [expected.property]; exact j.isLt)) =
        R0P.emptyRootRightTarget level j := by
    intro j
    by_cases h7 : j.val + 1 = 8
    · simp only [true_and, h7, ↓reduceIte]
      obtain ⟨t, ht, ct, et⟩ := pa_m31_add_refines
        (expected.val[j.val]'(by rw [expected.property]; exact j.isLt))
        ProverAspis.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
        (hexp j) ctweak
      refine ⟨t, ht, ct, ?_⟩
      rw [semanticBase_eq_natCast]
      unfold R0P.emptyRootRightTarget
      rw [if_pos h7]
      have hP : (0x7fff_ffff : Nat) = AspisV8R15.ExactTowerBase.P := rfl
      have htw : ProverAspis.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK.val = 0x4153_1005 := by
        simp [ProverAspis.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK]
      have hm31 : (t.val : M31Exact) =
          ((if R0P.emptyRootsNat level.castSucc j + 0x4153_1005 ≥ 0x7fff_ffff
            then R0P.emptyRootsNat level.castSucc j + 0x4153_1005 - 0x7fff_ffff
            else R0P.emptyRootsNat level.castSucc j + 0x4153_1005 : Nat) : M31Exact) := by
        have h1 : (t.val : M31Exact) = (expected.val[j.val]'(by rw [expected.property]; exact j.isLt)).val +
            (ProverAspis.aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK.val : M31Exact) := et
        rw [h1, heval j, htw]
        split_ifs with hge
        · have hsub : (R0P.emptyRootsNat level.castSucc j + 0x4153_1005 - 0x7fff_ffff : Nat) + 0x7fff_ffff =
              R0P.emptyRootsNat level.castSucc j + 0x4153_1005 := Nat.sub_add_cancel hge
          have hP0 : ((0x7fff_ffff : Nat) : M31Exact) = 0 := by
            change ((AspisV8R15.ExactTowerBase.P : Nat) : ZMod AspisV8R15.ExactTowerBase.P) = 0
            exact ZMod.natCast_self _
          have hcast := congrArg (fun n : Nat => (n : M31Exact)) hsub
          simp only [Nat.cast_add, hP0, add_zero] at hcast
          exact hcast.symm
        · push_cast; rfl
      have hlt_rhs : (if R0P.emptyRootsNat level.castSucc j + 0x4153_1005 ≥ 0x7fff_ffff
          then R0P.emptyRootsNat level.castSucc j + 0x4153_1005 - 0x7fff_ffff
          else R0P.emptyRootsNat level.castSucc j + 0x4153_1005) < AspisV8R15.ExactTowerBase.P := by
        have hlt_e : R0P.emptyRootsNat level.castSucc j < AspisV8R15.ExactTowerBase.P := by
          rw [← heval j]; exact hexp j
        split_ifs with hge <;> omega
      have hval_eq : t.val = if R0P.emptyRootsNat level.castSucc j + 0x4153_1005 ≥ 0x7fff_ffff
          then R0P.emptyRootsNat level.castSucc j + 0x4153_1005 - 0x7fff_ffff
          else R0P.emptyRootsNat level.castSucc j + 0x4153_1005 := by
        have := congrArg ZMod.val hm31
        rw [ZMod.val_natCast_of_lt ct, ZMod.val_natCast_of_lt hlt_rhs] at this
        exact this
      rw [hval_eq]
    · simp only [true_and, h7, ↓reduceIte]
      rw [semanticBase_eq_natCast, heval j]
      unfold R0P.emptyRootRightTarget
      rw [if_neg h7]
  obtain ⟨out, hout, cout, eout⟩ := pa_add_digest_binding_loop_refines sel opened 8#usize (by scalar_tac)
    expected true (R0P.emptyRootRightTarget level) hsel ho hexp htarget 8 0#usize rfl acc cacc
  refine ⟨out, ?_, cout, fun j => by simpa [R0P.digestAddBinding] using eout j⟩
  simp only [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding, hdig, hout]

private theorem pa_public_digest_lanes_loop_refines
    (p : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (cp : CanonSemanticPublic p)
    (oz : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (hoz : ∀ j : Fin 16, PVQM31.CanonQM31 (oz.val[j.val]'(by rw [oz.property]; exact j.isLt)))
    (hs : CanonSelectors s) :
    ∀ (k : Nat) (lvl : Usize) (shift : U32) (hk : lvl.val + k = 20) (hsh : shift.val = lvl.val)
      (acc : Array ProverAspis.aspis_core.field.QM31 8#usize),
      (∀ j : Fin 8, PVQM31.CanonQM31 (acc.val[j.val]'(by rw [acc.property]; exact j.isLt))) →
      ∃ out : Array ProverAspis.aspis_core.field.QM31 8#usize,
        ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop
          { start := lvl, «end» := 20#usize } oz s acc p.transition.live_snapshot shift =
          ok (out, p.transition.live_snapshot) ∧
        (∀ j : Fin 8, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) ∧
        (fun j : Fin 8 => PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) =
          ((List.ofFn R0P.DigestKey.frontier).drop lvl.val).foldl
            (fun d key =>
              R0P.digestAddBinding d
                (R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s))
                  (R0P.digestRow (AspisRefine.Semantic.semanticPublic (trSemanticPublic p)) key))
                (fun l => PVQM31.absQM31 (oz.val[l.val]'(by rw [oz.property]; exact l.isLt)))
                (R0P.digestStart (AspisRefine.Semantic.semanticPublic (trSemanticPublic p)) key)
                (R0P.digestTarget (AspisRefine.Semantic.semanticPublic (trSemanticPublic p)) key))
            (fun l => PVQM31.absQM31 (acc.val[l.val]'(by rw [acc.property]; exact l.isLt))) := by
  intro k; induction k with
  | zero =>
    intro lvl shift hk hsh acc cacc
    refine ⟨acc, ?_, cacc, ?_⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop
      rw [loop.eq_1]
      have hge := AspisRefine.usize_range_next_ge lvl 20#usize (by scalar_tac)
      simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop.body, hge]
    · have hd : (List.ofFn R0P.DigestKey.frontier).drop lvl.val = [] :=
        List.drop_eq_nil_iff.mpr (by simp; omega)
      rw [hd]; rfl
  | succ k ih =>
    intro lvl shift hk hsh acc cacc
    obtain ⟨t, et, hnext⟩ := AspisRefine.usize_range_next_lt lvl 20#usize (by scalar_tac)
    let lvlFin : Fin 20 := ⟨lvl.val, by omega⟩
    let pubM := AspisRefine.Semantic.semanticPublic (trSemanticPublic p)
    have hblk_val : (Std.Usize.wrapping_add 34#usize lvl).val = 34 + lvl.val :=
      usize_wrapping_add_val 34#usize lvl (by scalar_tac)
    have hrow0_val : (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 34#usize lvl) 16#usize).val = (34 + lvl.val) * 16 := by
      rw [usize_wrapping_mul_val _ _ (by rw [hblk_val]; scalar_tac), hblk_val]; scalar_tac
    have hrow12_val : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 34#usize lvl) 16#usize) 12#usize).val =
        (34 + lvl.val) * 16 + 12 := by
      rw [usize_wrapping_add_val _ _ (by rw [hrow0_val]; scalar_tac), hrow0_val]; scalar_tac
    have hshr_bit : ((Std.U64.wrapping_shr p.transition.live_snapshot.next_pair_index shift &&& 1#u64) = 0#u64) ↔
        R0P.digestBitZero pubM lvlFin := by
      have hval : (Std.U64.wrapping_shr p.transition.live_snapshot.next_pair_index shift &&& 1#u64).val =
          ((p.transition.live_snapshot.next_pair_index.val >>> lvl.val) &&& 1) := by
        have hsh_mod : shift.val % 64 = lvl.val := by omega
        have hshr_val : (Std.U64.wrapping_shr p.transition.live_snapshot.next_pair_index shift).val =
            p.transition.live_snapshot.next_pair_index.val >>> lvl.val := by
          change (p.transition.live_snapshot.next_pair_index.bv.ushiftRight (shift.val % 64)).toNat = _
          rw [hsh_mod]
          change (p.transition.live_snapshot.next_pair_index.bv >>> lvl.val).toNat = _
          rw [BitVec.toNat_ushiftRight, UScalar.bv_toNat]
        rw [UScalar.val_and, hshr_val]; rfl
      unfold R0P.digestBitZero
      have hpub_idx : pubM.nextPairIndex = p.transition.live_snapshot.next_pair_index.val := rfl
      rw [hpub_idx]
      constructor
      · intro h; rw [← hval, h]; rfl
      · intro h; apply UScalar.eq_of_val_eq; rw [hval, h]; rfl
    have hrate : ProverAspis.aspis_statement.poseidon2.RATE = 8#usize := by
      simp [ProverAspis.aspis_statement.poseidon2.RATE]
    have hstep_dig : ∃ acc1 : Array ProverAspis.aspis_core.field.QM31 8#usize,
        (if (Std.U64.wrapping_shr p.transition.live_snapshot.next_pair_index shift &&& 1#u64) = 0#u64 then
          do
            let i2 ← lift (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 34#usize lvl) 16#usize)
            let q ← ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s i2
            let a1 ← ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.empty_root lvl
            ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding
              acc q oz ProverAspis.aspis_statement.poseidon2.RATE a1 true
         else
          do
            let i2 ← lift (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 34#usize lvl) 16#usize)
            let i3 ← lift (Std.Usize.wrapping_add i2 12#usize)
            let q ← ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s i3
            let a1 ← Array.index_usize p.transition.live_snapshot.frontier lvl
            ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding
              acc q oz 0#usize a1 false) = ok acc1 ∧
        (∀ j : Fin 8, PVQM31.CanonQM31 (acc1.val[j.val]'(by rw [acc1.property]; exact j.isLt))) ∧
        (fun j : Fin 8 => PVQM31.absQM31 (acc1.val[j.val]'(by rw [acc1.property]; exact j.isLt))) =
          R0P.digestAddBinding
            (fun l => PVQM31.absQM31 (acc.val[l.val]'(by rw [acc.property]; exact l.isLt)))
            (R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) (R0P.digestRow pubM (.frontier lvlFin)))
            (fun l => PVQM31.absQM31 (oz.val[l.val]'(by rw [oz.property]; exact l.isLt)))
            (R0P.digestStart pubM (.frontier lvlFin))
            (R0P.digestTarget pubM (.frontier lvlFin)) := by
      by_cases hbit : (Std.U64.wrapping_shr p.transition.live_snapshot.next_pair_index shift &&& 1#u64) = 0#u64
      · have hbitM : R0P.digestBitZero pubM lvlFin := hshr_bit.mp hbit
        obtain ⟨q, hq, cq, eq⟩ := pa_selectors_row_refines s hs
          (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 34#usize lvl) 16#usize) (by rw [hrow0_val]; omega)
        obtain ⟨er, her, cer, eer⟩ := pa_empty_root_refines lvl (by omega)
        obtain ⟨acc1, hacc1, cacc1, eacc1⟩ := pa_add_digest_binding_empty_right_refines acc q oz lvlFin er
          cacc cq hoz cer eer
        refine ⟨acc1, ?_, cacc1, ?_⟩
        · simp only [hbit, ↓reduceIte, lift, bind_tc_eq, hq, her, hrate, hacc1, bind_ok]
        · funext j
          rw [eacc1 j]
          simp only [R0P.digestRow, R0P.digestStart, R0P.digestTarget, if_pos hbitM, eq]
          have hrow_eq : (⟨(Std.Usize.wrapping_mul (Std.Usize.wrapping_add 34#usize lvl) 16#usize).val, by rw [hrow0_val]; omega⟩ : Fin 1024) =
              R0P.g2Row ⟨34 + lvlFin.val, by omega⟩ 0 := by
            apply Fin.ext; simp [R0P.g2Row, hrow0_val, lvlFin]; omega
          rw [hrow_eq]; rfl
      · have hbitM : ¬R0P.digestBitZero pubM lvlFin := fun h => hbit (hshr_bit.mpr h)
        obtain ⟨q, hq, cq, eq⟩ := pa_selectors_row_refines s hs
          (Std.Usize.wrapping_add (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 34#usize lvl) 16#usize) 12#usize)
          (by rw [hrow12_val]; omega)
        have hidx_f := array_index_usize_eq p.transition.live_snapshot.frontier lvl (by scalar_tac)
        obtain ⟨acc1, hacc1, cacc1, eacc1⟩ := pa_add_digest_binding_plain_refines acc q oz 0#usize (by scalar_tac)
          (p.transition.live_snapshot.frontier.val[lvl.val]'(by rw [p.transition.live_snapshot.frontier.property]; scalar_tac))
          cacc cq hoz (cp.frontier lvlFin)
        refine ⟨acc1, ?_, cacc1, ?_⟩
        · simp only [hbit, ↓reduceIte, lift, bind_tc_eq, hq, hidx_f, hacc1, bind_ok]
        · funext j
          rw [eacc1 j]
          simp only [R0P.digestRow, R0P.digestStart, R0P.digestTarget, if_neg hbitM, eq]
          have hrow_eq : (⟨(Std.Usize.wrapping_add (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 34#usize lvl) 16#usize) 12#usize).val,
                by rw [hrow12_val]; omega⟩ : Fin 1024) =
              R0P.g2Row ⟨34 + lvlFin.val, by omega⟩ 12 := by
            apply Fin.ext; simp [R0P.g2Row, hrow12_val, lvlFin]; omega
          have hft_eq : AspisRefine.Semantic.semanticDigest
              (p.transition.live_snapshot.frontier.val[lvl.val]'(by rw [p.transition.live_snapshot.frontier.property]; scalar_tac)) =
              pubM.snapshotFrontier lvlFin := by
            funext l
            simp [pubM, AspisRefine.Semantic.semanticPublic, trSemanticPublic, trLatePublic, trLiveSnapshot,
              AspisRefine.Semantic.semanticDigest, AspisRefine.Semantic.arrayAt, lvlFin]
          rw [hrow_eq, hft_eq]; rfl
    obtain ⟨acc1, hacc1, cacc1, eacc1⟩ := hstep_dig
    have hsh1_val : (Std.U32.wrapping_add shift 1#u32).val = lvl.val + 1 := by
      rw [Std.U32.wrapping_add, UScalar.wrapping_add_val_eq, hsh, show (1#u32).val = 1 from rfl]
      apply Nat.mod_eq_of_lt
      rw [UScalar.size]
      have h21 : (21#u32).val < 2 ^ UScalarTy.U32.numBits := (21#u32).hBounds
      rw [show (21#u32).val = 21 from rfl] at h21
      omega
    obtain ⟨out, hout, cout, eout⟩ := ih t
      (Std.U32.wrapping_add shift 1#u32) (by omega)
      (by rw [et]; exact hsh1_val) acc1 cacc1
    refine ⟨out, ?_, cout, ?_⟩
    · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop
      rw [loop.eq_1]
      have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop.body
          oz s p.transition.live_snapshot { start := lvl, «end» := 20#usize } acc shift =
          ok (.cont ({ start := t, «end» := 20#usize },
            acc1, Std.U32.wrapping_add shift 1#u32)) := by
        unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop.body
        rw [hnext]
        simp only [lift, bind_ok] at hacc1 ⊢
        simp [hacc1]
      simp only [hbody, bind_ok]; exact hout
    · have hlen_f : lvl.val < (List.ofFn R0P.DigestKey.frontier).length := by simp; omega
      have hdrop : (List.ofFn R0P.DigestKey.frontier).drop lvl.val =
          R0P.DigestKey.frontier lvlFin :: (List.ofFn R0P.DigestKey.frontier).drop (lvl.val + 1) := by
        rw [List.drop_eq_getElem_cons hlen_f, List.getElem_ofFn]
      rw [hdrop, List.foldl_cons, ← eacc1, ← et]
      exact eout

theorem pa_public_digest_lanes_refines
    (p : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (cp : CanonSemanticPublic p)
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (ho : CanonOpenings o) (hs : CanonSelectors s) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 8#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes p o s = ok out ∧
      (∀ j : Fin 8, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) ∧
      (∀ j : Fin 8,
        PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) =
          R0P.publicDigestLanes
            (AspisRefine.Semantic.semanticPublic (trSemanticPublic p))
            (AspisRefine.Semantic.semanticOpenings (trOpenings o))
            (R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s))) j) := by
  have h56 : Std.Usize.wrapping_add (Std.Usize.wrapping_mul 56#usize 16#usize) 11#usize = 907#usize := by
    apply UScalar.eq_of_val_eq
    have hm := usize_wrapping_mul_val 56#usize 16#usize (by scalar_tac)
    rw [usize_wrapping_add_val _ _ (by rw [hm]; scalar_tac), hm]; scalar_tac
  have h26 : Std.Usize.wrapping_add (Std.Usize.wrapping_mul 26#usize 16#usize) 11#usize = 427#usize := by
    apply UScalar.eq_of_val_eq
    have hm := usize_wrapping_mul_val 26#usize 16#usize (by scalar_tac)
    rw [usize_wrapping_add_val _ _ (by rw [hm]; scalar_tac), hm]; scalar_tac
  have h29 : Std.Usize.wrapping_add (Std.Usize.wrapping_mul 29#usize 16#usize) 11#usize = 475#usize := by
    apply UScalar.eq_of_val_eq
    have hm := usize_wrapping_mul_val 29#usize 16#usize (by scalar_tac)
    rw [usize_wrapping_add_val _ _ (by rw [hm]; scalar_tac), hm]; scalar_tac
  have h32 : Std.Usize.wrapping_add (Std.Usize.wrapping_mul 32#usize 16#usize) 11#usize = 523#usize := by
    apply UScalar.eq_of_val_eq
    have hm := usize_wrapping_mul_val 32#usize 16#usize (by scalar_tac)
    rw [usize_wrapping_add_val _ _ (by rw [hm]; scalar_tac), hm]; scalar_tac
  have h53 : Std.Usize.wrapping_add (Std.Usize.wrapping_mul 53#usize 16#usize) 11#usize = 859#usize := by
    apply UScalar.eq_of_val_eq
    have hm := usize_wrapping_mul_val 53#usize 16#usize (by scalar_tac)
    rw [usize_wrapping_add_val _ _ (by rw [hm]; scalar_tac), hm]; scalar_tac
  have cz8 : ∀ j : Fin 8, PVQM31.CanonQM31
      ((Array.repeat 8#usize ProverAspis.aspis_core.field.QM31.ZERO).val[j.val]'(by
        rw [(Array.repeat 8#usize ProverAspis.aspis_core.field.QM31.ZERO).property]; exact j.isLt)) := by
    intro j; simp only [Array.repeat, Array.from_val, List.getElem_replicate]; exact canon_qm31_zero
  obtain ⟨q0, hq0, cq0, eq0⟩ := pa_selectors_row_refines s hs 907#usize (by scalar_tac)
  obtain ⟨d1, hd1, cd1, ed1⟩ := pa_add_digest_binding_plain_refines
    (Array.repeat 8#usize ProverAspis.aspis_core.field.QM31.ZERO) q0 o.z 0#usize (by scalar_tac)
    p.anchor cz8 cq0 ho.1 cp.anchor
  obtain ⟨q1, hq1, cq1, eq1⟩ := pa_selectors_row_refines s hs 427#usize (by scalar_tac)
  obtain ⟨d2, hd2, cd2, ed2⟩ := pa_add_digest_binding_plain_refines d1 q1 o.z 0#usize (by scalar_tac)
    p.nullifier cd1 cq1 ho.1 cp.nullifier
  let pubM := AspisRefine.Semantic.semanticPublic (trSemanticPublic p)
  let selM := R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s))
  let ozM := fun l : Fin 16 => PVQM31.absQM31 (o.z.val[l.val]'(by rw [o.z.property]; exact l.isLt))
  let stepKey := fun (acc : R0P.Digest QM31Exact) (key : R0P.DigestKey) =>
    R0P.digestAddBinding acc (selM (R0P.digestRow pubM key)) ozM (R0P.digestStart pubM key) (R0P.digestTarget pubM key)
  have hd3_ex : ∃ d3 : Array ProverAspis.aspis_core.field.QM31 8#usize,
      (match p.recipient with
        | none => ok d2
        | some recipient => do
            let i4 ← lift (Std.Usize.wrapping_mul 29#usize 16#usize)
            let i5 ← lift (Std.Usize.wrapping_add i4 11#usize)
            let q2 ← ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s i5
            ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding
              d2 q2 o.z 0#usize recipient false) = ok d3 ∧
      (∀ j : Fin 8, PVQM31.CanonQM31 (d3.val[j.val]'(by rw [d3.property]; exact j.isLt))) ∧
      (fun j : Fin 8 => PVQM31.absQM31 (d3.val[j.val]'(by rw [d3.property]; exact j.isLt))) =
        (match pubM.recipient with | none => [] | some _ => [R0P.DigestKey.recipient]).foldl stepKey
          (fun j : Fin 8 => PVQM31.absQM31 (d2.val[j.val]'(by rw [d2.property]; exact j.isLt))) := by
    cases hrec : p.recipient with
    | none =>
      refine ⟨d2, rfl, cd2, ?_⟩
      have : pubM.recipient = none := by simp [pubM, AspisRefine.Semantic.semanticPublic, trSemanticPublic, hrec]
      rw [this]; rfl
    | some r =>
      obtain ⟨q2, hq2, cq2, eq2⟩ := pa_selectors_row_refines s hs 475#usize (by scalar_tac)
      obtain ⟨d3, hd3, cd3, ed3⟩ := pa_add_digest_binding_plain_refines d2 q2 o.z 0#usize (by scalar_tac)
        r cd2 cq2 ho.1 (cp.recipient r hrec)
      refine ⟨d3, by simp [lift, h29, hq2, hd3], cd3, ?_⟩
      have hpub_r : pubM.recipient = some (AspisRefine.Semantic.semanticDigest r) := by
        simp [pubM, AspisRefine.Semantic.semanticPublic, trSemanticPublic, hrec]
      rw [hpub_r]
      funext j; rw [ed3 j]
      simp only [List.foldl_cons, List.foldl_nil, stepKey, R0P.digestRow, R0P.digestStart, R0P.digestTarget,
        hpub_r, Option.getD_some, eq2]
      rfl
  obtain ⟨d3, hd3, cd3, ed3⟩ := hd3_ex
  obtain ⟨q2, hq2, cq2, eq2⟩ := pa_selectors_row_refines s hs 523#usize (by scalar_tac)
  obtain ⟨d4, hd4, cd4, ed4⟩ := pa_add_digest_binding_plain_refines d3 q2 o.z 0#usize (by scalar_tac)
    p.change cd3 cq2 ho.1 cp.change
  obtain ⟨d5, hd5, cd5, ed5⟩ := pa_public_digest_lanes_loop_refines p cp o.z s ho.1 hs
    20 0#usize 0#u32 rfl rfl d4 cd4
  obtain ⟨q3, hq3, cq3, eq3⟩ := pa_selectors_row_refines s hs 859#usize (by scalar_tac)
  obtain ⟨d6, hd6, cd6, ed6⟩ := pa_add_digest_binding_plain_refines d5 q3 o.z 0#usize (by scalar_tac)
    p.transition.candidate_afterstate.next_root cd5 cq3 ho.1 cp.next_root
  obtain ⟨carry, hcarry, bcarry, ecarry⟩ := pa_bounded_append_carry_refines p.transition.live_snapshot.next_pair_index
  have hd7_ex : ∃ d7 : Array ProverAspis.aspis_core.field.QM31 8#usize,
      (if carry < 20#usize then do
          let i8 ← lift (Std.Usize.wrapping_add 33#usize carry)
          let i9 ← lift (Std.Usize.wrapping_mul i8 16#usize)
          let i10 ← lift (Std.Usize.wrapping_add i9 11#usize)
          let q4 ← ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row s i10
          let a ← Array.index_usize p.transition.candidate_afterstate.next_frontier carry
          ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding
            d6 q4 o.z 0#usize a false
       else ok d6) = ok d7 ∧
      (∀ j : Fin 8, PVQM31.CanonQM31 (d7.val[j.val]'(by rw [d7.property]; exact j.isLt))) ∧
      (fun j : Fin 8 => PVQM31.absQM31 (d7.val[j.val]'(by rw [d7.property]; exact j.isLt))) =
        (if R0P.digestCarry pubM.nextPairIndex < 20 then [R0P.DigestKey.carry] else []).foldl stepKey
          (fun j : Fin 8 => PVQM31.absQM31 (d6.val[j.val]'(by rw [d6.property]; exact j.isLt))) := by
    have hlt_iff : (carry < 20#usize) ↔ R0P.digestCarry pubM.nextPairIndex < 20 := by
      have : pubM.nextPairIndex = p.transition.live_snapshot.next_pair_index.val := rfl
      rw [this, ← ecarry]; constructor <;> intro h <;> scalar_tac
    by_cases hc20 : carry < 20#usize
    · have hcM : R0P.digestCarry pubM.nextPairIndex < 20 := hlt_iff.mp hc20
      have hcval : carry.val < 20 := by scalar_tac
      have hi10_val : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 33#usize carry) 16#usize) 11#usize).val =
          (33 + carry.val) * 16 + 11 := by
        have h1 := usize_wrapping_add_val 33#usize carry (by scalar_tac)
        have h2 := usize_wrapping_mul_val (Std.Usize.wrapping_add 33#usize carry) 16#usize (by rw [h1]; scalar_tac)
        rw [usize_wrapping_add_val _ _ (by rw [h2, h1]; scalar_tac), h2, h1]; scalar_tac
      obtain ⟨q4, hq4, cq4, eq4⟩ := pa_selectors_row_refines s hs
        (Std.Usize.wrapping_add (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 33#usize carry) 16#usize) 11#usize)
        (by rw [hi10_val]; omega)
      have hidx_nf := array_index_usize_eq p.transition.candidate_afterstate.next_frontier carry hcval
      obtain ⟨d7, hd7, cd7, ed7⟩ := pa_add_digest_binding_plain_refines d6 q4 o.z 0#usize (by scalar_tac)
        (p.transition.candidate_afterstate.next_frontier.val[carry.val]'(by rw [p.transition.candidate_afterstate.next_frontier.property]; exact hcval))
        cd6 cq4 ho.1 (cp.next_frontier ⟨carry.val, hcval⟩)
      refine ⟨d7, by simp [hc20, lift, hq4, hidx_nf, hd7], cd7, ?_⟩
      rw [if_pos hcM]
      funext j; rw [ed7 j]
      simp only [List.foldl_cons, List.foldl_nil, stepKey, R0P.digestRow, R0P.digestStart, R0P.digestTarget,
        dif_pos hcM, eq4]
      have hrow_eq : (⟨(Std.Usize.wrapping_add (Std.Usize.wrapping_mul (Std.Usize.wrapping_add 33#usize carry) 16#usize) 11#usize).val,
            by rw [hi10_val]; omega⟩ : Fin 1024) =
          R0P.g2Row ⟨33 + R0P.digestCarry pubM.nextPairIndex, by have := R0P.digest_carry_le pubM.nextPairIndex; omega⟩ 11 := by
        apply Fin.ext
        have : R0P.digestCarry pubM.nextPairIndex = carry.val := ecarry.symm
        simp [R0P.g2Row, hi10_val, this]; omega
      have hnf_eq : AspisRefine.Semantic.semanticDigest
          (p.transition.candidate_afterstate.next_frontier.val[carry.val]'(by rw [p.transition.candidate_afterstate.next_frontier.property]; exact hcval)) =
          pubM.nextFrontier ⟨R0P.digestCarry pubM.nextPairIndex, hcM⟩ := by
        have hfin : (⟨R0P.digestCarry pubM.nextPairIndex, hcM⟩ : Fin 20) = ⟨carry.val, hcval⟩ := Fin.ext ecarry.symm
        rw [hfin]
        funext l
        simp [pubM, AspisRefine.Semantic.semanticPublic, trSemanticPublic, trLatePublic, trAfterstate,
          AspisRefine.Semantic.semanticDigest, AspisRefine.Semantic.arrayAt]
      rw [hrow_eq, hnf_eq]; rfl
    · have hcM : ¬(R0P.digestCarry pubM.nextPairIndex < 20) := fun h => hc20 (hlt_iff.mpr h)
      refine ⟨d6, by simp [hc20], cd6, by rw [if_neg hcM]; rfl⟩
  obtain ⟨d7, hd7, cd7, ed7⟩ := hd7_ex
  refine ⟨d7, ?_, cd7, ?_⟩
  · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes
    simp only [lift, bind_ok] at hd3 hd7 ⊢
    have htail : (do
        let q3 ← s.row ((Std.Usize.wrapping_mul 53#usize 16#usize).wrapping_add 11#usize)
        let digests6 ← ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding
          d5 q3 o.z 0#usize p.transition.candidate_afterstate.next_root false
        let carry ← ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry
          p.transition.live_snapshot.next_pair_index
        if carry < 20#usize then do
          let q4 ← s.row (((Std.Usize.wrapping_add 33#usize carry).wrapping_mul 16#usize).wrapping_add 11#usize)
          let a ← p.transition.candidate_afterstate.next_frontier.index_usize carry
          ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding
            digests6 q4 o.z 0#usize a false
        else ok digests6) = ok d7 := by
      rw [h53, hq3, bind_ok, hd6, bind_ok, hcarry, bind_ok]; exact hd7
    rw [h56, hq0, bind_ok, hd1, bind_ok, h26, hq1, bind_ok, hd2, bind_ok]
    cases hrec : p.recipient
    · simp only [hrec] at hd3 ⊢
      have h23 : d2 = d3 := ok_inj_l hd3
      subst h23
      simp only [h32, hq2, hd4, hd5, bind_ok]
      exact htail
    · rename_i r
      simp only [hrec] at hd3 ⊢
      have h3' : (do
          let q2 ← s.row ((Std.Usize.wrapping_mul 29#usize 16#usize).wrapping_add 11#usize)
          ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding
            d2 q2 o.z 0#usize r false) = ok d3 := hd3
      simp only [h3', h32, hq2, hd4, hd5, bind_ok]
      exact htail
  · intro j
    have hfun : (fun l : Fin 8 => PVQM31.absQM31 (d7.val[l.val]'(by rw [d7.property]; exact l.isLt))) =
        R0P.publicDigestLanes pubM (AspisRefine.Semantic.semanticOpenings (trOpenings o)) selM := by
      have hoz_eq : (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z = ozM := by
        funext l; simp [ozM, AspisRefine.Semantic.semanticOpenings, trOpenings, AspisRefine.Semantic.arrayAt,
          mapArray_val, absQM31_tr]
      have hd1_eq : (fun l : Fin 8 => PVQM31.absQM31 (d1.val[l.val]'(by rw [d1.property]; exact l.isLt))) =
          stepKey (fun _ => 0) .anchor := by
        funext l; rw [ed1 l]
        have hz0 : (fun l' : Fin 8 => PVQM31.absQM31
            ((Array.repeat 8#usize ProverAspis.aspis_core.field.QM31.ZERO).val[l'.val]'(by
              rw [(Array.repeat 8#usize ProverAspis.aspis_core.field.QM31.ZERO).property]; exact l'.isLt))) = fun _ => 0 := by
          funext l'; simp only [Array.repeat, Array.from_val, List.getElem_replicate, abs_qm31_zero]
        rw [hz0]
        simp [stepKey, selM, ozM, R0P.digestRow, R0P.digestStart, R0P.digestTarget, eq0,
          pubM, AspisRefine.Semantic.semanticPublic, trSemanticPublic]
      have hd2_eq : (fun l : Fin 8 => PVQM31.absQM31 (d2.val[l.val]'(by rw [d2.property]; exact l.isLt))) =
          stepKey (fun l : Fin 8 => PVQM31.absQM31 (d1.val[l.val]'(by rw [d1.property]; exact l.isLt))) .nullifier := by
        funext l; rw [ed2 l]; simp [stepKey, selM, ozM, R0P.digestRow, R0P.digestStart, R0P.digestTarget, eq1,
          pubM, AspisRefine.Semantic.semanticPublic, trSemanticPublic]
      have hd4_eq : (fun l : Fin 8 => PVQM31.absQM31 (d4.val[l.val]'(by rw [d4.property]; exact l.isLt))) =
          stepKey (fun l : Fin 8 => PVQM31.absQM31 (d3.val[l.val]'(by rw [d3.property]; exact l.isLt))) .change := by
        funext l; rw [ed4 l]; simp [stepKey, selM, ozM, R0P.digestRow, R0P.digestStart, R0P.digestTarget, eq2,
          pubM, AspisRefine.Semantic.semanticPublic, trSemanticPublic]
      have hd5_eq : (fun l : Fin 8 => PVQM31.absQM31 (d5.val[l.val]'(by rw [d5.property]; exact l.isLt))) =
          (List.ofFn R0P.DigestKey.frontier).foldl stepKey
            (fun l : Fin 8 => PVQM31.absQM31 (d4.val[l.val]'(by rw [d4.property]; exact l.isLt))) := by
        simpa [List.drop_zero] using ed5
      have hd6_eq : (fun l : Fin 8 => PVQM31.absQM31 (d6.val[l.val]'(by rw [d6.property]; exact l.isLt))) =
          stepKey (fun l : Fin 8 => PVQM31.absQM31 (d5.val[l.val]'(by rw [d5.property]; exact l.isLt))) .nextRoot := by
        funext l; rw [ed6 l]; simp [stepKey, selM, ozM, R0P.digestRow, R0P.digestStart, R0P.digestTarget, eq3,
          pubM, AspisRefine.Semantic.semanticPublic, trSemanticPublic, trLatePublic, trAfterstate]
      unfold R0P.publicDigestLanes R0P.digestKeys
      rw [hoz_eq]
      have hstep_eq : (fun acc key => R0P.digestAddBinding acc (selM (R0P.digestRow pubM key)) ozM
          (R0P.digestStart pubM key) (R0P.digestTarget pubM key)) = stepKey := rfl
      rw [hstep_eq]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ed7, hd6_eq, hd5_eq, hd4_eq, ed3, hd2_eq, hd1_eq]
      generalize stepKey = F
      cases pubM.recipient <;> by_cases hcm : R0P.digestCarry pubM.nextPairIndex < 20 <;>
        simp only [hcm, ↓reduceIte, List.foldl_cons, List.foldl_nil]
    exact congrFun hfun j

private theorem packedWindow_digest_84
    (p : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (o : AspisX1.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (s : AspisX1.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (j : Nat) :
    AspisRefine.Semantic.packedWindow
      (List.ofFn (R0P.publicDigestLanes (AspisRefine.Semantic.semanticPublic p)
        (AspisRefine.Semantic.semanticOpenings o)
        (R0P.copySelectorRow (AspisRefine.Semantic.absSelectors s)))) 84 j =
    (if j = 21 then AspisRefine.Semantic.semanticDigestGroup p o s 0 else 0) +
    (if j = 22 then AspisRefine.Semantic.semanticDigestGroup p o s 1 else 0) := by
  by_cases h21 : j = 21
  · subst h21
    simp only [↓reduceIte, show ¬(21 = 22) from by omega, add_zero]
    unfold AspisRefine.Semantic.packedWindow AspisRefine.Semantic.semanticDigestGroup
    congr 1; funext k
    have hk : 84 ≤ 4 * 21 + k.val := by omega
    have hlt : 4 * 21 + k.val - 84 < (List.ofFn (R0P.publicDigestLanes (AspisRefine.Semantic.semanticPublic p)
        (AspisRefine.Semantic.semanticOpenings o)
        (R0P.copySelectorRow (AspisRefine.Semantic.absSelectors s)))).length := by
      simp only [List.length_ofFn]; have := k.isLt; omega
    simp only [hk, ↓reduceIte, List.getElem?_eq_getElem hlt, List.getElem_ofFn, Option.getD_some]
    congr 1; apply Fin.ext; dsimp; omega
  · by_cases h22 : j = 22
    · subst h22
      simp only [h21, ↓reduceIte, zero_add]
      unfold AspisRefine.Semantic.packedWindow AspisRefine.Semantic.semanticDigestGroup
      congr 1; funext k
      have hk : 84 ≤ 4 * 22 + k.val := by omega
      have hlt : 4 * 22 + k.val - 84 < (List.ofFn (R0P.publicDigestLanes (AspisRefine.Semantic.semanticPublic p)
          (AspisRefine.Semantic.semanticOpenings o)
          (R0P.copySelectorRow (AspisRefine.Semantic.absSelectors s)))).length := by
        simp only [List.length_ofFn]; have := k.isLt; omega
      simp only [hk, ↓reduceIte, List.getElem?_eq_getElem hlt, List.getElem_ofFn, Option.getD_some]
      congr 1; apply Fin.ext; dsimp; omega
    · simp only [h21, h22, ↓reduceIte, add_zero]
      unfold AspisRefine.Semantic.packedWindow R0P.poseidonPackingFormula
      have hzero : ∀ k : Fin 4,
          (if 84 ≤ 4 * j + k.val then
            ((List.ofFn (R0P.publicDigestLanes (AspisRefine.Semantic.semanticPublic p)
              (AspisRefine.Semantic.semanticOpenings o)
              (R0P.copySelectorRow (AspisRefine.Semantic.absSelectors s))))[4 * j + k.val - 84]?).getD 0
           else 0) = 0 := by
        intro k
        split_ifs with h
        · have hge : 8 ≤ 4 * j + k.val - 84 := by have := k.isLt; omega
          rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; omega)]; rfl
        · rfl
      simp only [hzero]; simp [R0P.poseidonPackingFormula]

/-! ## 7. Main `semantic_packed` Refinement & Cross-Emission Equivalence -/

theorem pa_semantic_packed_refines
    (p : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (cp : CanonSemanticPublic p) (hfee : p.fee_amount.val < 2 ^ 30)
    (ho : CanonOpenings o) (hs : CanonSelectors s) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 24#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_packed p o s = ok out ∧
      (∀ j : Fin 24, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) ∧
      (∀ j : Fin 24,
        PVQM31.absQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) =
          AspisRefine.Semantic.semanticPackedValue (trSemanticPublic p) (trOpenings o) (trSelectors s) j.val) := by
  let zero24 := Array.repeat 24#usize ProverAspis.aspis_core.field.QM31.ZERO
  have cz24 : ∀ j : Fin 24, PVQM31.CanonQM31 (zero24.val[j.val]'(by rw [zero24.property]; exact j.isLt)) := by
    intro j; simp only [zero24, Array.repeat, Array.from_val, List.getElem_replicate]; exact canon_qm31_zero
  have cfee : PVQM31.CanonM31 p.fee_amount := by
    change p.fee_amount.val < 2147483647
    have : (2 : Nat) ^ 30 = 1073741824 := rfl
    omega
  obtain ⟨pk1, hpk1, cpk1, epk1⟩ := pa_add_schedule_lanes_refines p o s zero24 ho hs cz24
  obtain ⟨pk2, hpk2, cpk2, epk2⟩ := pa_add_path_lanes_refines o s pk1 ho hs cpk1
  obtain ⟨pk3, hpk3, cpk3, epk3⟩ := pa_add_value_lanes_refines p.fee_amount cfee o s pk2 ho hs cpk2
  obtain ⟨pk4, hpk4, cpk4, epk4⟩ := pa_add_occupancy_lanes_refines p o s pk3 ho hs cpk3
  obtain ⟨dig, hdig, cdig, edig⟩ := pa_public_digest_lanes_refines p cp o s ho hs
  obtain ⟨pk5, hpk5, cpk5, epk5⟩ :=
    pa_add_preweighted_refines dig pk4 84#usize (by scalar_tac) (by scalar_tac) cdig cpk4
  -- Scalar lanes finish
  obtain ⟨q1, hq1, cq1, eq1⟩ := pa_sem_lift_m31_refines p.asset_id cp.asset_id
  obtain ⟨adiff, hadiff, cadiff, eadiff⟩ := pa_qm31_sub_refines
    (o.z.val[1]'(by rw [o.z.property]; scalar_tac)) q1 (ho.1 1) cq1
  have h44 : Std.Usize.wrapping_add (Std.Usize.wrapping_mul 2#usize 16#usize) 12#usize = 44#usize := by
    apply UScalar.eq_of_val_eq
    have hm := usize_wrapping_mul_val 2#usize 16#usize (by scalar_tac)
    rw [usize_wrapping_add_val _ _ (by rw [hm]; scalar_tac), hm]; scalar_tac
  have h508 : Std.Usize.wrapping_add (Std.Usize.wrapping_mul 31#usize 16#usize) 12#usize = 508#usize := by
    apply UScalar.eq_of_val_eq
    have hm := usize_wrapping_mul_val 31#usize 16#usize (by scalar_tac)
    rw [usize_wrapping_add_val _ _ (by rw [hm]; scalar_tac), hm]; scalar_tac
  have h460 : Std.Usize.wrapping_add (Std.Usize.wrapping_mul 28#usize 16#usize) 12#usize = 460#usize := by
    apply UScalar.eq_of_val_eq
    have hm := usize_wrapping_mul_val 28#usize 16#usize (by scalar_tac)
    rw [usize_wrapping_add_val _ _ (by rw [hm]; scalar_tac), hm]; scalar_tac
  have hvb : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK = 63#usize := by
    simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.VALUE_AUXILIARY_BLOCK]
  have h1010 : Std.Usize.wrapping_add (Std.Usize.wrapping_mul 16#usize 63#usize) 2#usize = 1010#usize := by
    apply UScalar.eq_of_val_eq
    have hm := usize_wrapping_mul_val 16#usize 63#usize (by scalar_tac)
    rw [usize_wrapping_add_val _ _ (by rw [hm]; scalar_tac), hm]; scalar_tac
  obtain ⟨r44, hr44, cr44, er44⟩ := pa_selectors_row_refines s hs 44#usize (by scalar_tac)
  obtain ⟨in_a, hin_a, cin_a, ein_a⟩ := pa_qm31_mul_refines r44 adiff cr44 cadiff
  obtain ⟨r508, hr508, cr508, er508⟩ := pa_selectors_row_refines s hs 508#usize (by scalar_tac)
  obtain ⟨out_s, hout_s, cout_s, eout_s⟩ := pa_qm31_mul_refines r508 adiff cr508 cadiff
  obtain ⟨r460, hr460, cr460, er460⟩ := pa_selectors_row_refines s hs 460#usize (by scalar_tac)
  obtain ⟨pt_t, hpt_t, cpt_t, ept_t⟩ := pa_qm31_mul_refines r460 adiff cr460 cadiff
  let wval := core.option.Option.unwrap_or p.withdrawal_amount 0#u32
  obtain ⟨r1010, hr1010, cr1010, er1010⟩ := pa_selectors_row_refines s hs 1010#usize (by scalar_tac)
  obtain ⟨q7, hq7, cq7, eq7⟩ := pa_sem_lift_m31_refines wval cp.withdrawal_amount
  obtain ⟨q8, hq8, cq8, eq8⟩ := pa_qm31_sub_refines
    (o.z.val[10]'(by rw [o.z.property]; scalar_tac)) q7 (ho.1 10) cq7
  obtain ⟨wt, hwt, cwt, ewt⟩ := pa_qm31_mul_refines r1010 q8 cr1010 cq8
  -- `scalar_lanes`
  have hsc : ∃ sc : Array ProverAspis.aspis_core.field.QM31 2#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes
        p.variant (core.option.Option.is_some p.withdrawal_amount) in_a out_s pt_t wt = ok sc ∧
      (∀ j : Fin 2, PVQM31.CanonQM31 (sc.val[j.val]'(by rw [sc.property]; exact j.isLt))) ∧
      List.ofFn (fun j : Fin 2 => PVQM31.absQM31 (sc.val[j.val]'(by rw [sc.property]; exact j.isLt))) =
        R0P.assetScalarLanes
          (AspisRefine.Semantic.absVariant (trCompiledVariant p.variant))
          (core.option.Option.is_some p.withdrawal_amount)
          (PVQM31.absQM31 in_a) (PVQM31.absQM31 out_s) (PVQM31.absQM31 pt_t) (PVQM31.absQM31 wt) := by
    cases p.variant with
    | PrivateTransfer =>
      obtain ⟨os1, hos1, cos1, eos1⟩ := pa_qm31_add_refines out_s pt_t cout_s cpt_t
      refine ⟨Array.make 2#usize [in_a, os1],
        by simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes, hos1],
        fun j => by fin_cases j <;> simp [Array.make, Array.from_val, cin_a, cos1],
        by simp [List.ofFn_succ, List.ofFn_zero, Array.make, Array.from_val, eos1,
          trCompiledVariant, AspisRefine.Semantic.absVariant, R0P.assetScalarLanes]⟩
    | Withdrawal =>
      cases hwp : core.option.Option.is_some p.withdrawal_amount with
      | true =>
        obtain ⟨os1, hos1, cos1, eos1⟩ := pa_qm31_add_refines out_s wt cout_s cwt
        refine ⟨Array.make 2#usize [in_a, os1],
          by simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes, hwp, hos1],
          fun j => by fin_cases j <;> simp [Array.make, Array.from_val, cin_a, cos1],
          by simp [List.ofFn_succ, List.ofFn_zero, Array.make, Array.from_val, eos1,
            trCompiledVariant, AspisRefine.Semantic.absVariant, R0P.assetScalarLanes]⟩
      | false =>
        refine ⟨Array.make 2#usize [in_a, out_s],
          by simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.scalar_lanes, hwp],
          fun j => by fin_cases j <;> simp [Array.make, Array.from_val, cin_a, cout_s],
          by simp [List.ofFn_succ, List.ofFn_zero, Array.make, Array.from_val,
            trCompiledVariant, AspisRefine.Semantic.absVariant, R0P.assetScalarLanes]⟩
  obtain ⟨sc, hsc_ok, csc, esc⟩ := hsc
  obtain ⟨out, hout, cout, eout⟩ :=
    pa_add_preweighted_refines sc pk5 92#usize (by scalar_tac) (by scalar_tac) csc cpk5
  refine ⟨out, ?_, cout, ?_⟩
  · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_packed
    have hiz1 := array_index_usize_eq o.z 1#usize (by scalar_tac)
    have hiz10 := array_index_usize_eq o.z 10#usize (by scalar_tac)
    simp only [show (1#usize).val = 1 from rfl, show (10#usize).val = 10 from rfl] at hiz1 hiz10
    dsimp only [zero24] at hpk1
    dsimp only [wval] at hq7
    simp only [lift, bind_tc_eq, hpk1, hpk2, hpk3, hpk4, hdig, hpk5, hiz1, hq1, hadiff,
      h44, hr44, hin_a, h508, hr508, hout_s, h460, hr460, hpt_t, hvb, h1010, hr1010,
      hiz10, hq7, hq8, hwt, hsc_ok, hout, bind_ok]
  · intro j
    rw [eout j, epk5 j, epk4 j, epk3 j, epk2 j, epk1 j]
    have hz0 : PVQM31.absQM31 (zero24.val[j.val]'(by rw [zero24.property]; exact j.isLt)) = 0 := by
      simp only [zero24, Array.repeat, Array.from_val, List.getElem_replicate, abs_qm31_zero]
    rw [hz0, zero_add]
    have hdig_list : (List.ofFn fun i : Fin (8#usize).val => PVQM31.absQM31 (dig.val[i.val]'(by rw [dig.property]; exact i.isLt))) =
        List.ofFn (R0P.publicDigestLanes
          (AspisRefine.Semantic.semanticPublic (trSemanticPublic p))
          (AspisRefine.Semantic.semanticOpenings (trOpenings o))
          (R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)))) := by
      congr 1; funext i; exact edig i
    have hsc_list : (List.ofFn fun i : Fin (2#usize).val => PVQM31.absQM31 (sc.val[i.val]'(by rw [sc.property]; exact i.isLt))) =
        R0P.assetScalarLanes
          (AspisRefine.Semantic.absVariant (trCompiledVariant p.variant))
          (core.option.Option.is_some p.withdrawal_amount)
          (PVQM31.absQM31 in_a) (PVQM31.absQM31 out_s) (PVQM31.absQM31 pt_t) (PVQM31.absQM31 wt) := esc
    rw [show (84#usize).val = 84 from rfl, show (92#usize).val = 92 from rfl]
    rw [hdig_list, packedWindow_digest_84 (trSemanticPublic p) (trOpenings o) (trSelectors s) j.val, hsc_list]
    rw [ein_a, eout_s, ept_t, ewt, eadiff, eq1, eq8, eq7, er44, er508, er460, er1010]
    unfold AspisRefine.Semantic.semanticPackedValue
    dsimp only
    have hoz1 : (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 1 =
        PVQM31.absQM31 (o.z.val[1]'(by rw [o.z.property]; scalar_tac)) := by
      simp [AspisRefine.Semantic.semanticOpenings, trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, absQM31_tr]
    have hoz10 : (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 10 =
        PVQM31.absQM31 (o.z.val[10]'(by rw [o.z.property]; scalar_tac)) := by
      simp [AspisRefine.Semantic.semanticOpenings, trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, absQM31_tr]
    rw [← hoz1, ← hoz10]
    have htr_asset : (trSemanticPublic p).asset_id = p.asset_id := rfl
    have htr_wa : (trSemanticPublic p).withdrawal_amount = p.withdrawal_amount := rfl
    have htr_fee : (trSemanticPublic p).fee_amount = p.fee_amount := rfl
    have htr_var : (trSemanticPublic p).variant = trCompiledVariant p.variant := rfl
    rw [htr_asset, htr_wa, htr_fee, htr_var, AspisRefine.Semantic.feePartialRange_model]
    dsimp only [wval]
    have hfin44 : (⟨(44#usize).val, by scalar_tac⟩ : Fin 1024) = 44 := rfl
    have hfin508 : (⟨(508#usize).val, by scalar_tac⟩ : Fin 1024) = 508 := rfl
    have hfin460 : (⟨(460#usize).val, by scalar_tac⟩ : Fin 1024) = 460 := rfl
    have hfin1010 : (⟨(1010#usize).val, by scalar_tac⟩ : Fin 1024) = 1010 := rfl
    simp only [hfin44, hfin508, hfin460, hfin1010]
    have hsc_in : ((AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 1 -
        AspisRefine.Semantic.semanticBase p.asset_id) *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 44 =
        (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 1 *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 44 -
        AspisRefine.Semantic.semanticBase p.asset_id *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 44 := by ring
    have hsc_out : ((AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 1 -
        AspisRefine.Semantic.semanticBase p.asset_id) *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 508 =
        (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 1 *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 508 -
        AspisRefine.Semantic.semanticBase p.asset_id *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 508 := by ring
    have hsc_pt : ((AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 1 -
        AspisRefine.Semantic.semanticBase p.asset_id) *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 460 =
        (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 1 *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 460 -
        AspisRefine.Semantic.semanticBase p.asset_id *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 460 := by ring
    have hsc_wt : R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 1010 *
        ((AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 10 -
        AspisRefine.Semantic.semanticBase (core.option.Option.unwrap_or p.withdrawal_amount 0#u32)) =
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 1010 *
        (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 10 -
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 1010 *
        AspisRefine.Semantic.semanticBase (core.option.Option.unwrap_or p.withdrawal_amount 0#u32) := by ring
    have h44_comm : R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 44 *
        ((AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 1 -
        AspisRefine.Semantic.semanticBase p.asset_id) =
        (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 1 *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 44 -
        AspisRefine.Semantic.semanticBase p.asset_id *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 44 := by ring
    try rw [h44_comm]
    try rw [hsc_in]
    try rw [hsc_out]
    try rw [hsc_pt]
    try rw [hsc_wt]
    have hm1 : (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 1 *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 44 -
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 44 *
        AspisRefine.Semantic.semanticBase p.asset_id =
        (AspisRefine.Semantic.semanticOpenings (trOpenings o)).z 1 *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 44 -
        AspisRefine.Semantic.semanticBase p.asset_id *
        R0P.copySelectorRow (AspisRefine.Semantic.absSelectors (trSelectors s)) 44 := by ring
    try rw [hm1]
    ring

/-- **Semantic Packed Cross-Emission Equivalence (`ProverAspis` ↔ `AspisX1`)**:
On all canonical inputs (`CanonSemanticPublic`, `fee_amount < 2^30`, `CanonOpenings`, `CanonSelectors`), both
`ProverAspis`'s `semantic_packed` (native `*_literal` lane builders) and `AspisX1`'s
`semantic_packed` (SBF `*_factored` + `public_digest_packed`) return `ok` with the exact same
canonical 24-element `QM31` array. -/
theorem pa_semantic_packed_eq_x1
    (p : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (s : ProverAspis.aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (cp : CanonSemanticPublic p) (hfee : p.fee_amount.val < 2 ^ 30)
    (ho : CanonOpenings o) (hs : CanonSelectors s) :
    ∃ out_pa : Array ProverAspis.aspis_core.field.QM31 24#usize,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_packed p o s = ok out_pa ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_packed
        (trSemanticPublic p) (trOpenings o) (trSelectors s) = ok (mapArray trQM31 out_pa) ∧
      (∀ j : Fin 24, PVQM31.CanonQM31 (out_pa.val[j.val]'(by rw [out_pa.property]; exact j.isLt))) := by
  obtain ⟨out_pa, hpa, cpa, epa⟩ := pa_semantic_packed_refines p o s cp hfee ho hs
  have hch : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt (trSelectors s).high j) := fun j => by
    simp only [trSelectors, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (hs.1 j)
  have hcl : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt (trSelectors s).low j) := fun j => by
    simp only [trSelectors, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (hs.2 j)
  have hcz : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt (trOpenings o).z j) := fun j => by
    simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.1 j)
  have hcu : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt (trOpenings o).succ_z j) := fun j => by
    simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.2.1 j)
  have hcv : ∀ j, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt (trOpenings o).xor12_z j) := fun j => by
    simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.2.2 j)
  have hdig_x1 := AspisRefine.Semantic.SemBFact_public_digest_packed
    (trSemanticPublic p) (trOpenings o) (trSelectors s) hch hcl hcz
    (fun j => cp.anchor j) (fun j => cp.nullifier j) (fun r hr j => cp.recipient r hr j)
    (fun j => cp.change j) (fun k j => cp.frontier k j)
    (fun j => cp.next_root j) (fun k j => cp.next_frontier k j)
  obtain ⟨out_x1, hx1, cx1, ex1⟩ := AspisRefine.Semantic.semantic_packed_refines
    (trSemanticPublic p) (trOpenings o) (trSelectors s) hch hcl hcz hcu hcv
    cp.asset_id cp.withdrawal_amount hfee hdig_x1
  have heq : mapArray trQM31 out_pa = out_x1 := by
    apply mapArray_eq_of_abs out_pa out_x1 cpa
      (fun j => cx1 j)
      (fun j => (epa j).trans (ex1 j).symm)
  rw [← heq] at hx1
  exact ⟨out_pa, hpa, hx1, cpa⟩

end PackedBridge

#print axioms PackedBridge.pa_semantic_packed_refines
#print axioms PackedBridge.pa_semantic_packed_eq_x1

end CpVerif
