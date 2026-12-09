import CpVerifTermPoseidonA

/-!
# Poseidon Oracle, Point Selectors & Equality Value Cross-Emission Bridge — Part B

Rounds, leading/full/internal pairs, full projected Poseidon oracle (`pa_poseidon_oracle_eq_x1`),
and `equality_value` (`pa_equality_value_eq_x1`).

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

private theorem let_prod_do {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) := (a, b); f x y) = f a b := rfl

private theorem usize_size_ge_pb : 2 ^ 32 ≤ UScalar.size UScalarTy.Usize := by
  simpa using PlatformWord.usize_size_ge

/-! ## 4. Poseidon Rounds & Full Projected Oracle (`evaluate_state_only_poseidon_oracle_projected`) -/

private theorem pa_pow5_eq_x1 (x : ProverAspis.aspis_core.field.QM31) (hx : PVQM31.CanonQM31 x) :
    ∃ z : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.state_only_poseidon.pow5 x = ok z ∧
      AspisX1.aspis_statement.state_only_poseidon.pow5 (trQM31 x) = ok (trQM31 z) ∧
      PVQM31.CanonQM31 z := by
  obtain ⟨s2, hs2_pa, hs2_x1, cs2⟩ := pa_qm31_square_eq_x1 x hx
  obtain ⟨s4, hs4_pa, hs4_x1, cs4⟩ := pa_qm31_square_eq_x1 s2 cs2
  obtain ⟨s5, hs5_pa, hs5_x1, cs5⟩ := pa_qm31_mul_eq_x1 s4 x cs4 hx
  refine ⟨s5, ?_, ?_, cs5⟩
  · simp [ProverAspis.aspis_statement.state_only_poseidon.pow5, hs2_pa, hs4_pa, hs5_pa]
  · simp [AspisX1.aspis_statement.state_only_poseidon.pow5, hs2_x1, hs4_x1, hs5_x1]

private theorem pa_full_round_loop_eq_x1
    (constants : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (hconst : ∀ j : Fin 16, PVQM31.CanonQM31 (constants.val[j.val]'(by rw [constants.property]; exact j.isLt))) :
    ∀ (k : Nat) (s : Usize) (hk : s.val + k = 16)
      (st : Array ProverAspis.aspis_core.field.QM31 16#usize),
      (∀ j : Fin 16, PVQM31.CanonQM31 (st.val[j.val]'(by rw [st.property]; exact j.isLt))) →
      ∃ out : Array ProverAspis.aspis_core.field.QM31 16#usize,
        ProverAspis.aspis_statement.state_only_poseidon.full_round_loop { start := s, «end» := 16#usize } st constants = ok out ∧
        AspisX1.aspis_statement.state_only_poseidon.full_round_loop { start := s, «end» := 16#usize }
          (mapArray trQM31 st) (mapArray trQM31 constants) = ok (mapArray trQM31 out) ∧
        (∀ j : Fin 16, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) := by
  intro k; induction k with
  | zero =>
    intro s hk st cst
    have hnext := AspisRefine.usize_range_next_ge s 16#usize (by scalar_tac)
    refine ⟨st, ?_, ?_, cst⟩
    · unfold ProverAspis.aspis_statement.state_only_poseidon.full_round_loop
      rw [loop.eq_1]
      simp [uncurry, ProverAspis.aspis_statement.state_only_poseidon.full_round_loop.body, hnext]
    · unfold AspisX1.aspis_statement.state_only_poseidon.full_round_loop
      rw [loop.eq_1]
      simp [uncurry, AspisX1.aspis_statement.state_only_poseidon.full_round_loop.body, hnext]
  | succ k ih =>
    intro s hk st cst
    obtain ⟨t, et, hnext⟩ := AspisRefine.usize_range_next_lt s 16#usize (by scalar_tac)
    let q := st.val[s.val]'(by rw [st.property]; scalar_tac)
    let q1 := constants.val[s.val]'(by rw [constants.property]; scalar_tac)
    obtain ⟨q2, hq2_pa, cq2, _⟩ := pa_qm31_add_refines q q1 (cst ⟨s.val, by omega⟩) (hconst ⟨s.val, by omega⟩)
    have hq2_x1 : AspisX1.aspis_core.field.QM31.add (trQM31 q) (trQM31 q1) = ok (trQM31 q2) := by
      rw [pa_qm31_add_eq_x1, hq2_pa, mapRes_ok]
    obtain ⟨q3, hq3_pa, hq3_x1, cq3⟩ := pa_pow5_eq_x1 q2 cq2
    obtain ⟨st1, hst1_pa, est1⟩ := array_update_eq st s q3 (by scalar_tac)
    have hst1_x1 : Array.update (mapArray trQM31 st) s (trQM31 q3) = ok (mapArray trQM31 st1) := by
      rw [array_update_map, hst1_pa, mapRes_ok]
    have cst1 : ∀ j : Fin 16, PVQM31.CanonQM31 (st1.val[j.val]'(by rw [st1.property]; exact j.isLt)) := by
      intro j; rw [est1 j]; split_ifs; exact cq3; exact cst j
    obtain ⟨out, hpa, hx1, cout⟩ := ih t (by omega) st1 cst1
    refine ⟨out, ?_, ?_, cout⟩
    · unfold ProverAspis.aspis_statement.state_only_poseidon.full_round_loop
      rw [loop.eq_1]
      have hbody : ProverAspis.aspis_statement.state_only_poseidon.full_round_loop.body
          constants { start := s, «end» := 16#usize } st =
          ok (.cont ({ start := t, «end» := 16#usize }, st1)) := by
        unfold ProverAspis.aspis_statement.state_only_poseidon.full_round_loop.body
        rw [hnext]
        simp [array_index_usize_eq st s (by scalar_tac), array_index_usize_eq constants s (by scalar_tac),
          q, q1, hq2_pa, hq3_pa, hst1_pa]
      simp only [uncurry, hbody, bind_ok]; exact hpa
    · unfold AspisX1.aspis_statement.state_only_poseidon.full_round_loop
      rw [loop.eq_1]
      have hbody : AspisX1.aspis_statement.state_only_poseidon.full_round_loop.body
          (mapArray trQM31 constants) { start := s, «end» := 16#usize } (mapArray trQM31 st) =
          ok (.cont ({ start := t, «end» := 16#usize }, mapArray trQM31 st1)) := by
        unfold AspisX1.aspis_statement.state_only_poseidon.full_round_loop.body
        rw [hnext]
        simp [array_index_usize_map, array_index_usize_eq st s (by scalar_tac), array_index_usize_eq constants s (by scalar_tac),
          mapRes_ok, q, q1, hq2_x1, hq3_x1, hst1_x1]
      simp only [uncurry, hbody, bind_ok]; exact hx1

private theorem pa_full_round_packed_loop_eq_x1
    (constants : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (hconst : ∀ j : Fin 16, PVQM31.CanonQM31 (constants.val[j.val]'(by rw [constants.property]; exact j.isLt))) :
    ∀ (k : Nat) (s : Usize) (hk : s.val + k = 16)
      (st : Array ProverAspis.aspis_core.field.QM31 16#usize),
      (∀ j : Fin 16, PVQM31.CanonQM31 (st.val[j.val]'(by rw [st.property]; exact j.isLt))) →
      ∃ out : Array ProverAspis.aspis_core.field.QM31 16#usize,
        ProverAspis.aspis_statement.state_only_poseidon.full_round_packed_loop { start := s, «end» := 16#usize } st constants = ok out ∧
        AspisX1.aspis_statement.state_only_poseidon.full_round_packed_loop { start := s, «end» := 16#usize }
          (mapArray trQM31 st) (mapArray trQM31 constants) = ok (mapArray trQM31 out) ∧
        (∀ j : Fin 16, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) := by
  intro k; induction k with
  | zero =>
    intro s hk st cst
    have hnext := AspisRefine.usize_range_next_ge s 16#usize (by scalar_tac)
    refine ⟨st, ?_, ?_, cst⟩
    · unfold ProverAspis.aspis_statement.state_only_poseidon.full_round_packed_loop
      rw [loop.eq_1]
      simp [uncurry, ProverAspis.aspis_statement.state_only_poseidon.full_round_packed_loop.body, hnext]
    · unfold AspisX1.aspis_statement.state_only_poseidon.full_round_packed_loop
      rw [loop.eq_1]
      simp [uncurry, AspisX1.aspis_statement.state_only_poseidon.full_round_packed_loop.body, hnext]
  | succ k ih =>
    intro s hk st cst
    obtain ⟨t, et, hnext⟩ := AspisRefine.usize_range_next_lt s 16#usize (by scalar_tac)
    let q := st.val[s.val]'(by rw [st.property]; scalar_tac)
    let q1 := constants.val[s.val]'(by rw [constants.property]; scalar_tac)
    obtain ⟨q2, hq2_pa, cq2, _⟩ := pa_qm31_add_refines q q1 (cst ⟨s.val, by omega⟩) (hconst ⟨s.val, by omega⟩)
    have hq2_x1 : AspisX1.aspis_core.field.QM31.add (trQM31 q) (trQM31 q1) = ok (trQM31 q2) := by
      rw [pa_qm31_add_eq_x1, hq2_pa, mapRes_ok]
    obtain ⟨q3, hq3_pa, hq3_x1, cq3⟩ := pa_pow5_eq_x1 q2 cq2
    obtain ⟨st1, hst1_pa, est1⟩ := array_update_eq st s q3 (by scalar_tac)
    have hst1_x1 : Array.update (mapArray trQM31 st) s (trQM31 q3) = ok (mapArray trQM31 st1) := by
      rw [array_update_map, hst1_pa, mapRes_ok]
    have cst1 : ∀ j : Fin 16, PVQM31.CanonQM31 (st1.val[j.val]'(by rw [st1.property]; exact j.isLt)) := by
      intro j; rw [est1 j]; split_ifs; exact cq3; exact cst j
    obtain ⟨out, hpa, hx1, cout⟩ := ih t (by omega) st1 cst1
    refine ⟨out, ?_, ?_, cout⟩
    · unfold ProverAspis.aspis_statement.state_only_poseidon.full_round_packed_loop
      rw [loop.eq_1]
      have hbody : ProverAspis.aspis_statement.state_only_poseidon.full_round_packed_loop.body
          constants { start := s, «end» := 16#usize } st =
          ok (.cont ({ start := t, «end» := 16#usize }, st1)) := by
        unfold ProverAspis.aspis_statement.state_only_poseidon.full_round_packed_loop.body
        rw [hnext]
        simp [array_index_usize_eq st s (by scalar_tac), array_index_usize_eq constants s (by scalar_tac),
          q, q1, hq2_pa, hq3_pa, hst1_pa]
      simp only [uncurry, hbody, bind_ok]; exact hpa
    · unfold AspisX1.aspis_statement.state_only_poseidon.full_round_packed_loop
      rw [loop.eq_1]
      have hbody : AspisX1.aspis_statement.state_only_poseidon.full_round_packed_loop.body
          (mapArray trQM31 constants) { start := s, «end» := 16#usize } (mapArray trQM31 st) =
          ok (.cont ({ start := t, «end» := 16#usize }, mapArray trQM31 st1)) := by
        unfold AspisX1.aspis_statement.state_only_poseidon.full_round_packed_loop.body
        rw [hnext]
        simp [array_index_usize_map, array_index_usize_eq st s (by scalar_tac), array_index_usize_eq constants s (by scalar_tac),
          mapRes_ok, q, q1, hq2_x1, hq3_x1, hst1_x1]
      simp only [uncurry, hbody, bind_ok]; exact hx1

private theorem pa_full_round_m31_loop_eq_x1
    (constants : Array U32 16#usize)
    (hconst : ∀ j : Fin 16, PVQM31.CanonM31 (constants.val[j.val]'(by rw [constants.property]; exact j.isLt))) :
    ∀ (k : Nat) (s : Usize) (hk : s.val + k = 16)
      (st : Array ProverAspis.aspis_core.field.QM31 16#usize),
      (∀ j : Fin 16, PVQM31.CanonQM31 (st.val[j.val]'(by rw [st.property]; exact j.isLt))) →
      ∃ out : Array ProverAspis.aspis_core.field.QM31 16#usize,
        ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants_loop
          { start := s, «end» := 16#usize } st constants = ok out ∧
        AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants_loop
          { start := s, «end» := 16#usize } (mapArray trQM31 st) constants = ok (mapArray trQM31 out) ∧
        (∀ j : Fin 16, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) := by
  intro k; induction k with
  | zero =>
    intro s hk st cst
    have hnext := AspisRefine.usize_range_next_ge s 16#usize (by scalar_tac)
    refine ⟨st, ?_, ?_, cst⟩
    · unfold ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants_loop
      rw [loop.eq_1]
      simp [uncurry, ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body, hnext]
    · unfold AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants_loop
      rw [loop.eq_1]
      simp [uncurry, AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body, hnext]
  | succ k ih =>
    intro s hk st cst
    obtain ⟨t, et, hnext⟩ := AspisRefine.usize_range_next_lt s 16#usize (by scalar_tac)
    let q := st.val[s.val]'(by rw [st.property]; scalar_tac)
    let c := constants.val[s.val]'(by rw [constants.property]; scalar_tac)
    obtain ⟨m, hm_pa, cm, _⟩ := pa_m31_add_refines q.c0.a c (cst ⟨s.val, by omega⟩).1.1 (hconst ⟨s.val, by omega⟩)
    have hm_x1 : AspisX1.aspis_core.field.M31.add (trQM31 q).c0.a c = ok m := by
      rw [show (trQM31 q).c0.a = q.c0.a from rfl, ← pa_m31_add_eq_x1]; exact hm_pa
    let q2 : ProverAspis.aspis_core.field.QM31 := { q with c0 := { q.c0 with a := m } }
    have cq2 : PVQM31.CanonQM31 q2 := ⟨⟨cm, (cst ⟨s.val, by omega⟩).1.2⟩, (cst ⟨s.val, by omega⟩).2⟩
    obtain ⟨q3, hq3_pa, hq3_x1, cq3⟩ := pa_pow5_eq_x1 q2 cq2
    obtain ⟨st1, hst1_pa, est1⟩ := array_update_eq st s q2 (by scalar_tac)
    obtain ⟨st2, hst2_pa, est2⟩ := array_update_eq st1 s q3 (by scalar_tac)
    have cst2 : ∀ j : Fin 16, PVQM31.CanonQM31 (st2.val[j.val]'(by rw [st2.property]; exact j.isLt)) := by
      intro j; rw [est2 ⟨j.val, by scalar_tac⟩]; split_ifs with hj
      · exact cq3
      · rw [est1 ⟨j.val, by scalar_tac⟩, if_neg hj]; exact cst j
    have him_pa : Array.index_mut_usize st s = ok (q, fun v => st.set s v) := by
      simp only [Array.index_mut_usize, array_index_usize_eq st s (by scalar_tac), bind_tc_ok]; rfl
    have hset_eq : st.set s q2 = st1 := by
      apply array_ext_v; intro j
      rw [est1 j]
      simp [Array.set, List.getElem_set, show s.val < st.val.length from by rw [st.property]; scalar_tac]
      split_ifs <;> first | rfl | omega
    have him_x1 : Array.index_mut_usize (mapArray trQM31 st) s =
        ok (trQM31 q, fun v => (mapArray trQM31 st).set s v) := by
      simp only [Array.index_mut_usize, array_index_usize_map, array_index_usize_eq st s (by scalar_tac),
        mapRes_ok, bind_tc_ok]; rfl
    have hset_x1 : (mapArray trQM31 st).set s { trQM31 q with c0 := { (trQM31 q).c0 with a := m } } =
        mapArray trQM31 st1 := by
      apply array_ext_v; intro j
      have he1 := est1 j
      simp [mapArray_val, List.getElem_set, he1,
        show s.val < st.val.length from by rw [st.property]; scalar_tac]
      split_ifs <;> first | omega | simp [trQM31, trCM31, q2]
    have hst2_x1 : Array.update (mapArray trQM31 st1) s (trQM31 q3) = ok (mapArray trQM31 st2) := by
      rw [array_update_map, hst2_pa, mapRes_ok]
    have hi_st1_pa : Array.index_usize st1 s = ok q2 := by
      rw [array_index_usize_eq st1 s (by scalar_tac)]
      have := est1 ⟨s.val, by scalar_tac⟩; simp only [↓reduceIte] at this; exact congrArg ok this
    have hi_st1_x1 : Array.index_usize (mapArray trQM31 st1) s = ok (trQM31 q2) := by
      rw [array_index_usize_map, hi_st1_pa, mapRes_ok]
    obtain ⟨out, hpa, hx1, cout⟩ := ih t (by omega) st2 cst2
    refine ⟨out, ?_, ?_, cout⟩
    · unfold ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants_loop
      rw [loop.eq_1]
      have hbody : ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body
          constants { start := s, «end» := 16#usize } st =
          ok (.cont ({ start := t, «end» := 16#usize }, st2)) := by
        unfold ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body
        rw [hnext, bind_ok, let_prod_do]
        dsimp only
        rw [array_index_usize_eq st s (by scalar_tac), bind_ok,
          array_index_usize_eq constants s (by scalar_tac), bind_ok]
        change Aeneas.Std.bind (ProverAspis.aspis_core.field.M31.add q.c0.a c) _ = _
        rw [hm_pa, bind_ok, him_pa, bind_ok, let_prod_do]
        dsimp only
        rw [show st.set s { q with c0 := { q.c0 with a := m } } = st1 from hset_eq,
          hi_st1_pa, bind_ok, hq3_pa, bind_ok, hst2_pa, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hpa
    · unfold AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants_loop
      rw [loop.eq_1]
      have hbody : AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body
          constants { start := s, «end» := 16#usize } (mapArray trQM31 st) =
          ok (.cont ({ start := t, «end» := 16#usize }, mapArray trQM31 st2)) := by
        unfold AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants_loop.body
        rw [hnext, bind_ok, let_prod_do]
        dsimp only
        rw [array_index_usize_map, array_index_usize_eq st s (by scalar_tac), mapRes_ok, bind_ok,
          array_index_usize_eq constants s (by scalar_tac), bind_ok]
        change Aeneas.Std.bind (AspisX1.aspis_core.field.M31.add (trQM31 q).c0.a c) _ = _
        rw [hm_x1, bind_ok, him_x1, bind_ok, let_prod_do]
        dsimp only
        rw [hset_x1, hi_st1_x1, bind_ok, hq3_x1, bind_ok, hst2_x1, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hx1

private theorem pa_full_round_m31_packed_loop_eq_x1
    (constants : Array U32 16#usize)
    (hconst : ∀ j : Fin 16, PVQM31.CanonM31 (constants.val[j.val]'(by rw [constants.property]; exact j.isLt))) :
    ∀ (k : Nat) (s : Usize) (hk : s.val + k = 16)
      (st : Array ProverAspis.aspis_core.field.QM31 16#usize),
      (∀ j : Fin 16, PVQM31.CanonQM31 (st.val[j.val]'(by rw [st.property]; exact j.isLt))) →
      ∃ out : Array ProverAspis.aspis_core.field.QM31 16#usize,
        ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop
          { start := s, «end» := 16#usize } st constants = ok out ∧
        AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop
          { start := s, «end» := 16#usize } (mapArray trQM31 st) constants = ok (mapArray trQM31 out) ∧
        (∀ j : Fin 16, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) := by
  intro k; induction k with
  | zero =>
    intro s hk st cst
    have hnext := AspisRefine.usize_range_next_ge s 16#usize (by scalar_tac)
    refine ⟨st, ?_, ?_, cst⟩
    · unfold ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop
      rw [loop.eq_1]
      simp [uncurry, ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop.body, hnext]
    · unfold AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop
      rw [loop.eq_1]
      simp [uncurry, AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop.body, hnext]
  | succ k ih =>
    intro s hk st cst
    obtain ⟨t, et, hnext⟩ := AspisRefine.usize_range_next_lt s 16#usize (by scalar_tac)
    let q := st.val[s.val]'(by rw [st.property]; scalar_tac)
    let c := constants.val[s.val]'(by rw [constants.property]; scalar_tac)
    obtain ⟨m, hm_pa, cm, _⟩ := pa_m31_add_refines q.c0.a c (cst ⟨s.val, by omega⟩).1.1 (hconst ⟨s.val, by omega⟩)
    have hm_x1 : AspisX1.aspis_core.field.M31.add (trQM31 q).c0.a c = ok m := by
      rw [show (trQM31 q).c0.a = q.c0.a from rfl, ← pa_m31_add_eq_x1]; exact hm_pa
    let q2 : ProverAspis.aspis_core.field.QM31 := { q with c0 := { q.c0 with a := m } }
    have cq2 : PVQM31.CanonQM31 q2 := ⟨⟨cm, (cst ⟨s.val, by omega⟩).1.2⟩, (cst ⟨s.val, by omega⟩).2⟩
    obtain ⟨q3, hq3_pa, hq3_x1, cq3⟩ := pa_pow5_eq_x1 q2 cq2
    obtain ⟨st1, hst1_pa, est1⟩ := array_update_eq st s q2 (by scalar_tac)
    obtain ⟨st2, hst2_pa, est2⟩ := array_update_eq st1 s q3 (by scalar_tac)
    have cst2 : ∀ j : Fin 16, PVQM31.CanonQM31 (st2.val[j.val]'(by rw [st2.property]; exact j.isLt)) := by
      intro j; rw [est2 ⟨j.val, by scalar_tac⟩]; split_ifs with hj
      · exact cq3
      · rw [est1 ⟨j.val, by scalar_tac⟩, if_neg hj]; exact cst j
    have him_pa : Array.index_mut_usize st s = ok (q, fun v => st.set s v) := by
      simp only [Array.index_mut_usize, array_index_usize_eq st s (by scalar_tac), bind_tc_ok]; rfl
    have hset_eq : st.set s q2 = st1 := by
      apply array_ext_v; intro j; rw [est1 j]
      simp [Array.set, List.getElem_set, show s.val < st.val.length from by rw [st.property]; scalar_tac]
      split_ifs <;> first | rfl | omega
    have him_x1 : Array.index_mut_usize (mapArray trQM31 st) s =
        ok (trQM31 q, fun v => (mapArray trQM31 st).set s v) := by
      simp only [Array.index_mut_usize, array_index_usize_map, array_index_usize_eq st s (by scalar_tac),
        mapRes_ok, bind_tc_ok]; rfl
    have hset_x1 : (mapArray trQM31 st).set s { trQM31 q with c0 := { (trQM31 q).c0 with a := m } } =
        mapArray trQM31 st1 := by
      apply array_ext_v; intro j
      have he1 := est1 j
      simp [mapArray_val, List.getElem_set, he1,
        show s.val < st.val.length from by rw [st.property]; scalar_tac]
      split_ifs <;> first | omega | simp [trQM31, trCM31, q2]
    have hst2_x1 : Array.update (mapArray trQM31 st1) s (trQM31 q3) = ok (mapArray trQM31 st2) := by
      rw [array_update_map, hst2_pa, mapRes_ok]
    have hi_st1_pa : Array.index_usize st1 s = ok q2 := by
      rw [array_index_usize_eq st1 s (by scalar_tac)]
      have := est1 ⟨s.val, by scalar_tac⟩; simp only [↓reduceIte] at this; exact congrArg ok this
    have hi_st1_x1 : Array.index_usize (mapArray trQM31 st1) s = ok (trQM31 q2) := by
      rw [array_index_usize_map, hi_st1_pa, mapRes_ok]
    obtain ⟨out, hpa, hx1, cout⟩ := ih t (by omega) st2 cst2
    refine ⟨out, ?_, ?_, cout⟩
    · unfold ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop
      rw [loop.eq_1]
      have hbody : ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop.body
          constants { start := s, «end» := 16#usize } st =
          ok (.cont ({ start := t, «end» := 16#usize }, st2)) := by
        unfold ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop.body
        rw [hnext, bind_ok, let_prod_do]
        dsimp only
        rw [array_index_usize_eq st s (by scalar_tac), bind_ok,
          array_index_usize_eq constants s (by scalar_tac), bind_ok]
        change Aeneas.Std.bind (ProverAspis.aspis_core.field.M31.add q.c0.a c) _ = _
        rw [hm_pa, bind_ok, him_pa, bind_ok, let_prod_do]
        dsimp only
        rw [show st.set s { q with c0 := { q.c0 with a := m } } = st1 from hset_eq,
          hi_st1_pa, bind_ok, hq3_pa, bind_ok, hst2_pa, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hpa
    · unfold AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop
      rw [loop.eq_1]
      have hbody : AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop.body
          constants { start := s, «end» := 16#usize } (mapArray trQM31 st) =
          ok (.cont ({ start := t, «end» := 16#usize }, mapArray trQM31 st2)) := by
        unfold AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants_packed_loop.body
        rw [hnext, bind_ok, let_prod_do]
        dsimp only
        rw [array_index_usize_map, array_index_usize_eq st s (by scalar_tac), mapRes_ok, bind_ok,
          array_index_usize_eq constants s (by scalar_tac), bind_ok]
        change Aeneas.Std.bind (AspisX1.aspis_core.field.M31.add (trQM31 q).c0.a c) _ = _
        rw [hm_x1, bind_ok, him_x1, bind_ok, let_prod_do]
        dsimp only
        rw [hset_x1, hi_st1_x1, bind_ok, hq3_x1, bind_ok, hst2_x1, bind_ok]
      simp only [uncurry, hbody, bind_ok]; exact hx1

private theorem pa_leading_pair_packed_eq_x1
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (ho : CanonOpenings o) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 4#usize,
      ProverAspis.aspis_statement.state_only_poseidon.leading_pair_packed o = ok out ∧
      AspisX1.aspis_statement.state_only_poseidon.leading_pair_packed (trOpenings o) = ok (mapArray trQM31 out) ∧
      (∀ j : Fin 4, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) := by
  have hloop_eq : AspisX1.aspis_statement.state_only_poseidon.leading_pair_packed_loop
      { start := 0#usize, «end» := AspisX1.aspis_statement.poseidon2.RATE }
      (trOpenings o).xor12_z (trOpenings o).z =
    mapRes (mapArray trQM31) (ProverAspis.aspis_statement.state_only_poseidon.leading_pair_packed_loop
      { start := 0#usize, «end» := ProverAspis.aspis_statement.poseidon2.RATE } o.xor12_z o.z) := by
    have hrate : ProverAspis.aspis_statement.poseidon2.RATE = AspisX1.aspis_statement.poseidon2.RATE := by
      unfold ProverAspis.aspis_statement.poseidon2.RATE AspisX1.aspis_statement.poseidon2.RATE; rfl
    rw [← hrate]
    unfold ProverAspis.aspis_statement.state_only_poseidon.leading_pair_packed_loop
      AspisX1.aspis_statement.state_only_poseidon.leading_pair_packed_loop
    let mapSt : (core.ops.range.Range Usize × Array ProverAspis.aspis_core.field.QM31 16#usize) →
        (core.ops.range.Range Usize × Array AspisX1.aspis_core.field.QM31 16#usize) :=
      fun p => (p.1, mapArray trQM31 p.2)
    apply loop_map_eq mapSt (mapArray trQM31) _ _ _ ({ start := 0#usize, «end» := ProverAspis.aspis_statement.poseidon2.RATE }, o.z)
    intro ⟨it, st⟩
    unfold ProverAspis.aspis_statement.state_only_poseidon.leading_pair_packed_loop.body
      AspisX1.aspis_statement.state_only_poseidon.leading_pair_packed_loop.body
    simp only [mapSt, trOpenings, mapRes_bind, bind_tc_eq]
    congr 1; funext ⟨opt, it1⟩
    cases opt with
    | none => simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]
    | some lane =>
      rw [let_prod_do, let_prod_do]
      dsimp only
      rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q
      rw [array_index_usize_map, mapRes_bind_left, mapRes_bind]; congr 1; funext q1
      rw [pa_qm31_add_eq_x1, mapRes_bind_left, mapRes_bind]; congr 1; funext q2
      rw [array_update_map, mapRes_bind_left, mapRes_bind]; congr 1; funext a1
      simp [mapRes_ok, CpLink.VerifyBridge.mapCF2]
  obtain ⟨st_x1, hst_x1, cst_x1, _⟩ := AspisRefine.Semantic.state_absorb_loop (trOpenings o).z (trOpenings o).xor12_z
    0#usize 8#usize (by scalar_tac)
    (fun j => by simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.1 j))
    (fun j => by simp only [trOpenings, AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (ho.2.2 j))
  have hrate8 : AspisX1.aspis_statement.poseidon2.RATE = 8#usize := by simp [AspisX1.aspis_statement.poseidon2.RATE]
  rw [← hrate8, hloop_eq] at hst_x1
  cases hst_pa : ProverAspis.aspis_statement.state_only_poseidon.leading_pair_packed_loop
      { start := 0#usize, «end» := ProverAspis.aspis_statement.poseidon2.RATE } o.xor12_z o.z with
  | vis e k => rw [hst_pa] at hst_x1; simp [mapRes] at hst_x1
  | div => rw [hst_pa] at hst_x1; simp [mapRes] at hst_x1
  | ret st0 =>
    rw [hst_pa, mapRes_ok] at hst_x1; have est0 := ok_inj_l hst_x1; subst est0
    have cst0 : ∀ j : Fin 16, PVQM31.CanonQM31 (st0.val[j.val]'(by rw [st0.property]; exact j.isLt)) := fun j => by
      have := cst_x1 j; simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map] at this
      exact (canonQM31_iff _).mpr this
    -- `external_linear_lazy st0`
    obtain ⟨st1_x1, hst1_x1, cst1_x1, _⟩ := AspisRefine.Semantic.state_external_linear_refines
      (mapArray trQM31 st0)
      (fun j => by simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (cst0 j))
    rw [pa_external_linear_lazy_eq_x1 st0] at hst1_x1
    cases hst1_pa : ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy st0 with
    | vis e k => rw [hst1_pa] at hst1_x1; simp [mapRes] at hst1_x1
    | div => rw [hst1_pa] at hst1_x1; simp [mapRes] at hst1_x1
    | ret st1 =>
      rw [hst1_pa, mapRes_ok] at hst1_x1; have est1 := ok_inj_l hst1_x1; subst est1
      have cst1 : ∀ j : Fin 16, PVQM31.CanonQM31 (st1.val[j.val]'(by rw [st1.property]; exact j.isLt)) := fun j => by
        have := cst1_x1 j; simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map] at this
        exact (canonQM31_iff _).mpr this
      have hei_eq : ProverAspis.aspis_statement.poseidon2.EXTERNAL_INITIAL =
          AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL := by
        unfold ProverAspis.aspis_statement.poseidon2.EXTERNAL_INITIAL
          AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL; rfl
      let c0 := AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL.val[0]'(by rw [AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL.property]; scalar_tac)
      let c1 := AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL.val[1]'(by rw [AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL.property]; scalar_tac)
      have cc0 : ∀ j : Fin 16, PVQM31.CanonM31 (c0.val[j.val]'(by rw [c0.property]; exact j.isLt)) := fun j =>
        (AspisRefine.Semantic.state_initial_constant_bound ⟨0, by omega⟩ j)
      have cc1 : ∀ j : Fin 16, PVQM31.CanonM31 (c1.val[j.val]'(by rw [c1.property]; exact j.isLt)) := fun j =>
        (AspisRefine.Semantic.state_initial_constant_bound ⟨1, by omega⟩ j)
      obtain ⟨r0_mid, hr0_pa, hr0_x1, cr0_mid⟩ := pa_full_round_m31_loop_eq_x1 c0 cc0 16 0#usize rfl st1 cst1
      obtain ⟨r0_x1, hr0_lin_x1, cr0_x1, _⟩ := AspisRefine.Semantic.state_external_linear_refines
        (mapArray trQM31 r0_mid)
        (fun j => by simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (cr0_mid j))
      rw [pa_external_linear_lazy_eq_x1 r0_mid] at hr0_lin_x1
      cases hr0_lin_pa : ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy r0_mid with
      | vis e k => rw [hr0_lin_pa] at hr0_lin_x1; simp [mapRes] at hr0_lin_x1
      | div => rw [hr0_lin_pa] at hr0_lin_x1; simp [mapRes] at hr0_lin_x1
      | ret a1 =>
        rw [hr0_lin_pa, mapRes_ok] at hr0_lin_x1; have ea1 := ok_inj_l hr0_lin_x1; subst ea1
        have ca1 : ∀ j : Fin 16, PVQM31.CanonQM31 (a1.val[j.val]'(by rw [a1.property]; exact j.isLt)) := fun j => by
          have := cr0_x1 j; simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map] at this
          exact (canonQM31_iff _).mpr this
        obtain ⟨r1_mid, hr1_pa, hr1_x1, cr1_mid⟩ := pa_full_round_m31_packed_loop_eq_x1 c1 cc1 16 0#usize rfl a1 ca1
        obtain ⟨out, hout_pa, hout_x1, cout⟩ := pa_external_linear_packed_eq_x1 r1_mid cr1_mid
        have hw16_pa : ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH = 16#usize := by
          simp [ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH]
        have hw16_x1 : AspisX1.aspis_statement.poseidon2.POSEIDON2_WIDTH = 16#usize := by
          simp [AspisX1.aspis_statement.poseidon2.POSEIDON2_WIDTH]
        have hi0 : Array.index_usize AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL 0#usize = ok c0 :=
          array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL 0#usize (by scalar_tac)
        have hi1 : Array.index_usize AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL 1#usize = ok c1 :=
          array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL 1#usize (by scalar_tac)
        refine ⟨out, ?_, ?_, cout⟩
        · unfold ProverAspis.aspis_statement.state_only_poseidon.leading_pair_packed
            ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants
            ProverAspis.aspis_statement.state_only_poseidon.full_round_m31_constants_packed
          simp only [hst_pa, hst1_pa, hei_eq, hi0, hi1, hw16_pa, hr0_pa, hr0_lin_pa, hr1_pa, hout_pa, bind_ok]
        · unfold AspisX1.aspis_statement.state_only_poseidon.leading_pair_packed
            AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants
            AspisX1.aspis_statement.state_only_poseidon.full_round_m31_constants_packed
          have hst_x1' : AspisX1.aspis_statement.state_only_poseidon.leading_pair_packed_loop
              { start := 0#usize, «end» := AspisX1.aspis_statement.poseidon2.RATE }
              (trOpenings o).xor12_z (trOpenings o).z = ok (mapArray trQM31 st0) := by
            rw [hloop_eq, hst_pa, mapRes_ok]
          have hst1_x1' : AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy (mapArray trQM31 st0) =
              ok (mapArray trQM31 st1) := by
            rw [pa_external_linear_lazy_eq_x1, hst1_pa, mapRes_ok]
          have hr0_lin_x1' : AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy (mapArray trQM31 r0_mid) =
              ok (mapArray trQM31 a1) := by
            rw [pa_external_linear_lazy_eq_x1, hr0_lin_pa, mapRes_ok]
          simp only [hst_x1', hst1_x1', hi0, hi1, hw16_x1, hr0_x1, hr0_lin_x1', hr1_x1, hout_x1, bind_ok]

private theorem pa_interpolated_full_pair_packed_eq_x1
    (state loc : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (hst : ∀ j : Fin 16, PVQM31.CanonQM31 (state.val[j.val]'(by rw [state.property]; exact j.isLt)))
    (hloc : ∀ j : Fin 16, PVQM31.CanonQM31 (loc.val[j.val]'(by rw [loc.property]; exact j.isLt))) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 4#usize,
      ProverAspis.aspis_statement.state_only_poseidon.interpolated_full_pair_packed state loc = ok out ∧
      AspisX1.aspis_statement.state_only_poseidon.interpolated_full_pair_packed
        (mapArray trQM31 state) (mapArray trQM31 loc) = ok (mapArray trQM31 out) ∧
      (∀ j : Fin 4, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) := by
  have hei_eq : ProverAspis.aspis_statement.poseidon2.EXTERNAL_INITIAL =
      AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL := by
    unfold ProverAspis.aspis_statement.poseidon2.EXTERNAL_INITIAL
      AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL; rfl
  have hef_eq : ProverAspis.aspis_statement.poseidon2.EXTERNAL_FINAL =
      AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL := by
    unfold ProverAspis.aspis_statement.poseidon2.EXTERNAL_FINAL
      AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL; rfl
  let w3 : Array ProverAspis.aspis_core.field.QM31 3#usize :=
    Array.make 3#usize [loc.val[1]'(by rw [loc.property]; scalar_tac),
      loc.val[9]'(by rw [loc.property]; scalar_tac), loc.val[10]'(by rw [loc.property]; scalar_tac)]
  have hm3 : mapArray trQM31 w3 = Array.make 3#usize
      [trQM31 (loc.val[1]'(by rw [loc.property]; scalar_tac)),
       trQM31 (loc.val[9]'(by rw [loc.property]; scalar_tac)),
       trQM31 (loc.val[10]'(by rw [loc.property]; scalar_tac))] := by
    apply array_ext_v; intro j; fin_cases j <;> rfl
  let a0 := AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL.val[2]'(by rw [AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL.property]; scalar_tac)
  let a1 := AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL.val[0]'(by rw [AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL.property]; scalar_tac)
  let a2 := AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL.val[2]'(by rw [AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL.property]; scalar_tac)
  let a3 := AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL.val[3]'(by rw [AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL.property]; scalar_tac)
  let a4 := AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL.val[1]'(by rw [AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL.property]; scalar_tac)
  let a5 := AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL.val[3]'(by rw [AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL.property]; scalar_tac)
  have hw3_c : ∀ j : Fin (3#usize).val, AspisRefine.CanonQM31 (AspisRefine.Semantic.arrayAt (mapArray trQM31 w3) j) := by
    intro j
    have hj : j.val < 3 := j.isLt
    interval_cases h : j.val
    · simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map, w3, Array.make, Array.from_val, h]; exact canonQM31_tr _ (hloc 1)
    · simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map, w3, Array.make, Array.from_val, h]; exact canonQM31_tr _ (hloc 9)
    · simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map, w3, Array.make, Array.from_val, h]; exact canonQM31_tr _ (hloc 10)
  obtain ⟨ev_x1, hev_x1, cev_x1, _⟩ := AspisRefine.Semantic.state_interpolate_columns_refines
    (mapArray trQM31 w3) a0 a1 a2 hw3_c
    (AspisRefine.Semantic.state_initial_constant_bound 2)
    (AspisRefine.Semantic.state_final_constant_bound 0)
    (AspisRefine.Semantic.state_final_constant_bound 2)
  obtain ⟨od_x1, hod_x1, cod_x1, _⟩ := AspisRefine.Semantic.state_interpolate_columns_refines
    (mapArray trQM31 w3) a3 a4 a5 hw3_c
    (AspisRefine.Semantic.state_initial_constant_bound 3)
    (AspisRefine.Semantic.state_final_constant_bound 1)
    (AspisRefine.Semantic.state_final_constant_bound 3)
  rw [pa_interpolate_three_constant_columns_eq_x1] at hev_x1 hod_x1
  cases hev_pa : ProverAspis.aspis_statement.state_only_poseidon.interpolate_three_constant_columns w3 a0 a1 a2 with
  | vis e k => rw [hev_pa] at hev_x1; simp [mapRes] at hev_x1
  | div => rw [hev_pa] at hev_x1; simp [mapRes] at hev_x1
  | ret even =>
    rw [hev_pa, mapRes_ok] at hev_x1; have eev := ok_inj_l hev_x1; subst eev
    cases hod_pa : ProverAspis.aspis_statement.state_only_poseidon.interpolate_three_constant_columns w3 a3 a4 a5 with
    | vis e k => rw [hod_pa] at hod_x1; simp [mapRes] at hod_x1
    | div => rw [hod_pa] at hod_x1; simp [mapRes] at hod_x1
    | ret odd =>
      rw [hod_pa, mapRes_ok] at hod_x1; have eod := ok_inj_l hod_x1; subst eod
      have ceven : ∀ j : Fin 16, PVQM31.CanonQM31 (even.val[j.val]'(by rw [even.property]; exact j.isLt)) := fun j => by
        have := cev_x1 j; simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map] at this
        exact (canonQM31_iff _).mpr this
      have codd : ∀ j : Fin 16, PVQM31.CanonQM31 (odd.val[j.val]'(by rw [odd.property]; exact j.isLt)) := fun j => by
        have := cod_x1 j; simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map] at this
        exact (canonQM31_iff _).mpr this
      obtain ⟨r0_mid, hr0_pa, hr0_x1, cr0_mid⟩ := pa_full_round_loop_eq_x1 even ceven 16 0#usize rfl state hst
      obtain ⟨a6_x1, ha6_x1, ca6_x1, _⟩ := AspisRefine.Semantic.state_external_linear_refines
        (mapArray trQM31 r0_mid)
        (fun j => by simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (cr0_mid j))
      rw [pa_external_linear_lazy_eq_x1 r0_mid] at ha6_x1
      cases ha6_pa : ProverAspis.aspis_statement.state_only_poseidon.external_linear_lazy r0_mid with
      | vis e k => rw [ha6_pa] at ha6_x1; simp [mapRes] at ha6_x1
      | div => rw [ha6_pa] at ha6_x1; simp [mapRes] at ha6_x1
      | ret a6 =>
        rw [ha6_pa, mapRes_ok] at ha6_x1; have ea6 := ok_inj_l ha6_x1; subst ea6
        have ca6 : ∀ j : Fin 16, PVQM31.CanonQM31 (a6.val[j.val]'(by rw [a6.property]; exact j.isLt)) := fun j => by
          have := ca6_x1 j; simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map] at this
          exact (canonQM31_iff _).mpr this
        obtain ⟨r1_mid, hr1_pa, hr1_x1, cr1_mid⟩ := pa_full_round_packed_loop_eq_x1 odd codd 16 0#usize rfl a6 ca6
        obtain ⟨out, hout_pa, hout_x1, cout⟩ := pa_external_linear_packed_eq_x1 r1_mid cr1_mid
        have hw16_pa : ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH = 16#usize := by
          simp [ProverAspis.aspis_statement.poseidon2.POSEIDON2_WIDTH]
        have hw16_x1 : AspisX1.aspis_statement.poseidon2.POSEIDON2_WIDTH = 16#usize := by
          simp [AspisX1.aspis_statement.poseidon2.POSEIDON2_WIDTH]
        refine ⟨out, ?_, ?_, cout⟩
        · unfold ProverAspis.aspis_statement.state_only_poseidon.interpolated_full_pair_packed
            ProverAspis.aspis_statement.state_only_poseidon.full_round
            ProverAspis.aspis_statement.state_only_poseidon.full_round_packed
          simp only [array_index_usize_eq loc 1#usize (by scalar_tac),
            array_index_usize_eq loc 9#usize (by scalar_tac), array_index_usize_eq loc 10#usize (by scalar_tac),
            hei_eq, hef_eq,
            array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL 2#usize (by scalar_tac),
            array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL 3#usize (by scalar_tac),
            array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL 0#usize (by scalar_tac),
            array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL 1#usize (by scalar_tac),
            array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL 2#usize (by scalar_tac),
            array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL 3#usize (by scalar_tac),
            hw16_pa, bind_ok]
          change Aeneas.Std.bind (ProverAspis.aspis_statement.state_only_poseidon.interpolate_three_constant_columns w3 a0 a1 a2) _ = _
          rw [hev_pa, bind_ok]
          change Aeneas.Std.bind (ProverAspis.aspis_statement.state_only_poseidon.interpolate_three_constant_columns w3 a3 a4 a5) _ = _
          rw [hod_pa, bind_ok, hr0_pa, bind_ok, ha6_pa, bind_ok, hr1_pa, bind_ok, hout_pa]
        · unfold AspisX1.aspis_statement.state_only_poseidon.interpolated_full_pair_packed
            AspisX1.aspis_statement.state_only_poseidon.full_round
            AspisX1.aspis_statement.state_only_poseidon.full_round_packed
          have hev_x1' : AspisX1.aspis_statement.state_only_poseidon.interpolate_three_constant_columns (mapArray trQM31 w3) a0 a1 a2 =
              ok (mapArray trQM31 even) := by rw [pa_interpolate_three_constant_columns_eq_x1, hev_pa, mapRes_ok]
          have hod_x1' : AspisX1.aspis_statement.state_only_poseidon.interpolate_three_constant_columns (mapArray trQM31 w3) a3 a4 a5 =
              ok (mapArray trQM31 odd) := by rw [pa_interpolate_three_constant_columns_eq_x1, hod_pa, mapRes_ok]
          have ha6_x1' : AspisX1.aspis_statement.state_only_poseidon.external_linear_lazy (mapArray trQM31 r0_mid) =
              ok (mapArray trQM31 a6) := by rw [pa_external_linear_lazy_eq_x1, ha6_pa, mapRes_ok]
          simp only [array_index_usize_map, array_index_usize_eq loc 1#usize (by scalar_tac),
            array_index_usize_eq loc 9#usize (by scalar_tac), array_index_usize_eq loc 10#usize (by scalar_tac),
            mapRes_ok,
            array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL 2#usize (by scalar_tac),
            array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_INITIAL 3#usize (by scalar_tac),
            array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL 0#usize (by scalar_tac),
            array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL 1#usize (by scalar_tac),
            array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL 2#usize (by scalar_tac),
            array_index_usize_eq AspisX1.aspis_statement.poseidon2.EXTERNAL_FINAL 3#usize (by scalar_tac),
            ← hm3, hw16_x1, bind_ok]
          change Aeneas.Std.bind (AspisX1.aspis_statement.state_only_poseidon.interpolate_three_constant_columns (mapArray trQM31 w3) a0 a1 a2) _ = _
          rw [hev_x1', bind_ok]
          change Aeneas.Std.bind (AspisX1.aspis_statement.state_only_poseidon.interpolate_three_constant_columns (mapArray trQM31 w3) a3 a4 a5) _ = _
          rw [hod_x1', bind_ok, hr0_x1, bind_ok, ha6_x1', bind_ok, hr1_x1, bind_ok, hout_x1]

private theorem pa_internal_round_eq_x1
    (st : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (c : ProverAspis.aspis_core.field.QM31)
    (hst : ∀ j : Fin 16, PVQM31.CanonQM31 (st.val[j.val]'(by rw [st.property]; exact j.isLt)))
    (hc : PVQM31.CanonQM31 c) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 16#usize,
      ProverAspis.aspis_statement.state_only_poseidon.internal_round st c = ok out ∧
      AspisX1.aspis_statement.state_only_poseidon.internal_round (mapArray trQM31 st) (trQM31 c) =
        ok (mapArray trQM31 out) ∧
      (∀ j : Fin 16, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) := by
  let q := st.val[(0#usize).val]'(by rw [st.property]; scalar_tac)
  obtain ⟨q1, hq1_pa, cq1, _⟩ := pa_qm31_add_refines q c (hst 0) hc
  have hq1_x1 : AspisX1.aspis_core.field.QM31.add (trQM31 q) (trQM31 c) = ok (trQM31 q1) := by
    rw [pa_qm31_add_eq_x1, hq1_pa, mapRes_ok]
  obtain ⟨q2, hq2_pa, hq2_x1, cq2⟩ := pa_pow5_eq_x1 q1 cq1
  obtain ⟨st1, hst1_pa, est1⟩ := array_update_eq st 0#usize q2 (by scalar_tac)
  have hst1_x1 : Array.update (mapArray trQM31 st) 0#usize (trQM31 q2) = ok (mapArray trQM31 st1) := by
    rw [array_update_map, hst1_pa, mapRes_ok]
  have cst1 : ∀ j : Fin 16, PVQM31.CanonQM31 (st1.val[j.val]'(by rw [st1.property]; exact j.isLt)) := by
    intro j; rw [est1 j]; split_ifs; exact cq2; exact hst j
  obtain ⟨out_x1, hout_x1, cout_x1, _⟩ := AspisRefine.Semantic.state_internal_linear_refines
    (mapArray trQM31 st1)
    (fun j => by simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (cst1 j))
  rw [pa_internal_linear_lazy_eq_x1] at hout_x1
  cases hout_pa : ProverAspis.aspis_statement.state_only_poseidon.internal_linear_lazy st1 with
  | vis e k => rw [hout_pa] at hout_x1; simp [mapRes] at hout_x1
  | div => rw [hout_pa] at hout_x1; simp [mapRes] at hout_x1
  | ret out =>
    rw [hout_pa, mapRes_ok] at hout_x1; have eout := ok_inj_l hout_x1; subst eout
    have cout : ∀ j : Fin 16, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt)) := fun j => by
      have := cout_x1 j; simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map] at this
      exact (canonQM31_iff _).mpr this
    refine ⟨out, ?_, ?_, cout⟩
    · unfold ProverAspis.aspis_statement.state_only_poseidon.internal_round
      rw [array_index_usize_eq st 0#usize (by scalar_tac), bind_ok]
      change Aeneas.Std.bind (ProverAspis.aspis_core.field.QM31.add q c) _ = _
      rw [hq1_pa, bind_ok, hq2_pa, bind_ok, hst1_pa, bind_ok, hout_pa]
    · unfold AspisX1.aspis_statement.state_only_poseidon.internal_round
      have hlin_x1 : AspisX1.aspis_statement.state_only_poseidon.internal_linear_lazy (mapArray trQM31 st1) =
          ok (mapArray trQM31 out) := by rw [pa_internal_linear_lazy_eq_x1, hout_pa, mapRes_ok]
      rw [array_index_usize_map, array_index_usize_eq st 0#usize (by scalar_tac), mapRes_ok, bind_ok]
      change Aeneas.Std.bind (AspisX1.aspis_core.field.QM31.add (trQM31 q) (trQM31 c)) _ = _
      rw [hq1_x1, bind_ok, hq2_x1, bind_ok, hst1_x1, bind_ok, hlin_x1]

private theorem pa_interpolated_internal_pair_eq_x1
    (state loc : Array ProverAspis.aspis_core.field.QM31 16#usize)
    (hst : ∀ j : Fin 16, PVQM31.CanonQM31 (state.val[j.val]'(by rw [state.property]; exact j.isLt)))
    (hloc : ∀ j : Fin 16, PVQM31.CanonQM31 (loc.val[j.val]'(by rw [loc.property]; exact j.isLt))) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 16#usize,
      ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair state loc = ok out ∧
      AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair
        (mapArray trQM31 state) (mapArray trQM31 loc) = ok (mapArray trQM31 out) ∧
      (∀ j : Fin 16, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) := by
  have hrows_eq : ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS =
      AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS := by
    unfold ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS
      AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS; rfl
  let w7_fn : Fin (7#usize : Usize).val → ProverAspis.aspis_core.field.QM31 := fun i =>
    loc.val[i.val + 2]'(by rw [loc.property]; have := i.isLt; scalar_tac)
  obtain ⟨w7_arr, hw_pa, hw_pa_get⟩ := pa_from_fn_eval 7#usize
    ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    loc w7_fn (fun i => by
      have hi_lt : i.val < 7 := i.isLt
      have hrow_i : Array.index_usize ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS
          (UScalar.ofNatCore i.val (by scalar_tac)) = ok (UScalar.ofNatCore (i.val + 2) (by scalar_tac)) := by
        fin_cases i <;>
          (rw [array_index_usize_eq _ _ (by scalar_tac)];
           simp [ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS, Array.make, Array.from_val])
      have hbi : (UScalar.ofNatCore (i.val + 2) (by scalar_tac) : Usize).val = i.val + 2 := UScalar.ofNatCore_val_eq _
      have hloc_i : Array.index_usize loc (UScalar.ofNatCore (i.val + 2) (by scalar_tac)) = ok (w7_fn i) := by
        simpa only [hbi, w7_fn] using array_index_usize_eq loc (UScalar.ofNatCore (i.val + 2) (by scalar_tac)) (by rw [hbi]; scalar_tac)
      change (do
        let idx ← Array.index_usize ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS (UScalar.ofNatCore i.val (by scalar_tac))
        let q ← Array.index_usize loc idx
        ok (q, loc)) = ok (w7_fn i, loc)
      rw [hrow_i, bind_ok, hloc_i, bind_ok])
  obtain ⟨w7_x1, hw_x1, hw_x1_get⟩ := pa_from_fn_eval 7#usize
    AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (mapArray trQM31 loc) (fun i => trQM31 (w7_fn i)) (fun i => by
      have hi_lt : i.val < 7 := i.isLt
      have hrow_i : Array.index_usize AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS
          (UScalar.ofNatCore i.val (by scalar_tac)) = ok (UScalar.ofNatCore (i.val + 2) (by scalar_tac)) := by
        fin_cases i <;>
          (rw [array_index_usize_eq _ _ (by scalar_tac)];
           simp [AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS, Array.make, Array.from_val])
      have hbi : (UScalar.ofNatCore (i.val + 2) (by scalar_tac) : Usize).val = i.val + 2 := UScalar.ofNatCore_val_eq _
      have hloc_i : Array.index_usize (mapArray trQM31 loc) (UScalar.ofNatCore (i.val + 2) (by scalar_tac)) = ok (trQM31 (w7_fn i)) := by
        rw [array_index_usize_map]
        have hloc_pa : Array.index_usize loc (UScalar.ofNatCore (i.val + 2) (by scalar_tac)) = ok (w7_fn i) := by
          simpa only [hbi, w7_fn] using array_index_usize_eq loc (UScalar.ofNatCore (i.val + 2) (by scalar_tac)) (by rw [hbi]; scalar_tac)
        rw [hloc_pa, mapRes_ok]
      change (do
        let idx ← Array.index_usize AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS (UScalar.ofNatCore i.val (by scalar_tac))
        let q ← Array.index_usize (mapArray trQM31 loc) idx
        ok (q, mapArray trQM31 loc)) = ok (trQM31 (w7_fn i), mapArray trQM31 loc)
      rw [hrow_i, bind_ok, hloc_i, bind_ok])
  have hw7_x1_eq_w7 : w7_x1 = mapArray trQM31 w7_arr := by
    apply array_ext_v; intro j
    rw [hw_x1_get j]; simp only [mapArray_val, List.getElem_map, hw_pa_get j]
  rw [hw7_x1_eq_w7] at hw_x1
  have hint_const_eq : ProverAspis.aspis_statement.poseidon2.INTERNAL = AspisX1.aspis_statement.poseidon2.INTERNAL := by
    unfold ProverAspis.aspis_statement.poseidon2.INTERNAL AspisX1.aspis_statement.poseidon2.INTERNAL; rfl
  have hev_x1_map := AspisRefine.Semantic.state_internal_even_map
  have hod_x1_map := AspisRefine.Semantic.state_internal_odd_map
  have hev_pa_map : core.array.from_fn 7#usize
      ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31 () =
      ok AspisRefine.Semantic.stateInternalEven := by
    have hcl : ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut =
        AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut := by
      funext c x
      unfold ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut
        AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut
      rw [hrows_eq, hint_const_eq]
    have heq : core.array.from_fn 7#usize
        ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31 () =
        core.array.from_fn 7#usize
        AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31 () := by
      unfold core.array.from_fn
      dsimp only [ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31,
        AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31]
      rw [hcl]
    exact heq.trans hev_x1_map
  have hod_pa_map : core.array.from_fn 7#usize
      ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31 () =
      ok AspisRefine.Semantic.stateInternalOdd := by
    have hcl : ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut =
        AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut := by
      funext c x
      unfold ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut
        AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut
      rw [hrows_eq, hint_const_eq]
    have heq : core.array.from_fn 7#usize
        ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31 () =
        core.array.from_fn 7#usize
        AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31 () := by
      unfold core.array.from_fn
      dsimp only [ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31,
        AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31]
      rw [hcl]
    exact heq.trans hod_x1_map
  have hw7_x1_eq : mapArray trQM31 w7_arr = AspisRefine.Semantic.stateInternalWeights (mapArray trQM31 loc) := by
    apply array_ext_v; intro j
    simp only [mapArray_val, List.getElem_map, hw_pa_get j]
    fin_cases j <;>
      simp [w7_fn, AspisRefine.Semantic.stateInternalWeights, AspisRefine.Semantic.arrayAt,
        Array.make, Array.from_val, mapArray_val]
  obtain ⟨ev_x1, hev_x1, cev_x1, _⟩ := AspisRefine.Semantic.state_internal_even_refines (mapArray trQM31 loc)
    (fun j => by simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (hloc j))
  obtain ⟨od_x1, hod_x1, cod_x1, _⟩ := AspisRefine.Semantic.state_internal_odd_refines (mapArray trQM31 loc)
    (fun j => by simp only [AspisRefine.Semantic.arrayAt, mapArray_val, List.getElem_map]; exact canonQM31_tr _ (hloc j))
  have hslice_eq : Array.to_slice (mapArray trQM31 w7_arr) = mapSlice trQM31 (Array.to_slice w7_arr) := by
    apply Slice.ext; simp [Array.to_slice, Slice.from_val, mapSlice_val, mapArray_val]
  rw [← hw7_x1_eq, hslice_eq, pa_qm31_m31_dot_eq_x1] at hev_x1 hod_x1
  cases hev_pa : ProverAspis.aspis_core.field.qm31_m31_dot (Array.to_slice w7_arr) (Array.to_slice AspisRefine.Semantic.stateInternalEven) with
  | vis e k => rw [hev_pa] at hev_x1; simp [mapRes] at hev_x1
  | div => rw [hev_pa] at hev_x1; simp [mapRes] at hev_x1
  | ret even =>
    rw [hev_pa, mapRes_ok] at hev_x1; have eev := ok_inj_l hev_x1; subst eev
    cases hod_pa : ProverAspis.aspis_core.field.qm31_m31_dot (Array.to_slice w7_arr) (Array.to_slice AspisRefine.Semantic.stateInternalOdd) with
    | vis e k => rw [hod_pa] at hod_x1; simp [mapRes] at hod_x1
    | div => rw [hod_pa] at hod_x1; simp [mapRes] at hod_x1
    | ret odd =>
      rw [hod_pa, mapRes_ok] at hod_x1; have eod := ok_inj_l hod_x1; subst eod
      obtain ⟨a, ha_pa, ha_x1, ca⟩ := pa_internal_round_eq_x1 state even hst ((canonQM31_iff _).mpr cev_x1)
      obtain ⟨out, hout_pa, hout_x1, cout⟩ := pa_internal_round_eq_x1 a odd ca ((canonQM31_iff _).mpr cod_x1)
      refine ⟨out, ?_, ?_, cout⟩
      · unfold ProverAspis.aspis_statement.state_only_poseidon.interpolated_internal_pair
        simp only [hw_pa, hev_pa_map, hod_pa_map, lift, bind_tc_eq, hev_pa, hod_pa, ha_pa, hout_pa, bind_ok]
      · unfold AspisX1.aspis_statement.state_only_poseidon.interpolated_internal_pair
        have hev_x1' : AspisX1.aspis_core.field.qm31_m31_dot (Array.to_slice (mapArray trQM31 w7_arr))
            (Array.to_slice AspisRefine.Semantic.stateInternalEven) = ok (trQM31 even) := by
          rw [hslice_eq, pa_qm31_m31_dot_eq_x1, hev_pa, mapRes_ok]
        have hod_x1' : AspisX1.aspis_core.field.qm31_m31_dot (Array.to_slice (mapArray trQM31 w7_arr))
            (Array.to_slice AspisRefine.Semantic.stateInternalOdd) = ok (trQM31 odd) := by
          rw [hslice_eq, pa_qm31_m31_dot_eq_x1, hod_pa, mapRes_ok]
        rw [hw_x1, bind_ok, hev_x1_map, bind_ok, hod_x1_map, bind_ok]
        simp only [lift, bind_ok]
        change Aeneas.Std.bind (AspisX1.aspis_core.field.qm31_m31_dot (Array.to_slice (mapArray trQM31 w7_arr))
          (Array.to_slice AspisRefine.Semantic.stateInternalEven)) _ = _
        rw [hev_x1', bind_ok]
        change Aeneas.Std.bind (AspisX1.aspis_core.field.qm31_m31_dot (Array.to_slice (mapArray trQM31 w7_arr))
          (Array.to_slice AspisRefine.Semantic.stateInternalOdd)) _ = _
        rw [hod_x1', bind_ok, ha_x1, bind_ok, hout_x1]

/-- **Poseidon Oracle Cross-Emission Equivalence (`ProverAspis` ↔ `AspisX1`)**:
On all canonical openings and selectors, both `ProverAspis` and `AspisX1` return `ok` with the
exact same canonical 4-element `QM31` array. -/
theorem pa_poseidon_oracle_eq_x1
    (o : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (s : ProverAspis.aspis_statement.state_only_poseidon.StateOnlyPoseidonSelectors)
    (ho : CanonOpenings o)
    (hsb : PVQM31.CanonQM31 s.block)
    (hsl : ∀ j : Fin 16, PVQM31.CanonQM31 (s.local.val[j.val]'(by rw [s.local.property]; exact j.isLt))) :
    ∃ out : Array ProverAspis.aspis_core.field.QM31 4#usize,
      ProverAspis.aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected o s = ok out ∧
      AspisX1.aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected
        (trOpenings o) (trPoseidonSelectors s) = ok (mapArray trQM31 out) ∧
      (∀ j : Fin 4, PVQM31.CanonQM31 (out.val[j.val]'(by rw [out.property]; exact j.isLt))) := by
  let sl (k : Fin 16) := s.local.val[k.val]'(by rw [s.local.property]; exact k.isLt)
  obtain ⟨q1, hq1, cq1, _⟩ := pa_qm31_add_refines ProverAspis.aspis_core.field.QM31.ZERO (sl 1) PackedBridge.canon_qm31_zero (hsl 1)
  obtain ⟨q3, hq3, cq3, _⟩ := pa_qm31_add_refines q1 (sl 9) cq1 (hsl 9)
  obtain ⟨fl, hfl, cfl, _⟩ := pa_qm31_add_refines q3 (sl 10) cq3 (hsl 10)
  obtain ⟨q6, hq6, cq6, _⟩ := pa_qm31_add_refines ProverAspis.aspis_core.field.QM31.ZERO (sl 2) PackedBridge.canon_qm31_zero (hsl 2)
  obtain ⟨q8, hq8, cq8, _⟩ := pa_qm31_add_refines q6 (sl 3) cq6 (hsl 3)
  obtain ⟨q10, hq10, cq10, _⟩ := pa_qm31_add_refines q8 (sl 4) cq8 (hsl 4)
  obtain ⟨q12, hq12, cq12, _⟩ := pa_qm31_add_refines q10 (sl 5) cq10 (hsl 5)
  obtain ⟨q14, hq14, cq14, _⟩ := pa_qm31_add_refines q12 (sl 6) cq12 (hsl 6)
  obtain ⟨q16, hq16, cq16, _⟩ := pa_qm31_add_refines q14 (sl 7) cq14 (hsl 7)
  obtain ⟨il, hil, cil, _⟩ := pa_qm31_add_refines q16 (sl 8) cq16 (hsl 8)
  obtain ⟨lead, hlead_pa, hlead_x1, clead⟩ := pa_leading_pair_packed_eq_x1 o ho
  obtain ⟨full, hfull_pa, hfull_x1, cfull⟩ := pa_interpolated_full_pair_packed_eq_x1 o.z s.local ho.1 hsl
  obtain ⟨intl, hintl_pa, hintl_x1, cintl⟩ := pa_interpolated_internal_pair_eq_x1 o.z s.local ho.1 hsl
  obtain ⟨p0, hp0_pa, hp0_x1, _⟩ := pa_prepared_qm31_mul_eq_x1_tr (sl 0) (hsl 0)
  obtain ⟨p1, hp1_pa, hp1_x1, _⟩ := pa_prepared_qm31_mul_eq_x1_tr fl cfl
  obtain ⟨p2, hp2_pa, hp2_x1, _⟩ := pa_prepared_qm31_mul_eq_x1_tr il cil
  obtain ⟨pb, hpb_pa, hpb_x1, hpb_mul⟩ := pa_prepared_qm31_mul_eq_x1_tr s.block hsb
  let pw : Array ProverAspis.aspis_core.field.PreparedQm31Multiplier 3#usize := Array.make 3#usize [p0, p1, p2]
  have hm_pw : mapArray trPreparedMul pw = Array.make 3#usize [trPreparedMul p0, trPreparedMul p1, trPreparedMul p2] := by
    apply array_ext_v; intro j; fin_cases j <;> rfl
  -- Now evaluate the final `from_fn 4#usize` cell by cell!
  have hcell : ∀ i : Fin 4, ∃ v : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        (o, intl, pb, pw, lead, full) (UScalar.ofNatCore i.val (by scalar_tac)) =
        ok (v, (o, intl, pb, pw, lead, full)) ∧
      AspisX1.aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        (trOpenings o, mapArray trQM31 intl, trPreparedMul pb, mapArray trPreparedMul pw,
          mapArray trQM31 lead, mapArray trQM31 full) (UScalar.ofNatCore i.val (by scalar_tac)) =
        ok (trQM31 v, (trOpenings o, mapArray trQM31 intl, trPreparedMul pb, mapArray trPreparedMul pw,
          mapArray trQM31 lead, mapArray trQM31 full)) ∧
      PVQM31.CanonQM31 v := by
    intro i
    let iu : Usize := UScalar.ofNatCore i.val (by scalar_tac)
    have hiu_val : iu.val = i.val := by simp [iu]
    have hst_val : (Std.Usize.wrapping_mul 4#usize iu).val = 4 * i.val := by
      have h := usize_wrapping_mul_val 4#usize iu (by rw [hiu_val]; scalar_tac)
      rw [h, hiu_val]; simp
    have hen_val : (Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize iu) 4#usize).val = 4 * i.val + 4 := by
      rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, hst_val, show (4#usize).val = 4 from rfl]
      apply Nat.mod_eq_of_lt; have hsz := usize_size_ge_pb; omega
    have hlen_s : (o.succ_z.val.slice (4 * i.val) (4 * i.val + 4)).length = (4#usize).val := by
      simp only [List.slice, List.length_drop, List.length_take, o.succ_z.property]; scalar_tac
    have hlen_i : (intl.val.slice (4 * i.val) (4 * i.val + 4)).length = (4#usize).val := by
      simp only [List.slice, List.length_drop, List.length_take, intl.property]; scalar_tac
    let arr_s : Array ProverAspis.aspis_core.field.QM31 4#usize :=
      Array.from (o.succ_z.val.slice (4 * i.val) (4 * i.val + 4)) hlen_s
    let arr_i : Array ProverAspis.aspis_core.field.QM31 4#usize :=
      Array.from (intl.val.slice (4 * i.val) (4 * i.val + 4)) hlen_i
    obtain ⟨tgt_x1, htgt_x1, ctgt_x1, _⟩ := AspisRefine.qm31_pack_base4_refines (Array.to_slice (mapArray trQM31 arr_s))
      (by simp [Array.to_slice, Slice.from_val, (mapArray trQM31 arr_s).property])
      (by intro x hx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
          have hj4 : j < 4 := by simpa [Array.to_slice, Slice.from_val, (mapArray trQM31 arr_s).property] using hj
          have hget : (Array.to_slice (mapArray trQM31 arr_s)).val[j]'hj =
              trQM31 (o.succ_z.val[4 * i.val + j]'(by rw [o.succ_z.property]; scalar_tac)) := by
            simp [Array.to_slice, Slice.from_val, mapArray_val, arr_s, Array.from_val, List.slice]
          rw [hget]; exact canonQM31_tr _ (ho.2.1 ⟨4 * i.val + j, by omega⟩))
    obtain ⟨int_x1, hint_x1, cint_x1, _⟩ := AspisRefine.qm31_pack_base4_refines (Array.to_slice (mapArray trQM31 arr_i))
      (by simp [Array.to_slice, Slice.from_val, (mapArray trQM31 arr_i).property])
      (by intro x hx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
          have hj4 : j < 4 := by simpa [Array.to_slice, Slice.from_val, (mapArray trQM31 arr_i).property] using hj
          have hget : (Array.to_slice (mapArray trQM31 arr_i)).val[j]'hj =
              trQM31 (intl.val[4 * i.val + j]'(by rw [intl.property]; scalar_tac)) := by
            simp [Array.to_slice, Slice.from_val, mapArray_val, arr_i, Array.from_val, List.slice]
          rw [hget]; exact canonQM31_tr _ (cintl ⟨4 * i.val + j, by omega⟩))
    rw [pa_qm31_pack_base4_eq_x1_arr4] at htgt_x1 hint_x1
    cases htgt_pa : ProverAspis.aspis_core.field.qm31_pack_base4 (Array.to_slice arr_s) with
    | vis e k => rw [htgt_pa] at htgt_x1; simp [mapRes] at htgt_x1
    | div => rw [htgt_pa] at htgt_x1; simp [mapRes] at htgt_x1
    | ret tgt =>
      rw [htgt_pa, mapRes_ok] at htgt_x1; have etgt := ok_inj_l htgt_x1; subst etgt
      cases hint_pa : ProverAspis.aspis_core.field.qm31_pack_base4 (Array.to_slice arr_i) with
      | vis e k => rw [hint_pa] at hint_x1; simp [mapRes] at hint_x1
      | div => rw [hint_pa] at hint_x1; simp [mapRes] at hint_x1
      | ret intp =>
        rw [hint_pa, mapRes_ok] at hint_x1; have eint := ok_inj_l hint_x1; subst eint
        have ctgt : PVQM31.CanonQM31 tgt := (canonQM31_iff _).mpr ctgt_x1
        have cintp : PVQM31.CanonQM31 intp := (canonQM31_iff _).mpr cint_x1
        obtain ⟨d1, hd1_pa, cd1, _⟩ := pa_qm31_sub_refines tgt (lead.val[i.val]'(by rw [lead.property]; exact i.isLt)) ctgt (clead i)
        obtain ⟨d3, hd3_pa, cd3, _⟩ := pa_qm31_sub_refines tgt (full.val[i.val]'(by rw [full.property]; exact i.isLt)) ctgt (cfull i)
        obtain ⟨d4, hd4_pa, cd4, _⟩ := pa_qm31_sub_refines tgt intp ctgt cintp
        -- `qm31_sum_products3_prepared` canonicality from X1's `AspisRefine.qm31_sum_products3_prepared_refines`
        have hp0_inv : AspisRefine.PreparedInv (trPreparedMul p0) (trQM31 (sl 0)) := by
          obtain ⟨p', hp', hinv'⟩ := AspisRefine.prepared_new_invariant (trQM31 (sl 0)) (canonQM31_tr _ (hsl 0))
          have : trPreparedMul p0 = p' := ok_inj_l (hp0_x1.symm.trans hp')
          rwa [this]
        have hp1_inv : AspisRefine.PreparedInv (trPreparedMul p1) (trQM31 fl) := by
          obtain ⟨p', hp', hinv'⟩ := AspisRefine.prepared_new_invariant (trQM31 fl) (canonQM31_tr _ cfl)
          have : trPreparedMul p1 = p' := ok_inj_l (hp1_x1.symm.trans hp')
          rwa [this]
        have hp2_inv : AspisRefine.PreparedInv (trPreparedMul p2) (trQM31 il) := by
          obtain ⟨p', hp', hinv'⟩ := AspisRefine.prepared_new_invariant (trQM31 il) (canonQM31_tr _ cil)
          have : trPreparedMul p2 = p' := ok_inj_l (hp2_x1.symm.trans hp')
          rwa [this]
        obtain ⟨q5_x1, hq5_x1, cq5_x1, _⟩ := AspisRefine.qm31_sum_products3_prepared_refines
          (trPreparedMul p0) (trPreparedMul p1) (trPreparedMul p2)
          (trQM31 (sl 0)) (trQM31 fl) (trQM31 il)
          (trQM31 d1) (trQM31 d3) (trQM31 d4)
          hp0_inv hp1_inv hp2_inv
          (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> exact canonQM31_tr _ (by assumption))
        have hmpw : Array.make 3#usize [trPreparedMul p0, trPreparedMul p1, trPreparedMul p2] = mapArray trPreparedMul pw := by
          apply array_ext_v; intro k; fin_cases k <;> rfl
        have hm3d : Array.make 3#usize [trQM31 d1, trQM31 d3, trQM31 d4] = mapArray trQM31 (Array.make 3#usize [d1, d3, d4]) := by
          apply array_ext_v; intro k; fin_cases k <;> rfl
        rw [hmpw, hm3d, pa_qm31_sum_products3_prepared_eq_x1] at hq5_x1
        cases hq5_pa : ProverAspis.aspis_core.field.qm31_sum_products3_prepared pw (Array.make 3#usize [d1, d3, d4]) with
        | vis e k => rw [hq5_pa] at hq5_x1; simp [mapRes] at hq5_x1
        | div => rw [hq5_pa] at hq5_x1; simp [mapRes] at hq5_x1
        | ret q5 =>
          rw [hq5_pa, mapRes_ok] at hq5_x1; have eq5 := ok_inj_l hq5_x1; subst eq5
          obtain ⟨q6, hq6_pa, hq6_x1, cq6⟩ := hpb_mul q5 ((canonQM31_iff _).mpr cq5_x1)
          let rng : core.ops.range.Range Usize :=
            { start := Std.Usize.wrapping_mul 4#usize iu
              «end» := Std.Usize.wrapping_add (Std.Usize.wrapping_mul 4#usize iu) 4#usize }
          have hrng_le : rng.start ≤ rng.«end» := by
            show rng.start.val ≤ rng.«end».val; dsimp [rng]; rw [hst_val, hen_val]; omega
          have his_pa : core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice ProverAspis.aspis_core.field.QM31))
              o.succ_z rng = ok (Array.to_slice arr_s) := by
            unfold core.array.Array.index core.ops.index.IndexSlice
              core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
            dsimp only
            obtain ⟨s', hs', hs'val⟩ := wp_to_ok_l (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
              rng (Array.to_slice o.succ_z) hrng_le
              (by dsimp [rng]; rw [hen_val]; simp [Array.to_slice, Slice.from_val, o.succ_z.property]; scalar_tac))
            rw [hs']; apply congrArg ok; apply Slice.ext
            simpa [rng, Array.to_slice, Slice.from_val, arr_s, Array.from_val, hst_val, hen_val] using hs'val.1
          have hii_pa : core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice ProverAspis.aspis_core.field.QM31))
              intl rng = ok (Array.to_slice arr_i) := by
            unfold core.array.Array.index core.ops.index.IndexSlice
              core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
            dsimp only
            obtain ⟨s', hs', hs'val⟩ := wp_to_ok_l (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
              rng (Array.to_slice intl) hrng_le
              (by dsimp [rng]; rw [hen_val]; simp [Array.to_slice, Slice.from_val, intl.property]; scalar_tac))
            rw [hs']; apply congrArg ok; apply Slice.ext
            simpa [rng, Array.to_slice, Slice.from_val, arr_i, Array.from_val, hst_val, hen_val] using hs'val.1
          have his_x1 : core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice AspisX1.aspis_core.field.QM31))
              (trOpenings o).succ_z rng =
              ok (Array.to_slice (mapArray trQM31 arr_s)) := by
            unfold core.array.Array.index core.ops.index.IndexSlice
              core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
            dsimp only
            obtain ⟨s', hs', hs'val⟩ := wp_to_ok_l (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
              rng (Array.to_slice (trOpenings o).succ_z) hrng_le
              (by dsimp [rng]; rw [hen_val]; simp [Array.to_slice, Slice.from_val, trOpenings, mapArray_val, o.succ_z.property]; scalar_tac))
            rw [hs']; apply congrArg ok; apply Slice.ext
            simpa [rng, Array.to_slice, Slice.from_val, trOpenings, mapArray_val, arr_s, Array.from_val,
              hst_val, hen_val, List.slice, List.map_take, List.map_drop] using hs'val.1
          have hii_x1 : core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice AspisX1.aspis_core.field.QM31))
              (mapArray trQM31 intl) rng =
              ok (Array.to_slice (mapArray trQM31 arr_i)) := by
            unfold core.array.Array.index core.ops.index.IndexSlice
              core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
            dsimp only
            obtain ⟨s', hs', hs'val⟩ := wp_to_ok_l (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
              rng (Array.to_slice (mapArray trQM31 intl)) hrng_le
              (by dsimp [rng]; rw [hen_val]; simp [Array.to_slice, Slice.from_val, mapArray_val, intl.property]; scalar_tac))
            rw [hs']; apply congrArg ok; apply Slice.ext
            simpa [rng, Array.to_slice, Slice.from_val, mapArray_val, arr_i, Array.from_val,
              hst_val, hen_val, List.slice, List.map_take, List.map_drop] using hs'val.1
          have hlead_i : Array.index_usize lead iu = ok (lead.val[i.val]'(by rw [lead.property]; exact i.isLt)) := by
            rw [array_index_usize_eq lead iu (by scalar_tac)]; simp only [hiu_val]
          have hfull_i : Array.index_usize full iu = ok (full.val[i.val]'(by rw [full.property]; exact i.isLt)) := by
            rw [array_index_usize_eq full iu (by scalar_tac)]; simp only [hiu_val]
          refine ⟨q6, ?_, ?_, cq6⟩
          · unfold ProverAspis.aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
            simp only [lift, bind_tc_eq, bind_ok]
            change Aeneas.Std.bind (core.array.Array.index _ o.succ_z rng) _ = _
            rw [his_pa, bind_ok, htgt_pa, bind_ok]
            change Aeneas.Std.bind (core.array.Array.index _ intl rng) _ = _
            rw [hii_pa, bind_ok, hint_pa, bind_ok, hlead_i, bind_ok, hd1_pa, bind_ok,
              hfull_i, bind_ok, hd3_pa, bind_ok, hd4_pa, bind_ok, hq5_pa, bind_ok, hq6_pa, bind_ok]
          · unfold AspisX1.aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
            have htgt_x1' : AspisX1.aspis_core.field.qm31_pack_base4 (Array.to_slice (mapArray trQM31 arr_s)) = ok (trQM31 tgt) := by
              rw [pa_qm31_pack_base4_eq_x1_arr4, htgt_pa, mapRes_ok]
            have hint_x1' : AspisX1.aspis_core.field.qm31_pack_base4 (Array.to_slice (mapArray trQM31 arr_i)) = ok (trQM31 intp) := by
              rw [pa_qm31_pack_base4_eq_x1_arr4, hint_pa, mapRes_ok]
            have hq5_x1' : AspisX1.aspis_core.field.qm31_sum_products3_prepared (mapArray trPreparedMul pw)
                (Array.make 3#usize [trQM31 d1, trQM31 d3, trQM31 d4]) = ok (trQM31 q5) := by
              rw [hm3d, pa_qm31_sum_products3_prepared_eq_x1, hq5_pa, mapRes_ok]
            have hlead_i_x1 : Array.index_usize (mapArray trQM31 lead) iu = ok (trQM31 (lead.val[i.val]'(by rw [lead.property]; exact i.isLt))) := by
              rw [array_index_usize_map, hlead_i, mapRes_ok]
            have hfull_i_x1 : Array.index_usize (mapArray trQM31 full) iu = ok (trQM31 (full.val[i.val]'(by rw [full.property]; exact i.isLt))) := by
              rw [array_index_usize_map, hfull_i, mapRes_ok]
            have hd1_x1 : AspisX1.aspis_core.field.QM31.sub (trQM31 tgt) (trQM31 (lead.val[i.val]'(by rw [lead.property]; exact i.isLt))) = ok (trQM31 d1) := by
              rw [pa_qm31_sub_eq_x1, hd1_pa, mapRes_ok]
            have hd3_x1 : AspisX1.aspis_core.field.QM31.sub (trQM31 tgt) (trQM31 (full.val[i.val]'(by rw [full.property]; exact i.isLt))) = ok (trQM31 d3) := by
              rw [pa_qm31_sub_eq_x1, hd3_pa, mapRes_ok]
            have hd4_x1 : AspisX1.aspis_core.field.QM31.sub (trQM31 tgt) (trQM31 intp) = ok (trQM31 d4) := by
              rw [pa_qm31_sub_eq_x1, hd4_pa, mapRes_ok]
            simp only [lift, bind_tc_eq, bind_ok]
            change Aeneas.Std.bind (core.array.Array.index _ (trOpenings o).succ_z rng) _ = _
            rw [his_x1, bind_ok, htgt_x1', bind_ok]
            change Aeneas.Std.bind (core.array.Array.index _ (mapArray trQM31 intl) rng) _ = _
            rw [hii_x1, bind_ok, hint_x1', bind_ok, hlead_i_x1, bind_ok, hd1_x1, bind_ok,
              hfull_i_x1, bind_ok, hd3_x1, bind_ok, hd4_x1, bind_ok, hq5_x1', bind_ok, hq6_x1, bind_ok]
  choose vf hvf_pa hvf_x1 cvf using hcell
  obtain ⟨out, hout_pa, eout⟩ := pa_from_fn_eval 4#usize
    ProverAspis.aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (o, intl, pb, pw, lead, full) vf hvf_pa
  obtain ⟨out_x1, hout_x1, eout_x1⟩ := pa_from_fn_eval 4#usize
    AspisX1.aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
    (trOpenings o, mapArray trQM31 intl, trPreparedMul pb, mapArray trPreparedMul pw,
      mapArray trQM31 lead, mapArray trQM31 full) (fun i => trQM31 (vf i)) hvf_x1
  have hout_eq : out_x1 = mapArray trQM31 out := by
    apply array_ext_v; intro j
    rw [eout_x1 j]; simp only [mapArray_val, List.getElem_map, eout j]
  rw [hout_eq] at hout_x1
  have hsl_idx : ∀ (k : Fin 16) (ku : Usize), ku.val = k.val → Array.index_usize s.local ku = ok (sl k) := by
    intro k ku hku
    rw [array_index_usize_eq s.local ku (by scalar_tac)]
    simp only [sl, hku]
  refine ⟨out, ?_, ?_, fun j => by rw [eout j]; exact cvf j⟩
  · unfold ProverAspis.aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected
    simp only [hsl_idx 0 0#usize rfl, hsl_idx 1 1#usize rfl, hsl_idx 2 2#usize rfl,
      hsl_idx 3 3#usize rfl, hsl_idx 4 4#usize rfl, hsl_idx 5 5#usize rfl,
      hsl_idx 6 6#usize rfl, hsl_idx 7 7#usize rfl, hsl_idx 8 8#usize rfl,
      hsl_idx 9 9#usize rfl, hsl_idx 10 10#usize rfl, bind_ok]
    rw [hq1, bind_ok, hq3, bind_ok, hfl, bind_ok, hq6, bind_ok, hq8, bind_ok, hq10, bind_ok,
      hq12, bind_ok, hq14, bind_ok, hq16, bind_ok, hil, bind_ok,
      hlead_pa, bind_ok, hfull_pa, bind_ok, hintl_pa, bind_ok,
      hp0_pa, bind_ok, hp1_pa, bind_ok, hp2_pa, bind_ok, hpb_pa, bind_ok]
    exact hout_pa
  · unfold AspisX1.aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected
    simp only [trPoseidonSelectors, array_index_usize_map,
      hsl_idx 0 0#usize rfl, hsl_idx 1 1#usize rfl, hsl_idx 2 2#usize rfl,
      hsl_idx 3 3#usize rfl, hsl_idx 4 4#usize rfl, hsl_idx 5 5#usize rfl,
      hsl_idx 6 6#usize rfl, hsl_idx 7 7#usize rfl, hsl_idx 8 8#usize rfl,
      hsl_idx 9 9#usize rfl, hsl_idx 10 10#usize rfl,
      mapRes_ok, ← trQM31_zero_l, bind_ok]
    rw [pa_qm31_add_eq_x1, hq1, mapRes_ok, bind_ok,
      pa_qm31_add_eq_x1, hq3, mapRes_ok, bind_ok,
      pa_qm31_add_eq_x1, hfl, mapRes_ok, bind_ok,
      pa_qm31_add_eq_x1, hq6, mapRes_ok, bind_ok,
      pa_qm31_add_eq_x1, hq8, mapRes_ok, bind_ok,
      pa_qm31_add_eq_x1, hq10, mapRes_ok, bind_ok,
      pa_qm31_add_eq_x1, hq12, mapRes_ok, bind_ok,
      pa_qm31_add_eq_x1, hq14, mapRes_ok, bind_ok,
      pa_qm31_add_eq_x1, hq16, mapRes_ok, bind_ok,
      pa_qm31_add_eq_x1, hil, mapRes_ok, bind_ok,
      hlead_x1, bind_ok,
      show (trOpenings o).z = mapArray trQM31 o.z from rfl,
      hfull_x1, bind_ok, hintl_x1, bind_ok,
      hp0_x1, bind_ok, hp1_x1, bind_ok, hp2_x1, bind_ok, hpb_x1, bind_ok, ← hm_pw]
    exact hout_x1

/-! ## 5. `equality_value` Cross-Emission Equivalence -/

theorem pa_equality_value_eq_x1
    (left right : Array ProverAspis.aspis_core.field.QM31 10#usize)
    (hl : ∀ j : Fin 10, PVQM31.CanonQM31 (left.val[j.val]'(by rw [left.property]; exact j.isLt)))
    (hr : ∀ j : Fin 10, PVQM31.CanonQM31 (right.val[j.val]'(by rw [right.property]; exact j.isLt))) :
    ∃ out : ProverAspis.aspis_core.field.QM31,
      ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value left right = ok out ∧
      AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value
        (mapArray trQM31 left) (mapArray trQM31 right) = ok (trQM31 out) ∧
      PVQM31.CanonQM31 out := by
  have hcell : ∀ (a b : ProverAspis.aspis_core.field.QM31), PVQM31.CanonQM31 a → PVQM31.CanonQM31 b →
      ∃ z, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call () (a, b) = ok z ∧
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call () (trQM31 a, trQM31 b) = ok (trQM31 z) ∧
        PVQM31.CanonQM31 z := by
    intro a b ha hb
    obtain ⟨ab, hab_pa, hab_x1, cab⟩ := pa_qm31_mul_eq_x1 a b ha hb
    obtain ⟨q, hq_pa, cq, _⟩ := pa_qm31_sub_refines ProverAspis.aspis_core.field.QM31.ONE a PackedBridge.canon_qm31_one ha
    obtain ⟨q1, hq1_pa, cq1, _⟩ := pa_qm31_sub_refines q b cq hb
    obtain ⟨q2, hq2_pa, cq2, _⟩ := pa_qm31_add_refines q1 ab cq1 cab
    obtain ⟨q3, hq3_pa, cq3, _⟩ := pa_qm31_add_refines q2 ab cq2 cab
    refine ⟨q3, ?_, ?_, cq3⟩
    · simp [ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call,
        hab_pa, hq_pa, hq1_pa, hq2_pa, hq3_pa]
    · simp [AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call,
        hab_x1, ← trQM31_one_l, pa_qm31_sub_eq_x1, pa_qm31_add_eq_x1, hq_pa, hq1_pa, hq2_pa, hq3_pa, mapRes_ok]
  have hlen_pa : left.to_slice.len = 10#usize := by
    apply UScalar.eq_of_val_eq; simp [Array.to_slice, Slice.len, Slice.from_val, left.property]
  have hlen_x1 : (mapArray trQM31 left).to_slice.len = 10#usize := by
    apply UScalar.eq_of_val_eq; simp [Array.to_slice, Slice.len, Slice.from_val, (mapArray trQM31 left).property]
  have hloop : ∀ (k : Nat) (idx : Usize) (hk : idx.val + k = 10)
      (prod : ProverAspis.aspis_core.field.QM31), PVQM31.CanonQM31 prod →
      ∃ out, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop left right prod idx = ok out ∧
        AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop
          (mapArray trQM31 left) (mapArray trQM31 right) (trQM31 prod) idx = ok (trQM31 out) ∧
        PVQM31.CanonQM31 out := by
    intro k; induction k with
    | zero =>
      intro idx hk prod cprod
      refine ⟨prod, ?_, ?_, cprod⟩
      · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop
        rw [loop.eq_1]
        simp [uncurry, ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body,
          Array.to_slice, Slice.from_val, left.property, lift, bind_ok,
          show ¬(idx.val < 10) from by omega, show ¬(idx < 10#usize) from by intro h; scalar_tac]
      · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop
        rw [loop.eq_1]
        simp [uncurry, AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body,
          Array.to_slice, Slice.from_val, (mapArray trQM31 left).property, lift, bind_ok,
          show ¬(idx.val < 10) from by omega, show ¬(idx < 10#usize) from by intro h; scalar_tac]
    | succ k ih =>
      intro idx hk prod cprod
      have hlt : idx < 10#usize := by scalar_tac
      obtain ⟨z, hz_pa, hz_x1, cz⟩ := hcell (left.val[idx.val]'(by rw [left.property]; scalar_tac))
        (right.val[idx.val]'(by rw [right.property]; scalar_tac)) (hl ⟨idx.val, by omega⟩) (hr ⟨idx.val, by omega⟩)
      obtain ⟨p1, hp1_pa, hp1_x1, cp1⟩ := pa_qm31_mul_eq_x1 prod z cprod cz
      have hidx1_val : (Std.Usize.wrapping_add idx 1#usize).val = idx.val + 1 := by
        rw [Std.Usize.wrapping_add, UScalar.wrapping_add_val_eq, show (1#usize).val = 1 from rfl]
        apply Nat.mod_eq_of_lt; have hsz := usize_size_ge_pb; omega
      obtain ⟨out, hpa, hx1, cout⟩ := ih (Std.Usize.wrapping_add idx 1#usize) (by omega) p1 cp1
      refine ⟨out, ?_, ?_, cout⟩
      · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop
        rw [loop.eq_1]
        have hbody : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body
            left right prod idx = ok (.cont (p1, Std.Usize.wrapping_add idx 1#usize)) := by
          unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body
          simp only [hlen_pa, hlt, ↓reduceIte, array_index_usize_eq left idx (by scalar_tac),
            array_index_usize_eq right idx (by scalar_tac), hz_pa, hp1_pa, lift, bind_tc_eq, bind_ok]
        simp only [uncurry, hbody, bind_ok]; exact hpa
      · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop
        rw [loop.eq_1]
        have hbody : AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body
            (mapArray trQM31 left) (mapArray trQM31 right) (trQM31 prod) idx =
            ok (.cont (trQM31 p1, Std.Usize.wrapping_add idx 1#usize)) := by
          unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value_loop.body
          simp only [hlen_x1, hlt, ↓reduceIte, array_index_usize_map, array_index_usize_eq left idx (by scalar_tac),
            array_index_usize_eq right idx (by scalar_tac), mapRes_ok, hz_x1, hp1_x1, lift, bind_tc_eq, bind_ok]
        simp only [uncurry, hbody, bind_ok]; exact hx1
  obtain ⟨p0, hp0_pa, hp0_x1, cp0⟩ := hcell (left.val[(0#usize).val]'(by rw [left.property]; scalar_tac))
    (right.val[(0#usize).val]'(by rw [right.property]; scalar_tac)) (hl 0) (hr 0)
  obtain ⟨out, hpa, hx1, cout⟩ := hloop 9 1#usize rfl p0 cp0
  refine ⟨out, ?_, ?_, cout⟩
  · unfold ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value
    simp only [array_index_usize_eq left 0#usize (by scalar_tac), array_index_usize_eq right 0#usize (by scalar_tac),
      hp0_pa, hpa, bind_ok]
  · unfold AspisX1.aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value
    simp only [array_index_usize_map, array_index_usize_eq left 0#usize (by scalar_tac),
      array_index_usize_eq right 0#usize (by scalar_tac), mapRes_ok, hp0_x1, hx1, bind_ok]

end PoseidonBridge

#print axioms PoseidonBridge.pa_selectors_boxed_at_point_eq_x1
#print axioms PoseidonBridge.pa_poseidon_selectors_eq_x1
#print axioms PoseidonBridge.pa_poseidon_oracle_eq_x1
#print axioms PoseidonBridge.pa_equality_value_eq_x1

end CpVerif
