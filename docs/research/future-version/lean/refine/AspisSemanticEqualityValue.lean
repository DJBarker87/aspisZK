import AspisSemanticEqualityFactor
import AspisSemanticFrontierBytes
import R0P.SemDecision
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

abbrev PointArray := Array aspis_core.field.QM31 10#usize

noncomputable def equalityFactors (a b : PointArray) : List AspisV8R15.ExactTowerBase.QM31Exact :=
  List.ofFn (fun i : Fin 10 =>
    1 - absQM31 (arrayAt a i) - absQM31 (arrayAt b i) +
      absQM31 (arrayAt a i) * absQM31 (arrayAt b i) +
      absQM31 (arrayAt a i) * absQM31 (arrayAt b i))

theorem equality_loop_refines (a b : PointArray) (product : aspis_core.field.QM31) (i : Usize)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) (hb : ∀ j, CanonQM31 (arrayAt b j))
    (hp : CanonQM31 product) :
    ∃ z, equality_value_loop a b product i = .ok z ∧ CanonQM31 z ∧
      absQM31 z = absQM31 product * ((equalityFactors a b).drop i.val).prod := by
  have hlen : (equalityFactors a b).length = 10 := by simp only [equalityFactors, List.length_ofFn]
  by_cases hi : i.val < 10
  · let j : Fin 10 := ⟨i.val, hi⟩
    obtain ⟨q, hq, cq, eq⟩ := equality_factor_refines (arrayAt a j) (arrayAt b j) (ha j) (hb j)
    simp only [j] at hq
    obtain ⟨p1, hp1, cp1, ep1⟩ := qm31_mul_refines product q hp cq
    let i1 := Usize.wrapping_add i 1#usize
    have hi1 : i1.val = i.val + 1 := by
      dsimp only [i1]
      rw [Usize.wrapping_add_val_eq]
      have hmax : 11 < (UScalar.size UScalarTy.Usize) := by
        rw [UScalar.size_UScalarTyUsize]
        scalar_tac
      simp only [show (1#usize).val = 1 from by scalar_tac]
      exact Nat.mod_eq_of_lt (by omega)
    have hdec : 10 - i1.val < 10 - i.val := by omega
    obtain ⟨z, hz, cz, ez⟩ := equality_loop_refines a b p1 i1 ha hb cp1
    refine ⟨z, ?_, cz, ?_⟩
    · have hbody : equality_value_loop.body a b product i = .ok (.cont (p1, i1)) := by
        have hl : (Slice.len (Array.to_slice a)).val = 10 := by simp [Slice.len]
        have hg : i < Slice.len (Array.to_slice a) := by scalar_tac
        simp only [equality_value_loop.body, Aeneas.Std.lift, bind_ok, hg, ↓reduceIte,
          array_index_at a i (by simpa using hi), array_index_at b i (by simpa using hi),
          hq, hp1, i1]
      unfold equality_value_loop
      rw [loop.eq_1]
      simp only [Aeneas.Std.uncurry, hbody, bind_ok]
      exact hz
    · rw [ez, ep1, eq, hi1]
      rw [List.drop_eq_getElem_cons (by omega : i.val < (equalityFactors a b).length), List.prod_cons]
      simp only [equalityFactors, List.getElem_ofFn, j]
      ring
  · refine ⟨product, ?_, hp, ?_⟩
    · have hl : (Slice.len (Array.to_slice a)).val = 10 := by simp [Slice.len]
      have hg : ¬ i < Slice.len (Array.to_slice a) := by scalar_tac
      unfold equality_value_loop
      rw [loop.eq_1]
      simp [equality_value_loop.body, Aeneas.Std.uncurry, Aeneas.Std.lift, hg, hi]
    · rw [List.drop_eq_nil_of_le (by omega : (equalityFactors a b).length ≤ i.val)]
      simp
termination_by 10 - i.val
decreasing_by exact hdec

theorem equality_value_refines (a b : PointArray)
    (ha : ∀ j, CanonQM31 (arrayAt a j)) (hb : ∀ j, CanonQM31 (arrayAt b j)) :
    ∃ z, equality_value a b = .ok z ∧ CanonQM31 z ∧
      absQM31 z = R0P.SemSource.eqValue
        (fun j => absQM31 (arrayAt a j)) (fun j => absQM31 (arrayAt b j)) := by
  let j0 : Fin 10 := 0
  have h0a : Array.index_usize a 0#usize = .ok (arrayAt a j0) := by
    simpa [j0] using array_index_at a 0#usize (by decide)
  have h0b : Array.index_usize b 0#usize = .ok (arrayAt b j0) := by
    simpa [j0] using array_index_at b 0#usize (by decide)
  obtain ⟨q, hq, cq, eq⟩ := equality_factor_refines (arrayAt a j0) (arrayAt b j0) (ha j0) (hb j0)
  have hi1 : (1#usize).val = 1 := by scalar_tac
  have hlen : (equalityFactors a b).length = 10 := by
    simp only [equalityFactors, List.length_ofFn]
  obtain ⟨z, hz, cz, ez⟩ := equality_loop_refines a b q 1#usize ha hb cq
  refine ⟨z, ?_, cz, ?_⟩
  · simpa only [equality_value, h0a, h0b, bind_ok, hq] using hz
  · rw [ez, eq, hi1]
    change _ = ∏ j : Fin 10,
      (1 - absQM31 (arrayAt a j) - absQM31 (arrayAt b j) +
      absQM31 (arrayAt a j) * absQM31 (arrayAt b j) +
      absQM31 (arrayAt a j) * absQM31 (arrayAt b j))
    rw [← List.prod_ofFn]
    change _ = (equalityFactors a b).prod
    have he : (equalityFactors a b) =
        (equalityFactors a b)[0]'(by omega) ::
          (equalityFactors a b).drop 1 := by
      simpa only [List.drop_zero] using (List.drop_eq_getElem_cons (l := equalityFactors a b) (i := 0)
        (by omega))
    conv_rhs => rw [he, List.prod_cons]
    congr 1
    try simp only [equalityFactors, List.getElem_ofFn, j0]

#print axioms equality_loop_refines
#print axioms equality_value_refines
end AspisRefine.Semantic
