import AspisSemanticHorner
import AspisQM31MulAddRefine
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe.r1_semantic

/-- Symbolic descending evaluation. The subtraction is nonwrapping on every
iteration; the source mul_add is refined without expanding its field terms. -/
theorem semantic_value_loop_refines
    (a : Array aspis_core.field.QM31 28#usize)
    (alpha : Array aspis_core.field.QM31 10#usize) (round i : Usize)
    (c : aspis_core.field.QM31) (hr : round.val < 10) (hi : i.val ≤ 28)
    (ha : ∀ j, CanonQM31 (arrayAt a j))
    (ht : CanonQM31 (arrayAt alpha ⟨round.val,by scalar_tac⟩)) (hc : CanonQM31 c) :
    ∃ z, semantic_value_loop a alpha round c i = .ok z ∧ CanonQM31 z ∧
      absQM31 z = (a.val.take i.val).foldr
        (fun x acc => acc * absQM31 (arrayAt alpha ⟨round.val,by scalar_tac⟩) + absQM31 x)
        (absQM31 c) := by
  by_cases hz : i.val = 0
  · refine ⟨c, ?_, hc, by simp [hz]⟩
    unfold semantic_value_loop
    rw [loop.eq_1]
    simp [semantic_value_loop.body,hz,UScalar.lt_equiv,uncurry]
  · let j := Usize.wrapping_sub i 1#usize
    have hj : j.val = i.val - 1 := usize_sub_no_wrap i 1#usize (by scalar_tac)
    have hja : j.val < a.val.length := by have := a.property; scalar_tac
    let x := arrayAt a ⟨j.val,by scalar_tac⟩
    obtain ⟨v,hv,cv,ev⟩ := qm31_mul_add_refines c
      (arrayAt alpha ⟨round.val,by scalar_tac⟩) x hc ht (ha _)
    obtain ⟨z,he,ce,ee⟩ := semantic_value_loop_refines a alpha round j v hr (by omega) ha ht cv
    refine ⟨z, ?_, ce, ?_⟩
    · have hgt : i > 0#usize := by scalar_tac
      have body : semantic_value_loop.body a alpha round c i = .ok (.cont (v,j)) := by
        simp only [semantic_value_loop.body,hgt,↓reduceIte,lift,bind_ok]
        rw [array_index_at alpha round (by scalar_tac),array_index_at a j (by scalar_tac)]
        simp only [bind_tc_ok,bind_ok]
        change (do let value1 ← aspis_core.field.QM31.mul_add c
                    (arrayAt alpha ⟨round.val,by scalar_tac⟩) x
                   Result.ok (ControlFlow.cont (value1,j))) = _
        simp only [hv,bind_ok,bind_tc_ok]
      unfold semantic_value_loop
      rw [loop.eq_1]
      simp only [uncurry,body,bind_ok]
      change semantic_value_loop a alpha round v j = .ok z
      exact he
    · rw [ee,ev]
      have he : a.val.take i.val = a.val.take j.val ++ [x] := by
        rw [show i.val=j.val+1 by omega,List.take_succ_eq_append_getElem hja]
        rfl
      rw [he,List.foldr_append]
      rfl
termination_by i.val
decreasing_by change j.val < i.val; omega

/-- Complete source evaluation on the model round domain. -/
theorem semantic_value_refines
    (a : Array aspis_core.field.QM31 28#usize)
    (alpha : Array aspis_core.field.QM31 10#usize) (round : Usize)
    (hr : round.val < 10) (ha : ∀ j, CanonQM31 (arrayAt a j))
    (ht : CanonQM31 (arrayAt alpha ⟨round.val,by scalar_tac⟩)) :
    ∃ z, semantic_value a alpha round = .ok z ∧ CanonQM31 z ∧
      absQM31 z = a.val.foldr
        (fun x acc => acc * absQM31 (arrayAt alpha ⟨round.val,by scalar_tac⟩) + absQM31 x) 0 := by
  obtain ⟨z,hz,cz,ez⟩ := semantic_value_loop_refines a alpha round 28#usize
    aspis_core.field.QM31.ZERO hr (by scalar_tac) ha ht qm31_zero_canon
  refine ⟨z,hz,cz,?_⟩
  have htake : a.val.take (28#usize).val = a.val := List.take_of_length_le (by rw [a.property])
  simpa only [absQM31_zero, htake] using ez

/-- Outside the model round domain the first alpha read aborts. -/
theorem semantic_value_outside
    (a : Array aspis_core.field.QM31 28#usize)
    (alpha : Array aspis_core.field.QM31 10#usize) (round : Usize) (hr : 10 ≤ round.val) :
    semantic_value a alpha round = .fail .arrayOutOfBounds := by
  have hx : Array.index_usize alpha round = .fail .arrayOutOfBounds := by
    have hn : alpha.val.length ≤ round.val := by have := alpha.property; scalar_tac
    simp only [Array.index_usize,Array.getElem?_Usize_eq,List.getElem?_eq_none hn]
  unfold semantic_value semantic_value_loop
  rw [loop.eq_1]
  simp only [uncurry,semantic_value_loop.body]
  simp only [show 28#usize > 0#usize by scalar_tac,↓reduceIte,lift,bind_ok,hx,bind_fail]

#print axioms semantic_value_loop_refines
#print axioms semantic_value_refines
#print axioms semantic_value_outside
end AspisRefine.Semantic
