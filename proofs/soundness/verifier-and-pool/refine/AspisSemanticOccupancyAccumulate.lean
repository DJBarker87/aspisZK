import AspisSemanticOccupancyKernel
import AspisSemanticPackedWindow
import AspisSemanticScalarKernel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

private theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m = .ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a,rfl,by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

/-- Variant output is total and canonical, with the existing occupancy value. -/
theorem occupancy_expected_refines (v : CompiledVariant) :
    ∃ out, variant_expected_output v = .ok out ∧ CanonM31 out ∧
      (⟨⟨absM31 out,0⟩,0⟩ : QM31Exact)=R0P.occupancyExpected (absVariant v) := by
  cases v
  · exact ⟨aspis_core.field.M31.ONE,by simp only [variant_expected_output,aspis_core.field.M31.ONE,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one],m31_one_canon,by
      ext <;> simp [R0P.occupancyExpected,absVariant,absM31,aspis_core.field.M31.ONE,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]⟩
  · exact ⟨aspis_core.field.M31.ZERO,by simp only [variant_expected_output,aspis_core.field.M31.ZERO],m31_zero_canon,by
      ext <;> simp [R0P.occupancyExpected,absVariant,absM31,aspis_core.field.M31.ZERO]⟩

/-- Complete actual occupancy consumer, including selector reads and packing. -/
theorem add_occupancy_refines (pub : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (packed : Array aspis_core.field.QM31 24#usize)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cp : ∀ j, CanonQM31 (arrayAt packed j)) :
    ∃ out, add_occupancy_lanes packed pub o s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j) = absQM31 (arrayAt packed j) + packedWindow
        (R0P.occupancyLanesLiteral
          (R0P.copySelectorRow (absSelectors s) 1017)
          (R0P.copySelectorRow (absSelectors s) 1018)
          (R0P.occupancyExpected (absVariant pub.variant))
          (fun k => absQM31 (arrayAt o.z k))) 0 j.val) := by
  have hin : INPUT_OCCUPANCY_ROW = .ok 1017#usize := by
    obtain ⟨i,hi,ei⟩ := result_of_spec _ _ (UScalar.mul_spec (x:=63#usize) (y:=16#usize) (by scalar_tac))
    obtain ⟨j,hj,ej⟩ := result_of_spec _ _ (UScalar.add_spec (x:=i) (y:=9#usize) (by scalar_tac))
    have ej' : j=1017#usize := by apply UScalar.eq_of_val_eq; scalar_tac
    simp only [INPUT_OCCUPANCY_ROW,hi,hj,ej',bind_ok]
  have hout : OUTPUT_OCCUPANCY_ROW = .ok 1018#usize := by
    obtain ⟨i,hi,ei⟩ := result_of_spec _ _ (UScalar.mul_spec (x:=63#usize) (y:=16#usize) (by scalar_tac))
    obtain ⟨j,hj,ej⟩ := result_of_spec _ _ (UScalar.add_spec (x:=i) (y:=10#usize) (by scalar_tac))
    have ej' : j=1018#usize := by apply UScalar.eq_of_val_eq; scalar_tac
    simp only [OUTPUT_OCCUPANCY_ROW,hi,hj,ej',bind_ok]
  obtain ⟨input,hi,ci,ei⟩ := selector_row_refines s 1017#usize (by scalar_tac) ch cl
  obtain ⟨output,ho,co,eo⟩ := selector_row_refines s 1018#usize (by scalar_tac) ch cl
  obtain ⟨expected,he,ce,ee⟩ := occupancy_expected_refines pub.variant
  obtain ⟨lanes,hl,cc,el⟩ := occupancy_factored_refines input output expected o.z ci co ce cz
  obtain ⟨out,hp,ccp,ep⟩ := add_preweighted_refines lanes packed 0#usize (by scalar_tac) (by scalar_tac) cc cp
  refine ⟨out,?_,ccp,?_⟩
  · simp only [add_occupancy_lanes,hin,hout,hi,ho,he,hl,hp,bind_ok]
  · intro j
    rw [ep,preweighted_group_window]
    simp only [show (0#usize).val=0 from by scalar_tac]
    have el' : List.ofFn (fun j : Fin (12#usize).val => absQM31 (arrayAt lanes j)) = _ := el
    rw [el',ei,eo,ee]
    congr 3 <;> apply Fin.ext <;> scalar_tac

#print axioms occupancy_expected_refines
#print axioms add_occupancy_refines
end AspisRefine.Semantic
