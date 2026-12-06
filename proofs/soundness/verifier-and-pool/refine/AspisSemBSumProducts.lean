import AspisSemBWindow
import AspisSmallDotRefine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal

theorem semB_array4_eta {α : Type} (a : Array α 4#usize) :
    a=Array.make 4#usize [arrayAt a ⟨0,by scalar_tac⟩,arrayAt a ⟨1,by scalar_tac⟩,arrayAt a ⟨2,by scalar_tac⟩,arrayAt a ⟨3,by scalar_tac⟩] := by
  apply Aeneas.Std.Array.ext _ _
  apply List.ext_getElem
  · simp only [Array.make,Array.from_val,List.length_cons,List.length_nil]
    exact a.property
  · intro i hi hj
    have hb : i<4 := by have hlen : a.val.length=4 := a.property; omega
    interval_cases i <;> rfl

/-- All four reachable tensor-finish dot widths, against the ordinary product sum. -/
theorem SemBFact_qm31_sum_products_up_to4
    (left right : Array aspis_core.field.QM31 4#usize) (count : Usize)
    (hc : 1≤count.val ∧ count.val≤4)
    (cl : ∀ j, CanonQM31 (arrayAt left j)) (cr : ∀ j, CanonQM31 (arrayAt right j)) :
    ∃ out, qm31_sum_products_up_to4 left right count=.ok out ∧ CanonQM31 out ∧
      absQM31 out=((List.ofFn (fun j : Fin 4 =>
        absQM31 (arrayAt left j)*absQM31 (arrayAt right j))).take count.val).sum := by
  have clist (indices : List (Fin (4#usize).val)) :
      ∀ x ∈ indices.map (arrayAt left), CanonQM31 x := by
    intro x hx; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx; exact cl j
  have crlist (indices : List (Fin (4#usize).val)) :
      ∀ x ∈ indices.map (arrayAt right), CanonQM31 x := by
    intro x hx; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx; exact cr j
  generalize en : count.val=n at *
  have upper : n≤4 := hc.2
  interval_cases n
  · omega
  · obtain ⟨out,ho,co,eo⟩ := qm31_mul_refines (arrayAt left ⟨0,by scalar_tac⟩) (arrayAt right ⟨0,by scalar_tac⟩) (cl _) (cr _)
    refine ⟨out,?_,co,?_⟩
    · simpa only [qm31_sum_products_up_to4,en,
        array_index_at left 0#usize (by scalar_tac),array_index_at right 0#usize (by scalar_tac),
        show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,bind_ok] using ho
    · simpa [en,List.ofFn_succ,add_assoc,arrayAt,show (4#usize).val=4 from by scalar_tac] using eo
  · obtain ⟨out,ho,co,eo⟩ := qm31_sum_products2_refines (arrayAt left ⟨0,by scalar_tac⟩) (arrayAt left ⟨1,by scalar_tac⟩) (arrayAt right ⟨0,by scalar_tac⟩) (arrayAt right ⟨1,by scalar_tac⟩) (clist [⟨0,by scalar_tac⟩,⟨1,by scalar_tac⟩]) (crlist [⟨0,by scalar_tac⟩,⟨1,by scalar_tac⟩])
    refine ⟨out,?_,co,?_⟩
    · simpa only [qm31_sum_products_up_to4,en,
        array_index_at left 0#usize (by scalar_tac),array_index_at left 1#usize (by scalar_tac),array_index_at right 0#usize (by scalar_tac),array_index_at right 1#usize (by scalar_tac),
        show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,bind_ok] using ho
    · simpa [en,List.ofFn_succ,add_assoc,arrayAt,show (4#usize).val=4 from by scalar_tac] using eo
  · obtain ⟨out,ho,co,eo⟩ := qm31_sum_products3_refines (arrayAt left ⟨0,by scalar_tac⟩) (arrayAt left ⟨1,by scalar_tac⟩) (arrayAt left ⟨2,by scalar_tac⟩) (arrayAt right ⟨0,by scalar_tac⟩) (arrayAt right ⟨1,by scalar_tac⟩) (arrayAt right ⟨2,by scalar_tac⟩) (clist [⟨0,by scalar_tac⟩,⟨1,by scalar_tac⟩,⟨2,by scalar_tac⟩]) (crlist [⟨0,by scalar_tac⟩,⟨1,by scalar_tac⟩,⟨2,by scalar_tac⟩])
    refine ⟨out,?_,co,?_⟩
    · simpa only [qm31_sum_products_up_to4,en,
        array_index_at left 0#usize (by scalar_tac),array_index_at left 1#usize (by scalar_tac),array_index_at left 2#usize (by scalar_tac),array_index_at right 0#usize (by scalar_tac),array_index_at right 1#usize (by scalar_tac),array_index_at right 2#usize (by scalar_tac),
        show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,bind_ok] using ho
    · simpa [en,List.ofFn_succ,add_assoc,arrayAt,show (4#usize).val=4 from by scalar_tac] using eo
  · obtain ⟨out,ho,co,eo⟩ := qm31_sum_products4_refines (arrayAt left ⟨0,by scalar_tac⟩) (arrayAt left ⟨1,by scalar_tac⟩) (arrayAt left ⟨2,by scalar_tac⟩) (arrayAt left ⟨3,by scalar_tac⟩) (arrayAt right ⟨0,by scalar_tac⟩) (arrayAt right ⟨1,by scalar_tac⟩) (arrayAt right ⟨2,by scalar_tac⟩) (arrayAt right ⟨3,by scalar_tac⟩) (clist [⟨0,by scalar_tac⟩,⟨1,by scalar_tac⟩,⟨2,by scalar_tac⟩,⟨3,by scalar_tac⟩]) (crlist [⟨0,by scalar_tac⟩,⟨1,by scalar_tac⟩,⟨2,by scalar_tac⟩,⟨3,by scalar_tac⟩])
    rw [← semB_array4_eta left,← semB_array4_eta right] at ho
    refine ⟨out,?_,co,?_⟩
    · simpa only [qm31_sum_products_up_to4,en,
        array_index_at left 0#usize (by scalar_tac),array_index_at left 1#usize (by scalar_tac),array_index_at left 2#usize (by scalar_tac),array_index_at right 0#usize (by scalar_tac),array_index_at right 1#usize (by scalar_tac),array_index_at right 2#usize (by scalar_tac),
        show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,show (2#usize).val=2 from by scalar_tac,show (3#usize).val=3 from by scalar_tac,bind_ok] using ho
    · simpa [en,List.ofFn_succ,add_assoc,arrayAt,show (4#usize).val=4 from by scalar_tac] using eo

/-- Zero and every count above four abort before inspecting either array. -/
theorem SemBFact_qm31_sum_products_up_to4_abort
    (left right : Array aspis_core.field.QM31 4#usize) (count : Usize)
    (hc : count.val=0 ∨ 4<count.val) :
    qm31_sum_products_up_to4 left right count=.fail .panic := by
  unfold qm31_sum_products_up_to4
  split <;> first | omega | rfl

#print axioms semB_array4_eta
#print axioms SemBFact_qm31_sum_products_up_to4
#print axioms SemBFact_qm31_sum_products_up_to4_abort
end AspisRefine.Semantic
