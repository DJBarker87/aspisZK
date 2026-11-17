import AspisSemBTagOffsets
import AspisSemBTagDotLoop
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_copy_terminal
attribute [local irreducible] semBTagOffset semBTagRawSuffix

/-- The scalar-channel interpretation of the frozen tag registry range. -/
noncomputable def semBTagDotValue (s : Selectors) (c : Fin 30) : QM31Exact :=
  let a := semBTagOffset ⟨c.val,by omega⟩
  let b := semBTagOffset ⟨c.val+1,by omega⟩
  ⟨⟨(semBTagRawSuffix s 0 a b : M31Exact),(semBTagRawSuffix s 1 a b : M31Exact)⟩,
   ⟨(semBTagRawSuffix s 2 a b : M31Exact),(semBTagRawSuffix s 3 a b : M31Exact)⟩⟩

/-- Complete emitted tag dot, including the actual computed offsets, chunking,
raw no-wrap arithmetic, reduction, and tower assembly. -/
theorem SemBFact_copy_tag_dot (coordinate : Usize) (s : Selectors) (hc : coordinate.val<30)
    (cs : ∀ j, CanonQM31 (arrayAt s.high j)) :
    ∃ out, copy_tag_coordinate_dot coordinate s=.ok out ∧ CanonQM31 out ∧
      absQM31 out=semBTagDotValue s ⟨coordinate.val,hc⟩ := by
  obtain ⟨offsets,hoff,eoff⟩ := SemBFact_copy_tag_offsets
  let next := Usize.wrapping_add coordinate 1#usize
  have en : next.val=coordinate.val+1 := semB_add_table _ _ (by scalar_tac)
  let first := core.convert.num.FromUsizeU16.from (arrayAt offsets ⟨coordinate.val,by scalar_tac⟩)
  let stop := core.convert.num.FromUsizeU16.from (arrayAt offsets ⟨next.val,by rw [en]; scalar_tac⟩)
  have ef : first.val=semBTagOffset ⟨coordinate.val,by omega⟩ := by
    rw [core.convert.num.FromUsizeU16.from_val_eq,eoff]
  have es : stop.val=semBTagOffset ⟨coordinate.val+1,by omega⟩ := by
    rw [core.convert.num.FromUsizeU16.from_val_eq,eoff]
    congr 1
    exact Fin.ext en
  let zero := Array.repeat 4#usize aspis_core.field.M31.ZERO
  have cz : ∀ j, CanonM31 (arrayAt zero j) := by
    intro j
    rw [semB_repeat_at]
    exact m31_zero_canon
  obtain ⟨limbs,hlimbs,cl,el⟩ := semB_tag_dot_loop s zero first stop
    (by rw [ef,es]; exact (semB_tag_offset_bounds ⟨coordinate.val,hc⟩).1)
    (by rw [es]; exact semB_tag_offset_upper _) cs cz
  have ev (j : Fin (4#usize).val) : absM31 (arrayAt limbs j)=
      (semBTagRawSuffix s j (semBTagOffset ⟨coordinate.val,by omega⟩)
        (semBTagOffset ⟨coordinate.val+1,by omega⟩) : M31Exact) := by
    simpa only [zero,semB_repeat_at,absM31_zero,zero_add,ef,es] using el j
  let out : aspis_core.field.QM31 :=
    ⟨⟨arrayAt limbs ⟨0,by scalar_tac⟩,arrayAt limbs ⟨1,by scalar_tac⟩⟩,
     ⟨arrayAt limbs ⟨2,by scalar_tac⟩,arrayAt limbs ⟨3,by scalar_tac⟩⟩⟩
  refine ⟨out,?_,⟨⟨cl _,cl _⟩,⟨cl _,cl _⟩⟩,?_⟩
  · simp only [copy_tag_coordinate_dot,hoff,
      array_index_at offsets coordinate (by scalar_tac),
      array_index_at offsets (Usize.wrapping_add coordinate 1#usize) (by change next.val<_ ; rw [en]; scalar_tac),lift,bind_tc_eq,bind_ok]
    change (do
      let limbs ← copy_tag_coordinate_dot_loop0 s zero first stop
      let a ← Array.index_usize limbs 0#usize
      let b ← Array.index_usize limbs 1#usize
      let c0 ← aspis_core.field.CM31.new a b
      let c ← Array.index_usize limbs 2#usize
      let d ← Array.index_usize limbs 3#usize
      let c1 ← aspis_core.field.CM31.new c d
      .ok (⟨c0,c1⟩ : aspis_core.field.QM31))=.ok out
    simp only [hlimbs,bind_tc_eq,bind_ok,
      array_index_at limbs 0#usize (by scalar_tac),array_index_at limbs 1#usize (by scalar_tac),
      array_index_at limbs 2#usize (by scalar_tac),array_index_at limbs 3#usize (by scalar_tac),
      aspis_core.field.CM31.new]
    rfl
  · unfold out absQM31 absCM31 semBTagDotValue
    ext <;> first | exact ev ⟨0,by scalar_tac⟩ | exact ev ⟨1,by scalar_tac⟩ | exact ev ⟨2,by scalar_tac⟩ | exact ev ⟨3,by scalar_tac⟩

#check SemBFact_copy_tag_dot
#print axioms SemBFact_copy_tag_dot
end AspisRefine.Semantic
