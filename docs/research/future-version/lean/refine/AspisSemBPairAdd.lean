import AspisSemBLeftDigest
import AspisSemanticPoseidonGroupSlice
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- Literal two-cell add/update segment used by the digest accumulator. -/
def semBAdd2 (a b : Array aspis_core.field.QM31 2#usize) :
    Result (Array aspis_core.field.QM31 2#usize) := do
  let x ← Array.index_usize a 0#usize
  let y ← Array.index_usize b 0#usize
  let z ← aspis_core.field.QM31.add x y
  let a1 ← Array.update a 0#usize z
  let x1 ← Array.index_usize a1 1#usize
  let y1 ← Array.index_usize b 1#usize
  let z1 ← aspis_core.field.QM31.add x1 y1
  Array.update a1 1#usize z1

theorem semB_add2 (a b : Array aspis_core.field.QM31 2#usize)
    (ca : ∀ j, CanonQM31 (arrayAt a j)) (cb : ∀ j, CanonQM31 (arrayAt b j)) :
    ∃ out, semBAdd2 a b=.ok out ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=absQM31 (arrayAt a j)+absQM31 (arrayAt b j)) := by
  obtain ⟨z,hz,cz,ez⟩ := qm31_add_refines (arrayAt a ⟨0,by scalar_tac⟩)
    (arrayAt b ⟨0,by scalar_tac⟩) (ca _) (cb _)
  obtain ⟨a1,ha1,ea1⟩ := state_array_update a 0#usize z (by scalar_tac)
  have e1 : arrayAt a1 ⟨1,by scalar_tac⟩=arrayAt a ⟨1,by scalar_tac⟩ := by
    rw [ea1]; simp only [show (0#usize).val=0 from by scalar_tac,show ¬(1=0) from by decide,ite_false]
  obtain ⟨z1,hz1,cz1,ez1⟩ := qm31_add_refines (arrayAt a ⟨1,by scalar_tac⟩)
    (arrayAt b ⟨1,by scalar_tac⟩) (ca _) (cb _)
  obtain ⟨out,ho,eo⟩ := state_array_update a1 1#usize z1 (by scalar_tac)
  refine ⟨out,?_,?_,?_⟩
  · simp only [semBAdd2,array_index_at a 0#usize (by scalar_tac),
      array_index_at b 0#usize (by scalar_tac),array_index_at a1 1#usize (by scalar_tac),
      array_index_at b 1#usize (by scalar_tac),
      show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
      e1,hz,ha1,hz1,ho,bind_ok]
  · intro j
    rw [eo]
    split_ifs
    · exact cz1
    · rw [ea1]; split_ifs
      · exact cz
      · exact ca j
  · intro j
    have hj : j.val<2 := j.isLt
    generalize hv : j.val=k at *
    interval_cases k <;> rw [eo] <;>
      simp only [show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,hv,
        Nat.reduceEqDiff,ite_false,ite_true]
    · rw [ea1]
      simp only [show (0#usize).val=0 from by scalar_tac,hv,ite_true,ez]
      simp only [arrayAt,hv]
    · rw [ez1]
      simp only [arrayAt,hv]

#check semB_add2
#print axioms semB_add2
end AspisRefine.Semantic
