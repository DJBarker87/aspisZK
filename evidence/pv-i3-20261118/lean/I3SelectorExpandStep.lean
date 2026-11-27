import I3SelectorTree
import I3ConstantColumnStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem selector_expand_step (platform : I1.PlatformWord64)
    {N : Usize} (before after : Array aspis_core.field.QM31 N)
    (prepared : aspis_core.field.PreparedQm31Multiplier) (coordinate : QM31Exact) (i next : Usize)
    (hi : 0 < i.val ∧ 2 * i.val ≤ N.val) (hN : N.val≤1024)
    (hp : PreparedQ prepared coordinate) (hb : ∀ q ∈ before.val, CanonQM31 q)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body prepared before i=
      ok (.cont (after,next))) :
    next.val=i.val-1 ∧ (∀ q ∈ after.val, CanonQM31 q) ∧ ∀ j : Nat,
      absQM31 after[j]! = if j=2*(i.val-1) then absQM31 before[i.val-1]!*(1-coordinate)
        else if j=2*(i.val-1)+1 then absQM31 before[i.val-1]!*coordinate else absQM31 before[j]! := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.expand_loop0_loop0.body at success
  have cond : i>0#usize := hi.1
  simp only [cond,↓reduceIte,lift,bind_ok] at success
  obtain ⟨parent,hparent,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨right,hright,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨left,hleft,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨middle,hu0,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨updated,hu1,success⟩ := I1.bind_returns _ _ _ success
  cases Result.ok_injective success
  let index := Usize.wrapping_sub i 1#usize
  let even := Usize.wrapping_mul 2#usize index
  let odd := Usize.wrapping_add even 1#usize
  have hindex : index.val=i.val-1 := by simpa [index] using I2.wrap_sub_small platform i 1#usize (by simp; omega)
  have heven : even.val=2*(i.val-1) := by
    rw [I2.wrap_mul_small platform 2#usize index (by rw [hindex]; simp; omega),hindex]
    rfl
  have hodd : odd.val=2*(i.val-1)+1 := by
    rw [I2.wrap_add_small platform even 1#usize (by rw [heven]; simp; omega),heven]
    rfl
  have cp := I1.array_index_preserves CanonQM31 before hb index parent hparent
  obtain ⟨cr,er⟩ := returned_total (prepared_qm31_mul prepared coordinate hp parent cp) hright
  obtain ⟨cl,el⟩ := returned_total (qm31_sub_refines parent right cp cr) hleft
  have ep : absQM31 parent=absQM31 before[i.val-1]! := by rw [I2.index_read before index parent hparent,hindex]
  have cmiddle := array_update_predicate CanonQM31 before middle even left hb cl hu0
  have cafter := array_update_predicate CanonQM31 middle after odd right cmiddle cr hu1
  refine ⟨hindex,cafter,?_⟩
  intro j
  rw [array_update_decode_i3 middle after odd right (by rw [hodd]; omega) hu1 j,
    array_update_decode_i3 before middle even left (by rw [heven]; omega) hu0 j,
    heven,hodd,el,er,ep]
  split_ifs <;> first | omega | ring

#print axioms selector_expand_step
end I3
