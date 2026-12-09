import AspisSemanticPoseidonGroups
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- The existing model matrix applied independently to the addressed block. -/
def stateGroupMat (state : Array aspis_core.field.QM31 16#usize) (g o : Fin 4) : QM31Exact :=
  R0P.poseidonMat4 (fun k : Fin 4 => absQM31 (arrayAt state
    ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; scalar_tac⟩)) o

/-- One actual four-row group update, with exact addresses and source writes. -/
theorem state_external_group_step
    (state : Array aspis_core.field.QM31 16#usize) (g : Usize) (hg : g.val < 4)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ b, external_linear_lazy_loop0.body state g =
        .ok (.cont (b,Usize.wrapping_add g 1#usize)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val / 4 = g.val then
        stateGroupMat state ⟨g.val,hg⟩ ⟨j.val % 4,Nat.mod_lt _ (by decide)⟩
        else absQM31 (arrayAt state j)) := by
  let a := Usize.wrapping_mul 4#usize g
  have ha := (state_group_offsets g hg).1
  have h1 := (state_group_offsets g hg).2 1#usize (by decide)
  have h2 := (state_group_offsets g hg).2 2#usize (by decide)
  have h3 := (state_group_offsets g hg).2 3#usize (by decide)
  let q0 := arrayAt state ⟨a.val,by dsimp [a]; rw [ha]; scalar_tac⟩
  let q1 := arrayAt state ⟨(Usize.wrapping_add a 1#usize).val,by dsimp [a]; rw [h1]; scalar_tac⟩
  let q2 := arrayAt state ⟨(Usize.wrapping_add a 2#usize).val,by dsimp [a]; rw [h2]; scalar_tac⟩
  let q3 := arrayAt state ⟨(Usize.wrapping_add a 3#usize).val,by dsimp [a]; rw [h3]; scalar_tac⟩
  let input := Array.make 4#usize [stateLimbs q0,stateLimbs q1,stateLimbs q2,stateLimbs q3]
  have rows (o : Usize) (ho : o.val < 4) : ∃ q,
      external_linear_lazy_row input o = .ok q ∧ CanonQM31 q ∧
      absQM31 q = stateGroupMat state ⟨g.val,hg⟩ ⟨o.val,ho⟩ := by
    obtain ⟨q,hq,cq,eq⟩ := state_external_mat4_row_refines input o ho
    refine ⟨q,hq,cq,?_⟩
    rw [eq]
    unfold stateGroupMat
    congr 1
    funext k
    fin_cases k <;>
      simp [input,arrayAt,Array.make,Array.from_val,stateTower,stateLimbs,absQM31,absCM31,absM31,q0,q1,q2,q3,a,ha,h1,h2,h3]
  obtain ⟨r0,hr0,cr0,er0⟩ := rows 0#usize (by decide)
  obtain ⟨r1,hr1,cr1,er1⟩ := rows 1#usize (by decide)
  obtain ⟨r2,hr2,cr2,er2⟩ := rows 2#usize (by decide)
  obtain ⟨r3,hr3,cr3,er3⟩ := rows 3#usize (by decide)
  obtain ⟨b0,hb0,eb0⟩ := state_array_update state a r0 (by dsimp [a]; rw [ha]; scalar_tac)
  obtain ⟨b1,hb1,eb1⟩ := state_array_update b0 (Usize.wrapping_add a 1#usize) r1
    (by dsimp [a]; rw [h1]; scalar_tac)
  obtain ⟨b2,hb2,eb2⟩ := state_array_update b1 (Usize.wrapping_add a 2#usize) r2
    (by dsimp [a]; rw [h2]; scalar_tac)
  obtain ⟨b3,hb3,eb3⟩ := state_array_update b2 (Usize.wrapping_add a 3#usize) r3
    (by dsimp [a]; rw [h3]; scalar_tac)
  refine ⟨b3,?_,?_,?_⟩
  · have ix0 := array_index_at state a (by dsimp [a]; rw [ha]; scalar_tac)
    have ix1 := array_index_at state (Usize.wrapping_add a 1#usize) (by dsimp [a]; rw [h1]; scalar_tac)
    have ix2 := array_index_at state (Usize.wrapping_add a 2#usize) (by dsimp [a]; rw [h2]; scalar_tac)
    have ix3 := array_index_at state (Usize.wrapping_add a 3#usize) (by dsimp [a]; rw [h3]; scalar_tac)
    have el0 : extension_limbs q0 = .ok (stateLimbs q0) := rfl
    have el1 : extension_limbs q1 = .ok (stateLimbs q1) := rfl
    have el2 : extension_limbs q2 = .ok (stateLimbs q2) := rfl
    have el3 : extension_limbs q3 = .ok (stateLimbs q3) := rfl
    have mq0 : ∀ x0 x1 x2 x3 : aspis_core.field.QM31,
        Array.index_usize (Array.make 4#usize [x0, x1, x2, x3]) 0#usize = .ok x0 := fun _ _ _ _ => rfl
    have mq1 : ∀ x0 x1 x2 x3 : aspis_core.field.QM31,
        Array.index_usize (Array.make 4#usize [x0, x1, x2, x3]) 1#usize = .ok x1 := fun _ _ _ _ => rfl
    have mq2 : ∀ x0 x1 x2 x3 : aspis_core.field.QM31,
        Array.index_usize (Array.make 4#usize [x0, x1, x2, x3]) 2#usize = .ok x2 := fun _ _ _ _ => rfl
    have mq3 : ∀ x0 x1 x2 x3 : aspis_core.field.QM31,
        Array.index_usize (Array.make 4#usize [x0, x1, x2, x3]) 3#usize = .ok x3 := fun _ _ _ _ => rfl
    simp only [external_linear_lazy_loop0.body,show g < 4#usize from hg,ite_true,lift,
      ← show a = Usize.wrapping_mul 4#usize g from rfl,ix0,ix1,ix2,ix3,
      mq0,mq1,mq2,mq3,bind_tc_eq,bind_ok,
      ← show q0 = arrayAt state ⟨a.val, by dsimp [a]; rw [ha]; scalar_tac⟩ from rfl,
      ← show q1 = arrayAt state ⟨(Usize.wrapping_add a 1#usize).val, by dsimp [a]; rw [h1]; scalar_tac⟩ from rfl,
      ← show q2 = arrayAt state ⟨(Usize.wrapping_add a 2#usize).val, by dsimp [a]; rw [h2]; scalar_tac⟩ from rfl,
      ← show q3 = arrayAt state ⟨(Usize.wrapping_add a 3#usize).val, by dsimp [a]; rw [h3]; scalar_tac⟩ from rfl,
      el0,el1,el2,el3,
      ← show input = Array.make 4#usize [stateLimbs q0,stateLimbs q1,stateLimbs q2,stateLimbs q3] from rfl,
      hr0,hb0,hr1,hb1,hr2,hb2,hr3,hb3]
  · intro j
    rw [eb3,eb2,eb1,eb0]
    split_ifs <;> first | assumption | exact hc j
  · intro j
    rw [eb3,eb2,eb1,eb0]
    have z0 : (0#usize).val = 0 := by scalar_tac
    have z1 : (1#usize).val = 1 := by scalar_tac
    have z2 : (2#usize).val = 2 := by scalar_tac
    have z3 : (3#usize).val = 3 := by scalar_tac
    have hj : j.val < 16 := by have := j.isLt; scalar_tac
    have hbase : a.val = 4*g.val := ha
    change (Usize.wrapping_add a 1#usize).val = _ at h1
    change (Usize.wrapping_add a 2#usize).val = _ at h2
    change (Usize.wrapping_add a 3#usize).val = _ at h3
    by_cases e3 : j.val = (Usize.wrapping_add a 3#usize).val
    · simp only [if_pos e3,if_pos (by omega : j.val/4=g.val)]
      rw [er3]; congr 2; omega
    · simp only [if_neg e3]
      by_cases e2 : j.val = (Usize.wrapping_add a 2#usize).val
      · simp only [if_pos e2,if_pos (by omega : j.val/4=g.val)]
        rw [er2]; congr 2; omega
      · simp only [if_neg e2]
        by_cases e1 : j.val = (Usize.wrapping_add a 1#usize).val
        · simp only [if_pos e1,if_pos (by omega : j.val/4=g.val)]
          rw [er1]; congr 2; omega
        · simp only [if_neg e1]
          by_cases e0 : j.val = a.val
          · simp only [if_pos e0,if_pos (by omega : j.val/4=g.val)]
            rw [er0]; congr 2; omega
          · simp only [if_neg e0,if_neg (by omega : ¬j.val/4=g.val)]

#print axioms state_external_group_step
end AspisRefine.Semantic
