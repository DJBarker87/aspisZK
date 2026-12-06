import AspisSemanticPoseidonMat4
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon
abbrev StateMatInput := Array (Array U32 4#usize) 4#usize

def stateMatCell (input : StateMatInput) (output : Fin 4) (j : Fin (4#usize).val) : Nat :=
  stateMat4Nat
    (arrayAt (arrayAt input ⟨0,by scalar_tac⟩) j).val
    (arrayAt (arrayAt input ⟨1,by scalar_tac⟩) j).val
    (arrayAt (arrayAt input ⟨2,by scalar_tac⟩) j).val
    (arrayAt (arrayAt input ⟨3,by scalar_tac⟩) j).val output

/-- Complete real array_from_fn_copy loop for the matrix row closure. -/
theorem state_external_mat4_loop (input : StateMatInput) (output : Usize)
    (ho : output.val < 4) (a : Array U64 4#usize) (i : Usize) :
    ∃ b, aspis_statement.array_from_fn_copy_loop
        external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (input,output) a i = .ok b ∧
      (∀ j, (arrayAt b j).val = if i.val ≤ j.val then
        stateMatCell input ⟨output.val,ho⟩ j else (arrayAt a j).val) := by
  by_cases hi : i.val < 4
  · obtain ⟨raw,hr,er,br⟩ := state_external_mat4_closure input output i ho hi
    obtain ⟨a',hu,eu⟩ := state_array_update a i raw (by scalar_tac)
    have inc := state_small_increment i (by omega)
    obtain ⟨b,hb,eb⟩ := state_external_mat4_loop input output ho a' (Usize.wrapping_add i 1#usize)
    refine ⟨b,?_,?_⟩
    · have hbody : aspis_statement.array_from_fn_copy_loop.body
          external_linear_lazy_row.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
          (input,output) a i = .ok (.cont ((input,output),a',Usize.wrapping_add i 1#usize)) := by
        simp only [aspis_statement.array_from_fn_copy_loop.body,uncurry,
          show i < 4#usize from hi,ite_true,hr,bind_ok,hu,lift]
      unfold aspis_statement.array_from_fn_copy_loop; rw [loop.eq_1]
      simp only [uncurry,hbody,bind_ok]
      exact hb
    · intro j
      rw [eb,inc,eu]
      by_cases hj : j.val=i.val
      · have ej : j = ⟨i.val,by scalar_tac⟩ := Fin.ext hj
        rw [ej]
        simp only [show ¬i.val+1 ≤ i.val from by omega,ite_false,ite_true,le_refl]
        exact er
      · have hh : (i.val+1 ≤ j.val) ↔ (i.val ≤ j.val) := by omega
        simp only [hh,if_neg hj]
  · refine ⟨a,?_,?_⟩
    · unfold aspis_statement.array_from_fn_copy_loop; rw [loop.eq_1]
      simp only [aspis_statement.array_from_fn_copy_loop.body,uncurry,
        show ¬i < 4#usize from hi,ite_false,bind_ok]
    · intro j
      have hj : j.val < 4 := by have := j.isLt; scalar_tac
      simp only [if_neg (by omega : ¬i.val ≤ j.val)]
termination_by 4-i.val
decreasing_by have := state_small_increment i (by omega); omega

/-- The existing tower coordinate reconstruction commutes with the model mat4. -/
theorem stateTower_mat4 (input : StateMatInput) (o : Fin 4) :
    stateTower (fun j => ((stateMatCell input o j : Nat) : M31Exact)) =
      R0P.poseidonMat4 (fun k => stateTower (fun j =>
        ((arrayAt (arrayAt input ⟨k.val,by have := k.isLt; scalar_tac⟩) j).val : M31Exact))) o := by
  have ee : (fun j => ((stateMatCell input o j : Nat) : M31Exact)) =
      (fun j => R0P.poseidonMat4 (fun k : Fin 4 =>
        ((arrayAt (arrayAt input ⟨k.val,by have := k.isLt; scalar_tac⟩) j).val : M31Exact)) o) := by
    funext j
    rw [stateMatCell,state_mat4_model]
    congr 2
    funext k; fin_cases k <;> rfl
  rw [ee]
  fin_cases o <;> ext <;> simp [stateTower,R0P.poseidonMat4]

/-- The whole emitted matrix-row helper, on every u32 input matrix. -/
theorem state_external_mat4_row_refines (input : StateMatInput) (output : Usize)
    (ho : output.val < 4) :
    ∃ q, external_linear_lazy_row input output = .ok q ∧ CanonQM31 q ∧
      absQM31 q = R0P.poseidonMat4 (fun k : Fin 4 => stateTower (fun j =>
        ((arrayAt (arrayAt input ⟨k.val,by have := k.isLt; scalar_tac⟩) j).val : M31Exact)))
        ⟨output.val,ho⟩ := by
  obtain ⟨raw,hr,er⟩ := state_external_mat4_loop input output ho
    (Array.repeat 4#usize 0#u64) 0#usize
  obtain ⟨q,hq,cq,eq⟩ := state_raw_tower raw
  refine ⟨q,?_,cq,?_⟩
  · simp only [external_linear_lazy_row,aspis_statement.array_from_fn_copy,hr,hq,bind_ok]
  · rw [eq]
    have ee : (fun j => ((arrayAt raw j).val : M31Exact)) =
        (fun j => ((stateMatCell input ⟨output.val,ho⟩ j : Nat) : M31Exact)) := by
      funext j
      simp only [er,show (0#usize).val=0 from by scalar_tac,Nat.zero_le,ite_true]
    rw [ee,stateTower_mat4]

/-- The whole row helper panics outside the model's four output rows. -/
theorem state_external_mat4_row_outside (input : StateMatInput) (output : Usize)
    (ho : 4 ≤ output.val) : external_linear_lazy_row input output = Result.fail .panic := by
  simp only [external_linear_lazy_row,aspis_statement.array_from_fn_copy]
  unfold aspis_statement.array_from_fn_copy_loop
  rw [loop.eq_1]
  simp only [aspis_statement.array_from_fn_copy_loop.body,uncurry,
    show (0#usize) < 4#usize from by decide,ite_true,
    state_external_mat4_output_outside input output 0#usize ho (by decide),bind_fail]

#print axioms state_external_mat4_loop
#print axioms stateTower_mat4
#print axioms state_external_mat4_row_refines
#print axioms state_external_mat4_row_outside
end AspisRefine.Semantic
