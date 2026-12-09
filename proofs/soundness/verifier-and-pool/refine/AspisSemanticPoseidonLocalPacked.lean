import AspisSemanticPoseidonPackedTail
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- The actual optimized local matrix-and-pack, against existing model operations. -/
theorem state_external_local_packed_refines
    (a b c d : aspis_core.field.QM31)
    (ha : CanonQM31 a) (hb : CanonQM31 b) (hc : CanonQM31 c) (hd : CanonQM31 d) :
    ∃ out, external_local_packed (Array.make 4#usize [a,b,c,d]) = .ok out ∧ CanonQM31 out ∧
      absQM31 out = R0P.poseidonPackingFormula
        (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (R0P.poseidonMat4 ![absQM31 a,absQM31 b,absQM31 c,absQM31 d]) := by
  let input := Array.make 4#usize [stateLimbs a,stateLimbs b,stateLimbs c,stateLimbs d]
  obtain ⟨matrix,hmatrix,ematrix⟩ := state_packed_matrix input
  have canon (k j) : (arrayAt (arrayAt input k) j).val < 2147483647 := by
    have hk : k.val<4 := by have := k.isLt; scalar_tac
    generalize hkv : k.val=n at *
    interval_cases n <;> simp only [input,arrayAt,Array.make,hkv,List.getElem_cons_zero,List.getElem_cons_succ] <;>
      first | exact state_limbs_canonical a ha j | exact state_limbs_canonical b hb j |
              exact state_limbs_canonical c hc j | exact state_limbs_canonical d hd j
  have bounds (o j) : (arrayAt (arrayAt matrix o) j).val < 15032385529 := by
    rw [ematrix]; exact state_packed_matrix_bound input canon _ j
  obtain ⟨bt,et⟩ := state_packed_tail matrix bounds
  obtain ⟨out,ho,co,eo⟩ := state_raw_tower (statePackedTail matrix)
  have raw : external_local_packed_raw (Array.make 4#usize [a,b,c,d]) = .ok (statePackedTail matrix) := by
    have mq0 : Array.index_usize (Array.make 4#usize [a, b, c, d]) 0#usize = .ok a := by
      simp [Array.index_usize, Array.getElem?_Usize_eq, Array.make, Array.from_val]
    have mq1 : Array.index_usize (Array.make 4#usize [a, b, c, d]) 1#usize = .ok b := by
      simp [Array.index_usize, Array.getElem?_Usize_eq, Array.make, Array.from_val]
    have mq2 : Array.index_usize (Array.make 4#usize [a, b, c, d]) 2#usize = .ok c := by
      simp [Array.index_usize, Array.getElem?_Usize_eq, Array.make, Array.from_val]
    have mq3 : Array.index_usize (Array.make 4#usize [a, b, c, d]) 3#usize = .ok d := by
      simp [Array.index_usize, Array.getElem?_Usize_eq, Array.make, Array.from_val]
    have el0 : extension_limbs a = .ok (stateLimbs a) := rfl
    have el1 : extension_limbs b = .ok (stateLimbs b) := rfl
    have el2 : extension_limbs c = .ok (stateLimbs c) := rfl
    have el3 : extension_limbs d = .ok (stateLimbs d) := rfl
    simp only [external_local_packed_raw,mq0,mq1,mq2,mq3,el0,el1,el2,el3,bind_ok,
      ← show input=Array.make 4#usize [stateLimbs a,stateLimbs b,stateLimbs c,stateLimbs d] from rfl,
      hmatrix,state_packed_check,state_packed_bound_constant,lift,
      array_index_at matrix 0#usize (by decide),
      array_index_at matrix 1#usize (by decide),
      array_index_at matrix 2#usize (by decide),
      array_index_at matrix 3#usize (by decide),
      array_index_at (arrayAt matrix ⟨0,by scalar_tac⟩) 0#usize (by decide),
      array_index_at (arrayAt matrix ⟨0,by scalar_tac⟩) 1#usize (by decide),
      array_index_at (arrayAt matrix ⟨0,by scalar_tac⟩) 2#usize (by decide),
      array_index_at (arrayAt matrix ⟨0,by scalar_tac⟩) 3#usize (by decide),
      array_index_at (arrayAt matrix ⟨1,by scalar_tac⟩) 0#usize (by decide),
      array_index_at (arrayAt matrix ⟨1,by scalar_tac⟩) 1#usize (by decide),
      array_index_at (arrayAt matrix ⟨1,by scalar_tac⟩) 2#usize (by decide),
      array_index_at (arrayAt matrix ⟨1,by scalar_tac⟩) 3#usize (by decide),
      array_index_at (arrayAt matrix ⟨2,by scalar_tac⟩) 0#usize (by decide),
      array_index_at (arrayAt matrix ⟨2,by scalar_tac⟩) 1#usize (by decide),
      array_index_at (arrayAt matrix ⟨2,by scalar_tac⟩) 2#usize (by decide),
      array_index_at (arrayAt matrix ⟨2,by scalar_tac⟩) 3#usize (by decide),
      array_index_at (arrayAt matrix ⟨3,by scalar_tac⟩) 0#usize (by decide),
      array_index_at (arrayAt matrix ⟨3,by scalar_tac⟩) 1#usize (by decide),
      array_index_at (arrayAt matrix ⟨3,by scalar_tac⟩) 2#usize (by decide),
      array_index_at (arrayAt matrix ⟨3,by scalar_tac⟩) 3#usize (by decide),
      show (0#usize).val=0 from by scalar_tac,
      show (1#usize).val=1 from by scalar_tac,
      show (2#usize).val=2 from by scalar_tac,
      show (3#usize).val=3 from by scalar_tac]
    rfl
  refine ⟨out,?_,co,?_⟩
  · simp only [external_local_packed,raw,ho,bind_ok]
  · rw [eo,et]
    have rows (o : Fin 4) :
        stateTower (fun j => ((arrayAt (arrayAt matrix ⟨o.val,by have := o.isLt; scalar_tac⟩) j).val : M31Exact)) =
          R0P.poseidonMat4 ![absQM31 a,absQM31 b,absQM31 c,absQM31 d] o := by
      have ee : (fun j => ((arrayAt (arrayAt matrix ⟨o.val,by have := o.isLt; scalar_tac⟩) j).val : M31Exact)) =
          (fun j => (stateMatCell input o j : M31Exact)) := by funext j; rw [ematrix]
      rw [ee,stateTower_mat4]
      congr 1
      funext k
      fin_cases k <;> simp [input,arrayAt,Array.make,Array.from_val,stateTower,stateLimbs,absQM31,absCM31,absM31]
    exact congrArg₂ (·+·)
      (congrArg₂ (·+·)
        (congrArg₂ (·+·) (rows 0)
          (congrArg (fun x : QM31Exact => (⟨AspisWideTower.cm31I,0⟩ : QM31Exact)*x) (rows 1)))
        (congrArg (fun x : QM31Exact => AspisWideTower.wideU*x) (rows 2)))
      (congrArg (fun x : QM31Exact =>
        (⟨AspisWideTower.cm31I,0⟩ : QM31Exact)*AspisWideTower.wideU*x) (rows 3))

#print axioms state_external_local_packed_refines
end AspisRefine.Semantic
