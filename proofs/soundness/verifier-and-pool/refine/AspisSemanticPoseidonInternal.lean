import AspisSemanticPoseidonDiagonal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon
open scoped BigOperators

/-- The complete pinned lazy internal linear layer executes successfully and
refines the unchanged model. Its only premise is the canonical field domain. -/
theorem state_internal_linear_refines (state : Array aspis_core.field.QM31 16#usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j)) :
    ∃ out, internal_linear_lazy state = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 16, absQM31 (arrayAt out j) =
        R0P.poseidonInternalLinear (fun k => absQM31 (arrayAt state k)) j) := by
  let initial := Array.repeat 4#usize 0#u64
  have initial_at (j : Fin (4#usize).val) : arrayAt initial j = 0#u64 := by
    change (List.replicate 4 0#u64)[j.val] = _
    rw [List.getElem_replicate]
  obtain ⟨part,hpart,cpart,epart⟩ := state_internal_sum_loop state initial 1#usize
    (by decide) (by decide) hc (by intro j; rw [initial_at]; decide)
  have ep (j) : (arrayAt part j).val = ∑ k ∈ Finset.Ico 1 16, stateNat state k j := by
    simpa only [show (1#usize).val=1 from by scalar_tac,initial_at,
      show (0#u64).val=0 from by decide,Nat.zero_add] using epart j
  let zero : Fin (16#usize).val := ⟨0,by scalar_tac⟩
  let xs := stateLimbs (arrayAt state zero)
  have cx : ∀ j, (arrayAt xs j).val < 2147483647 := state_limbs_canonical _ (hc zero)
  obtain ⟨full,hfull,efull,bfull⟩ := state_internal_full_array part xs cpart cx
  have cfull (j) : (arrayAt full j).val ≤ 16*2147483646 := by
    rw [efull]; have := cpart j; have := cx j; omega
  obtain ⟨raw,hraw,eraw,braw⟩ := state_internal_zero_array part xs cpart cx
  obtain ⟨q,hq,cq,eq⟩ := state_raw_tower raw
  have ef : stateTower (fun j => ((arrayAt full j).val : M31Exact)) =
      stateTower (fun j => ((arrayAt part j).val : M31Exact)) + absQM31 (arrayAt state zero) := by
    have ee : (fun j => ((arrayAt full j).val : M31Exact)) =
        (fun j => ((arrayAt part j).val : M31Exact) + ((arrayAt xs j).val : M31Exact)) := by
      funext j; rw [efull,Nat.cast_add]
    rw [ee,stateTower_add,stateTower_limbs]
  have ez : absQM31 q = stateTower (fun j => ((arrayAt part j).val : M31Exact)) -
      absQM31 (arrayAt state zero) := by
    rw [eq]
    have ee : (fun j => ((arrayAt raw j).val : M31Exact)) =
        (fun j => ((arrayAt part j).val : M31Exact) - ((arrayAt xs j).val : M31Exact)) := by
      funext j
      rw [eraw,Nat.cast_sub (by have := cx j; omega),Nat.cast_add]
      have hz : ((2147483647 : Nat) : M31Exact) = 0 := ZMod.natCast_self P
      rw [hz,add_zero]
    rw [ee,stateTower_sub,stateTower_limbs]
  have em : stateTower (fun j => ((arrayAt part j).val : M31Exact)) =
      (List.ofFn (fun i : Fin 15 => absQM31 (arrayAt state
        ⟨i.val+1,by have := i.isLt; scalar_tac⟩))).foldl (·+·) 0 := by
    simp only [ep]
    exact state_part_sum_model state
  obtain ⟨a,ha,ea⟩ := state_array_update state 0#usize q (by decide)
  have ca (j) : CanonQM31 (arrayAt a j) := by
    rw [ea]; split_ifs; exact cq; exact hc j
  obtain ⟨out,hout,cout,eout⟩ := state_internal_diagonal_loop full a 1#usize 16#usize
    (by decide) (by decide) cfull ca
  refine ⟨out,?_,cout,?_⟩
  · dsimp only [initial] at hpart
    dsimp only [xs,stateLimbs,zero] at hfull hraw
    simp only [internal_linear_lazy,array_index_at state 0#usize (by decide),
      show (0#usize).val=0 from by scalar_tac,extension_limbs,hpart,hfull,hraw,hq,ha,
      aspis_statement.poseidon2.POSEIDON2_WIDTH,bind_ok]
    exact hout
  · intro j
    rw [eout]
    by_cases hj : j.val=0
    · simp only [show ¬((1#usize).val ≤ j.val ∧ j.val < (16#usize).val) from by scalar_tac,
        ite_false,ea,show (0#usize).val=0 from by scalar_tac,if_pos hj]
      rw [ez,em]
      simp only [R0P.poseidonInternalLinear,hj,_root_.dite_true,zero]
      rfl
    · have hb : (1#usize).val ≤ j.val ∧ j.val < (16#usize).val := by have := j.isLt; scalar_tac
      simp only [if_pos hb,stateDiagonal,hj,_root_.dite_false,ea,
        show (0#usize).val=0 from by scalar_tac,if_neg hj,ef,em]
      simp only [R0P.poseidonInternalLinear,hj,_root_.dite_false,Nat.shiftLeft_eq,one_mul]
      rfl

#print axioms state_internal_linear_refines
end AspisRefine.Semantic
