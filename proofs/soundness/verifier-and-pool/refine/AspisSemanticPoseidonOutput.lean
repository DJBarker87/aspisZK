import AspisSemanticPoseidonOutputCell
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Model value of one raw column, using the existing tower coordinates. -/
def stateColumnTower (sums : Array (Array U64 4#usize) 4#usize) (i : Nat) : QM31Exact :=
  stateTower (fun j => ((arrayAt (arrayAt sums
    ⟨i%4,by have := Nat.mod_lt i (by decide : 0<4); scalar_tac⟩) j).val : M31Exact))

/-- Complete actual output array loop for one state lane. -/
theorem state_external_output_array_loop (xs : Array U32 4#usize) (sums : Array (Array U64 4#usize) 4#usize) (index : Usize)
    (hs : ∀ c j, (arrayAt (arrayAt sums c) j).val < 2^34) (a : Array U64 4#usize) (i : Usize) :
    ∃ b, aspis_statement.array_from_fn_copy_loop
        external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (xs,sums,index) a i = .ok b ∧
      (∀ j, (arrayAt b j).val = if i.val ≤ j.val then
        (arrayAt xs j).val + (arrayAt (arrayAt sums
          ⟨index.val%4,by have := Nat.mod_lt index.val (by decide : 0<4); scalar_tac⟩) j).val else (arrayAt a j).val) := by
  by_cases hi : i.val < 4
  · obtain ⟨raw,hr,er,br⟩ := state_external_output_cell xs sums index i hi hs
    obtain ⟨a',hu,eu⟩ := state_array_update a i raw (by scalar_tac)
    have inc := state_small_increment i (by omega)
    obtain ⟨b,hb,eb⟩ := state_external_output_array_loop xs sums index hs a' (Usize.wrapping_add i 1#usize)
    refine ⟨b,?_,?_⟩
    · have hbody : aspis_statement.array_from_fn_copy_loop.body
          external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
          (xs,sums,index) a i = .ok (.cont ((xs,sums,index),a',Usize.wrapping_add i 1#usize)) := by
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



/-- Actual construction and reduction of one state-plus-column output. -/
theorem state_external_output_value (q : aspis_core.field.QM31)
    (sums : Array (Array U64 4#usize) 4#usize) (index : Usize)
    (hs : ∀ c j, (arrayAt (arrayAt sums c) j).val < 2^34) :
    ∃ raw out, aspis_statement.array_from_fn_copy 4#usize core.marker.CopyU64
        external_linear_lazy.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        0#u64 (stateLimbs q,sums,index) = .ok raw ∧
      extension_from_raw_limbs raw = .ok out ∧ CanonQM31 out ∧
      absQM31 out = absQM31 q + stateColumnTower sums index.val := by
  obtain ⟨raw,hr,er⟩ := state_external_output_array_loop (stateLimbs q) sums index hs
    (Array.repeat 4#usize 0#u64) 0#usize
  obtain ⟨out,ho,co,eo⟩ := state_raw_tower raw
  refine ⟨raw,out,hr,ho,co,?_⟩
  rw [eo]
  have ee : (fun j => ((arrayAt raw j).val : M31Exact)) =
      (fun j => ((arrayAt (stateLimbs q) j).val : M31Exact) +
        ((arrayAt (arrayAt sums ⟨index.val%4,by have := Nat.mod_lt index.val (by decide : 0<4); scalar_tac⟩) j).val : M31Exact)) := by
    funext j
    simp only [er,show (0#usize).val=0 from by scalar_tac,Nat.zero_le,ite_true,Nat.cast_add]
  rw [ee,stateTower_add,stateTower_limbs]
  rfl

/-- One actual final state-plus-column update. -/
theorem state_external_output_step (state : Array aspis_core.field.QM31 16#usize)
    (sums : Array (Array U64 4#usize) 4#usize) (i : Usize) (hi : i.val < 16)
    (hc : ∀ j, CanonQM31 (arrayAt state j))
    (hs : ∀ c j, (arrayAt (arrayAt sums c) j).val < 2^34) :
    ∃ b, external_linear_lazy_loop1.body sums state i =
        .ok (.cont (b,Usize.wrapping_add i 1#usize)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=i.val then
        absQM31 (arrayAt state j)+stateColumnTower sums j.val else absQM31 (arrayAt state j)) := by
  let j : Fin (16#usize).val := ⟨i.val,by scalar_tac⟩
  obtain ⟨raw,out,hr,ho,co,eo⟩ := state_external_output_value (arrayAt state j) sums i hs
  obtain ⟨b,hb,eb⟩ := state_array_update state i out (by scalar_tac)
  refine ⟨b,?_,?_,?_⟩
  · dsimp only [j] at hr
    simp only [external_linear_lazy_loop1.body,aspis_statement.poseidon2.POSEIDON2_WIDTH,
      show i < 16#usize from hi,ite_true,array_index_at state i (by scalar_tac),
      show ∀ q, extension_limbs q = .ok (stateLimbs q) from fun _ => rfl,bind_ok,hr,ho,hb,lift]
  · intro k; rw [eb]; split_ifs; exact co; exact hc k
  · intro k; rw [eb]; split_ifs with hk
    · have ek : k=j := Fin.ext hk
      subst k; exact eo
    · rfl

/-- Complete final source loop; each suffix lane gets its model column added. -/
theorem state_external_output_loop (state : Array aspis_core.field.QM31 16#usize)
    (sums : Array (Array U64 4#usize) 4#usize) (i : Usize)
    (hc : ∀ j, CanonQM31 (arrayAt state j))
    (hs : ∀ c j, (arrayAt (arrayAt sums c) j).val < 2^34) :
    ∃ b, external_linear_lazy_loop1 state sums i = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if i.val ≤ j.val then
        absQM31 (arrayAt state j)+stateColumnTower sums j.val else absQM31 (arrayAt state j)) := by
  by_cases hi : i.val < 16
  · obtain ⟨a,ha,ca,ea⟩ := state_external_output_step state sums i hi hc hs
    have inc := state_small_increment i hi
    obtain ⟨b,hb,cb,eb⟩ := state_external_output_loop a sums (Usize.wrapping_add i 1#usize) ca hs
    refine ⟨b,?_,cb,?_⟩
    · unfold external_linear_lazy_loop1; rw [loop.eq_1]
      simp only [uncurry,ha,bind_ok]; exact hb
    · intro j; rw [eb,inc,ea]
      split_ifs <;> first | rfl | omega
  · refine ⟨state,?_,hc,?_⟩
    · unfold external_linear_lazy_loop1; rw [loop.eq_1]
      simp only [external_linear_lazy_loop1.body,uncurry,aspis_statement.poseidon2.POSEIDON2_WIDTH,
        show ¬i < 16#usize from hi,ite_false,bind_ok]
    · intro j
      have hj : j.val < 16 := by have := j.isLt; scalar_tac
      simp only [if_neg (by omega : ¬i.val ≤ j.val)]
termination_by 16-i.val
decreasing_by have := state_small_increment i hi; omega

#print axioms state_external_output_array_loop
#print axioms state_external_output_value
#print axioms state_external_output_step
#print axioms state_external_output_loop
end AspisRefine.Semantic
