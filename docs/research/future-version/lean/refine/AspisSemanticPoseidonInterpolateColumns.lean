import AspisSemanticPoseidonInterpolateCell
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Existing tower interpolation at one column, in source order. -/
def stateInterpolateColumn (w : Array aspis_core.field.QM31 3#usize)
    (k0 k1 k2 : Array U32 16#usize) (j : Fin (16#usize).val) : QM31Exact :=
  absQM31 (arrayAt w ⟨0,by scalar_tac⟩)*( (arrayAt k0 j).val : QM31Exact) +
  absQM31 (arrayAt w ⟨1,by scalar_tac⟩)*( (arrayAt k1 j).val : QM31Exact) +
  absQM31 (arrayAt w ⟨2,by scalar_tac⟩)*( (arrayAt k2 j).val : QM31Exact)

/-- One actual interpolation-loop iteration, with four independent limb reductions. -/
theorem state_interpolate_column_step (w : Array aspis_core.field.QM31 3#usize)
    (k0 k1 k2 : Array U32 16#usize) (out : Array aspis_core.field.QM31 16#usize)
    (i : Usize) (hi : i.val<16)
    (hw : ∀ j, CanonQM31 (arrayAt w j))
    (hk0 : ∀ j, (arrayAt k0 j).val<2147483647)
    (hk1 : ∀ j, (arrayAt k1 j).val<2147483647)
    (hk2 : ∀ j, (arrayAt k2 j).val<2147483647)
    (hc : ∀ j, CanonQM31 (arrayAt out j)) :
    ∃ b, interpolate_three_constant_columns_loop.body w k0 k1 k2 out i =
        .ok (.cont (b,Usize.wrapping_add i 1#usize)) ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if j.val=i.val then
        stateInterpolateColumn w k0 k1 k2 j else absQM31 (arrayAt out j)) := by
  let j : Fin (16#usize).val := ⟨i.val,by scalar_tac⟩
  obtain ⟨a,b,c,d,ha,hb,hc',hd,ce,ee⟩ := state_interpolate_three_value
    (arrayAt w ⟨0,by scalar_tac⟩) (arrayAt w ⟨1,by scalar_tac⟩) (arrayAt w ⟨2,by scalar_tac⟩)
    (arrayAt k0 j) (arrayAt k1 j) (arrayAt k2 j)
    (hw _) (hw _) (hw _) (hk0 j) (hk1 j) (hk2 j)
  let value : aspis_core.field.QM31 := ⟨⟨a,b⟩,⟨c,d⟩⟩
  obtain ⟨output,houtput,eoutput⟩ := state_array_update out i value (by scalar_tac)
  dsimp only [j] at ha hb hc' hd
  dsimp only [value] at houtput
  refine ⟨output,?_,?_,?_⟩
  · simp only [interpolate_three_constant_columns_loop.body,aspis_statement.poseidon2.POSEIDON2_WIDTH,
      show i<16#usize from hi,ite_true,
      array_index_at w 0#usize (by decide),array_index_at w 1#usize (by decide),
      array_index_at w 2#usize (by decide),array_index_at k0 i (by scalar_tac),
      array_index_at k1 i (by scalar_tac),array_index_at k2 i (by scalar_tac),
      show (0#usize).val=0 from by scalar_tac,show (1#usize).val=1 from by scalar_tac,
      show (2#usize).val=2 from by scalar_tac,ha,hb,hc',hd,aspis_core.field.CM31.new,bind_ok,lift,houtput]
  · intro k; rw [eoutput]; split_ifs; exact ce; exact hc k
  · intro k; rw [eoutput]; split_ifs with he
    · have ek : k=j := Fin.ext he
      subst k; exact ee
    · rfl

/-- Complete source interpolation loop, including exhausted starts. -/
theorem state_interpolate_column_loop (w : Array aspis_core.field.QM31 3#usize)
    (k0 k1 k2 : Array U32 16#usize) (out : Array aspis_core.field.QM31 16#usize) (i : Usize)
    (hw : ∀ j, CanonQM31 (arrayAt w j))
    (hk0 : ∀ j, (arrayAt k0 j).val<2147483647)
    (hk1 : ∀ j, (arrayAt k1 j).val<2147483647)
    (hk2 : ∀ j, (arrayAt k2 j).val<2147483647)
    (hc : ∀ j, CanonQM31 (arrayAt out j)) :
    ∃ b, interpolate_three_constant_columns_loop w k0 k1 k2 out i = .ok b ∧
      (∀ j, CanonQM31 (arrayAt b j)) ∧
      (∀ j, absQM31 (arrayAt b j) = if i.val≤j.val then
        stateInterpolateColumn w k0 k1 k2 j else absQM31 (arrayAt out j)) := by
  by_cases hi : i.val<16
  · obtain ⟨a,ha,ca,ea⟩ := state_interpolate_column_step w k0 k1 k2 out i hi hw hk0 hk1 hk2 hc
    have inc := state_small_increment i hi
    obtain ⟨b,hb,cb,eb⟩ := state_interpolate_column_loop w k0 k1 k2 a (Usize.wrapping_add i 1#usize) hw hk0 hk1 hk2 ca
    refine ⟨b,?_,cb,?_⟩
    · unfold interpolate_three_constant_columns_loop; rw [loop.eq_1]
      simp only [uncurry,ha,bind_ok]; exact hb
    · intro j
      rw [eb,inc]
      by_cases hn : i.val+1≤j.val
      · simp only [if_pos hn,if_pos (by omega : i.val≤j.val)]
      · rw [if_neg hn,ea]
        by_cases he : j.val=i.val
        · simp only [if_pos he,if_pos (by omega : i.val≤j.val)]
        · simp only [if_neg he,if_neg (by omega : ¬i.val≤j.val)]
  · refine ⟨out,?_,hc,?_⟩
    · unfold interpolate_three_constant_columns_loop; rw [loop.eq_1]
      simp only [interpolate_three_constant_columns_loop.body,aspis_statement.poseidon2.POSEIDON2_WIDTH,
        show ¬i<16#usize from hi,ite_false,bind_ok,uncurry]
    · intro j
      have hj : j.val<16 := j.isLt
      simp only [if_neg (by omega : ¬i.val≤j.val)]
termination_by 16-i.val
decreasing_by have := state_small_increment i hi; omega

/-- Complete source column interpolator on arbitrary canonical columns and weights. -/
theorem state_interpolate_columns_refines (w : Array aspis_core.field.QM31 3#usize)
    (k0 k1 k2 : Array U32 16#usize)
    (hw : ∀ j, CanonQM31 (arrayAt w j))
    (hk0 : ∀ j, (arrayAt k0 j).val<2147483647)
    (hk1 : ∀ j, (arrayAt k1 j).val<2147483647)
    (hk2 : ∀ j, (arrayAt k2 j).val<2147483647) :
    ∃ out, interpolate_three_constant_columns w k0 k1 k2 = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=stateInterpolateColumn w k0 k1 k2 j) := by
  have cz : CanonQM31 aspis_core.field.QM31.ZERO := qm31_zero_canon
  have ca (j) : CanonQM31 (arrayAt (Array.repeat 16#usize aspis_core.field.QM31.ZERO) j) := by
    simpa only [arrayAt,Array.repeat,Array.from_val,List.getElem_replicate] using cz
  obtain ⟨out,ho,co,eo⟩ := state_interpolate_column_loop w k0 k1 k2
    (Array.repeat 16#usize aspis_core.field.QM31.ZERO) 0#usize hw hk0 hk1 hk2 ca
  refine ⟨out,?_,co,?_⟩
  · exact ho
  · intro j
    simpa only [show (0#usize).val=0 from by scalar_tac,Nat.zero_le,ite_true] using eo j

#print axioms state_interpolate_column_step
#print axioms state_interpolate_column_loop
#print axioms state_interpolate_columns_refines
end AspisRefine.Semantic
