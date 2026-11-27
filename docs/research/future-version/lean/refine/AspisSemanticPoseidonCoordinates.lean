import AspisSemanticPoseidonClosures
import Mathlib.Algebra.BigOperators.Intervals
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon
open scoped BigOperators

/-- Four ordered coordinates, with the existing exact tower carrier. -/
def stateTower (f : Fin (4#usize).val → M31Exact) : QM31Exact :=
  ⟨⟨f ⟨0,by scalar_tac⟩,f ⟨1,by scalar_tac⟩⟩,
    ⟨f ⟨2,by scalar_tac⟩,f ⟨3,by scalar_tac⟩⟩⟩

/-- Coordinates reconstruct the existing abstraction on every source value. -/
theorem stateTower_limbs (x : aspis_core.field.QM31) :
    stateTower (fun j => ((arrayAt (stateLimbs x) j).val : M31Exact)) = absQM31 x := by
  rfl

theorem stateTower_add (f g : Fin (4#usize).val → M31Exact) :
    stateTower (fun j => f j+g j) = stateTower f+stateTower g := by rfl

theorem stateTower_sub (f g : Fin (4#usize).val → M31Exact) :
    stateTower (fun j => f j-g j) = stateTower f-stateTower g := by rfl

theorem stateTower_scale (f : Fin (4#usize).val → M31Exact) (n : Nat) :
    stateTower (fun j => f j*(n:M31Exact)) = stateTower f*(n:QM31Exact) := by
  ext <;> simp [stateTower]

theorem stateTower_sum {ι : Type} (s : Finset ι) (f : ι → Fin (4#usize).val → M31Exact) :
    stateTower (fun j => ∑ i ∈ s, f i j) = ∑ i ∈ s, stateTower (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext <;> simp [stateTower]
  | @insert a s ha ih => simp only [Finset.sum_insert ha,stateTower_add,ih]

/-- Raw reduction yields exactly the coordinate reconstruction. -/
theorem state_raw_tower (a : Array U64 4#usize) :
    ∃ z, extension_from_raw_limbs a = .ok z ∧ CanonQM31 z ∧
      absQM31 z = stateTower (fun j => ((arrayAt a j).val : M31Exact)) :=
  state_extension_from_raw_refines a

/-- The natural ordered nonzero-lane sum becomes the existing model's sum. -/
theorem state_part_sum_model (a : Array aspis_core.field.QM31 16#usize) :
    stateTower (fun j => ((∑ k ∈ Finset.Ico 1 16, stateNat a k j : Nat) : M31Exact)) =
      (List.ofFn (fun i : Fin 15 => absQM31 (arrayAt a
        ⟨i.val+1,by have := i.isLt; scalar_tac⟩))).foldl (·+·) 0 := by
  simp only [Nat.cast_sum]
  rw [stateTower_sum]
  rw [Finset.sum_Ico_eq_sum_range]
  -- Only the fifteen symbolic state entries are expanded.
  simp only [show 16-1=15 from rfl]
  simp [Finset.sum_range_succ,List.ofFn_succ,List.foldl_cons,stateNat,
    stateTower_limbs,Fin.val_zero,Fin.val_succ,add_assoc]

#print axioms stateTower_limbs
#print axioms stateTower_add
#print axioms stateTower_sub
#print axioms stateTower_scale
#print axioms stateTower_sum
#print axioms state_raw_tower
#print axioms state_part_sum_model
end AspisRefine.Semantic
