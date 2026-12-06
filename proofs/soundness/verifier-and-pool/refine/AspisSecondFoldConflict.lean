import AspisSecondFoldAlgebra
import OraclePortStoredDecisionDraftC4

/-! First-occurrence word recovery does not identify conflicting later
occurrences. These statements expose the input-domain obstruction, not a
counterexample inhabiting the entire Join.Context. -/
namespace AspisRefine
open AspisR1 AspisV8R15.ExactTowerBase

/-- Twenty-two distinct legal queries, including two children of parent zero. -/
def secondSiblingQueries (j : Fin 22) : Fin 262144 := ⟨j.val,by omega⟩

theorem second_sibling_injective : Function.Injective secondSiblingQueries := by
  intro a b h
  apply Fin.ext
  exact congrArg (fun z : Fin 262144 => z.val) h

theorem second_sibling_parent :
    parentIndex (n := 65536) (secondSiblingQueries 0) = parentIndex (n := 65536) (secondSiblingQueries 1) := by
  apply Fin.ext
  rfl

/-- A later distinct query in that parent uses opening zero in the model. -/
theorem second_sibling_first_occurrence :
    OraclePortStoredDecisionDraftC4.selectedPosition secondSiblingQueries 2 0 = some 0 := by
  rfl

/-- Arbitrary geometry scalars do not remove a conflict in the constant
channel. At alpha=0 the all-zero and all-one payloads give different cubics. -/
theorem second_constant_payload_conflict (ix iy iz : AspisWideTower.WideExact) :
    finalCubic 0 (finalSharedChannels ix iy iz (fun _ => 0)) = 0 ∧
    finalCubic 0 (finalSharedChannels ix iy iz (fun _ => 1)) = 1 := by
  have hb : (4 : M31Exact) ≠ 0 := by decide
  have h4 : (4 : AspisWideTower.WideExact) ≠ 0 := by
    have h := (algebraMap M31Exact AspisWideTower.WideExact).injective.ne hb
    simpa only [map_ofNat,map_zero] using h
  constructor
  · simp [finalCubic,finalSharedChannels]
  · norm_num [finalCubic,finalSharedChannels,h4]

#print axioms second_sibling_injective
#print axioms second_sibling_parent
#print axioms second_sibling_first_occurrence
#print axioms second_constant_payload_conflict
end AspisRefine
