import AspisWeightsInactiveTable0
import AspisWeightsInactiveTable1
import AspisWeightsInactiveTable2
import AspisWeightsInactiveTable3
import AspisWeightsInactiveTable4
import AspisWeightsInactiveTable5
import AspisWeightsInactiveTable6
import AspisWeightsInactiveTable7
import AspisWeightsRowComponents

/-! The pinned twelve masks compute the existing selected inactive columns.
The source loops are a separate refinement obligation. -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
open scoped BigOperators
namespace AspisWeightsInactive
open AspisR1 AspisR1.SelectedOpeningFunctionals AspisWeightsComponents

theorem table (j : Fin 64) (s : Fin 16) :
    inactiveAt j s = (masks (group j)).testBit s.val := by
  fin_cases j
  · exact table_at_0 s
  · exact table_at_1 s
  · exact table_at_2 s
  · exact table_at_3 s
  · exact table_at_4 s
  · exact table_at_5 s
  · exact table_at_6 s
  · exact table_at_7 s
  · exact table_at_8 s
  · exact table_at_9 s
  · exact table_at_10 s
  · exact table_at_11 s
  · exact table_at_12 s
  · exact table_at_13 s
  · exact table_at_14 s
  · exact table_at_15 s
  · exact table_at_16 s
  · exact table_at_17 s
  · exact table_at_18 s
  · exact table_at_19 s
  · exact table_at_20 s
  · exact table_at_21 s
  · exact table_at_22 s
  · exact table_at_23 s
  · exact table_at_24 s
  · exact table_at_25 s
  · exact table_at_26 s
  · exact table_at_27 s
  · exact table_at_28 s
  · exact table_at_29 s
  · exact table_at_30 s
  · exact table_at_31 s
  · exact table_at_32 s
  · exact table_at_33 s
  · exact table_at_34 s
  · exact table_at_35 s
  · exact table_at_36 s
  · exact table_at_37 s
  · exact table_at_38 s
  · exact table_at_39 s
  · exact table_at_40 s
  · exact table_at_41 s
  · exact table_at_42 s
  · exact table_at_43 s
  · exact table_at_44 s
  · exact table_at_45 s
  · exact table_at_46 s
  · exact table_at_47 s
  · exact table_at_48 s
  · exact table_at_49 s
  · exact table_at_50 s
  · exact table_at_51 s
  · exact table_at_52 s
  · exact table_at_53 s
  · exact table_at_54 s
  · exact table_at_55 s
  · exact table_at_56 s
  · exact table_at_57 s
  · exact table_at_58 s
  · exact table_at_59 s
  · exact table_at_60 s
  · exact table_at_61 s
  · exact table_at_62 s
  · exact table_at_63 s

theorem inactive_iff_mask (j : Fin 64) (s : Fin 16) :
    ¬ R0P.CopyActiveRow (row (coefficientIndex j s)) ↔
      (masks (group j)).testBit s.val = true := by
  rw [← table]
  simp [inactiveAt, R0P.CopyActiveRow]

variable {E : Type} [Field E] [Fintype E] [DecidableEq E]
  [Algebra (ZMod AspisCircleGroupOrder.P) E]

theorem selected_inactive_at (cs : List E)
    (z : Fin 2 → AspisR0.ChordGeometry.Point E) (j : Fin 64) (s : Fin 16) :
    rows cs z 0 (coefficientIndex j s) =
      if (masks (group j)).testBit s.val then 1 else 0 := by
  change AspisR0.Opening.coeffWeight rowEquiv
    (AspisR0.Opening.indicator R0P.copyInactiveRows) (coefficientIndex j s) = _
  rw [coeffWeight_indicator_eq_rowIndicator]
  simp only [R0P.copyInactiveRows, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [inactive_iff_mask]

/-- Sum of equality coefficients sharing one of the twelve masks. -/
def groupSum (e : Fin 64 → E) (g : Fin 12) : E :=
  ∑ j : Fin 64, if group j = g then e j else 0

/-- The column accumulator filled by the source's nested group/bit loops. -/
def maskColumn (groups : Fin 12 → E) (s : Fin 16) : E :=
  ∑ g : Fin 12, if (masks g).testBit s.val then groups g else 0

theorem maskColumn_groupSum (e : Fin 64 → E) (s : Fin 16) :
    maskColumn (groupSum e) s =
      ∑ j : Fin 64, e j * (if (masks (group j)).testBit s.val then 1 else 0) := by
  classical
  unfold maskColumn groupSum
  have hswap (g : Fin 12) :
      (if (masks g).testBit s.val then
        ∑ j : Fin 64, if group j = g then e j else 0 else 0) =
      ∑ j : Fin 64, if (masks g).testBit s.val then
        (if group j = g then e j else 0) else 0 := by
    by_cases hm : (masks g).testBit s.val = true <;> simp [hm]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h (g : Fin 12) :
      (if (masks g).testBit s.val then (if group j = g then e j else 0) else 0) =
      (if group j = g then (if (masks (group j)).testBit s.val then e j else 0) else 0) := by
    by_cases hg : group j = g
    · subst g; simp only [ite_true]
    · simp only [hg, ite_false, ite_self]
  simp_rw [h]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  split <;> simp

theorem childIndex_eq_coefficientIndex (j : Fin 64) (b a : Fin 4) :
    childIndex (childIndex j b) a =
      coefficientIndex j ⟨4*b.val+a.val, by have := b.isLt; have := a.isLt; omega⟩ := by
  apply Fin.ext
  simp only [childIndex_val, coefficientIndex]
  ring

/-- Exact identification with the columns used by round-1 relWMle. -/
theorem selected_columns_eq_groups (cs : List E)
    (z : Fin 2 → AspisR0.ChordGeometry.Point E) (r : List E) (b a : Fin 4) :
    columns r (rows cs z 0) b a =
      maskColumn (groupSum (fun j => AspisFuture.StageD.eqw (RingHom.id E) r j.val))
        ⟨4*b.val+a.val, by have := b.isLt; have := a.isLt; omega⟩ := by
  rw [maskColumn_groupSum]
  unfold columns
  apply Finset.sum_congr rfl
  intro j _
  rw [childIndex_eq_coefficientIndex, selected_inactive_at]

/-- The inactive component, with the semantic columns replaced by twelve groups. -/
def groupedInactiveTensor (a0 a1 : E) (e : Fin 64 → E) : E :=
  inactiveTensor a0 a1 (fun b a => maskColumn (groupSum e)
    ⟨4*b.val+a.val, by have := b.isLt; have := a.isLt; omega⟩)

theorem selected_inactive_tensor_eq_groups (cs : List E)
    (z : Fin 2 → AspisR0.ChordGeometry.Point E) (r : List E) (a0 a1 : E) :
    inactiveTensor a0 a1 (columns r (rows cs z 0)) =
      groupedInactiveTensor a0 a1
        (fun j => AspisFuture.StageD.eqw (RingHom.id E) r j.val) := by
  unfold groupedInactiveTensor
  congr 1
  funext b a
  exact selected_columns_eq_groups cs z r b a

#print axioms table
#print axioms inactive_iff_mask
#print axioms selected_inactive_at
#print axioms maskColumn_groupSum
#print axioms childIndex_eq_coefficientIndex
#print axioms selected_columns_eq_groups
#print axioms selected_inactive_tensor_eq_groups
end AspisWeightsInactive
