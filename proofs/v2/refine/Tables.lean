import Cells
import Encode

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_core.field.decic
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential

open V2.Sound.Certificate
scoped instance charF : CharP F p :=
  charP_of_injective_algebraMap (algebraMap M F).injective p

abbrev Row := Array U64 5#usize
abbrev Matrix4 := Array Row 4#usize
def col (m : Matrix4) (i : ℕ) : Row := m.val[i]?.getD (Array.repeat 5#usize 0#u64)
def vec (r : Row) : Vec := ⟨(limb r 0).val, (limb r 1).val, (limb r 2).val, (limb r 3).val, (limb r 4).val⟩
def small (r : Row) : Prop := (limb r 0).val < p ∧
  (limb r 1).val < p ∧
  (limb r 2).val < p ∧
  (limb r 3).val < p ∧
  (limb r 4).val < p
def good (m : Matrix4) : Prop :=
  small (col m 0) ∧ small (col m 1) ∧ small (col m 2) ∧ small (col m 3)

def t : F := AdjoinRoot.root V2.Sound.quintic

theorem t_ne : t ≠ 0 := by
  have eq : t^5 = t+6 := root5
  intro h
  rw [h,zero_pow (by decide : 5 ≠ 0),zero_add] at eq
  have hk : (0:M) = 6 := (algebraMap M F).injective (by rw [map_zero,map_ofNat]; exact eq)
  exact (by decide : (0:M) ≠ 6) hk

theorem indet_value : val t indet = t := by
  simpa only [pow_zero,pow_one] using (start t).symm

theorem first_column : val t (vec (col FROB1 0)) = t^p := by
  have eq : mul (vec (col FROB1 0)) indet =
      ⟨1479562402,1051477782,821439466,1434984012,274035591⟩ := by
    unfold FROB1
    decide
  apply mul_right_cancel₀ t_ne
  rw [← pow_succ,show p+1 = 2^31 by decide,(rootPowers t root5).1,
    ← eq, product t root5,indet_value]

theorem second_column : val t (vec (col FROB2 0)) = t^(p^2 : ℕ) := by
  have eq : mul (vec (col FROB2 0))
      ⟨1234839538,1992581654,1753685157,802879846,352792069⟩ =
      mul ⟨6904711,143867748,1735085756,2059304456,1083810662⟩ indet := by
    unfold FROB2
    decide
  obtain ⟨_,u,v⟩ := rootPowers t root5
  apply mul_right_cancel₀ (pow_ne_zero (2^32 : ℕ) t_ne)
  rw [← pow_add,show p^2+2^32 = 2^62+1 by decide,pow_succ t (2^62),u,v,
    ← product t root5,eq,product t root5,indet_value]

def PowersOf (m : Matrix4) (n : ℕ) :=
  val t (vec (col m 0)) = t^n ∧
  val t (vec (col m 1)) = (t^n)^2 ∧
  val t (vec (col m 2)) = (t^n)^3 ∧
  val t (vec (col m 3)) = (t^n)^4

theorem columns (m : Matrix4) (n : ℕ) (h : val t (vec (col m 0)) = t^n)
    (h1 : mul (vec (col m 0)) (vec (col m 0)) = vec (col m 1))
    (h2 : mul (vec (col m 1)) (vec (col m 0)) = vec (col m 2))
    (h3 : mul (vec (col m 2)) (vec (col m 0)) = vec (col m 3)) :
    PowersOf m n := by
  refine ⟨h,?_,?_,?_⟩
  · rw [← h1,product t root5,h,pow_two]
  · rw [← h2,product t root5,← h1,product t root5,h,pow_succ _ 2,pow_two]
  · rw [← h3,product t root5,← h2,product t root5,← h1,product t root5,h,
        pow_succ _ 3,pow_succ _ 2,pow_two]

theorem table1 : good FROB1 ∧ PowersOf FROB1 p := by
  refine ⟨?_,columns _ _ first_column ?_ ?_ ?_⟩
  · unfold good small FROB1
    decide
  all_goals unfold FROB1; decide

theorem table2 : good FROB2 ∧ PowersOf FROB2 (p^2) := by
  refine ⟨?_,columns _ _ second_column ?_ ?_ ?_⟩
  · unfold good small FROB2
    decide
  all_goals unfold FROB2; decide

#print axioms t_ne
#print axioms indet_value
#print axioms first_column
#print axioms second_column
#print axioms columns
#print axioms table1
#print axioms table2
end
end V2.Refine
