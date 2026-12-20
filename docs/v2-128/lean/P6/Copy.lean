import P6.Active

noncomputable section
namespace V2.Sound.IOP.Payment
open Finset
open scoped Classical V2.Sound.Concrete
open V2.ZK.Concrete (inactive)

theorem activeSum (h : Row → F) : (∑ i, h i) -
    (∑ i, if inactive (number i) then h i else 0) = ∑ i, cut h i := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold cut
  split <;> simp

variable (s : Statement) (D : Geometry M F G) (opening : Air F G)
local notation "m" => Record.excluded
variable (w : Coins D m)

attribute [local irreducible] links copyLane perm inactive Links.guard Links.reduced
theorem logUp (v : Tuple F) :
    let z : Challenges F := w .copy
    let L := links s (trace D v)
    LogUp D (air s opening) m w L z.1 31 0 1 v ∧
      LogUp D (air s opening) m w L z.2 32 2 3 v := by
  intro z L
  constructor
  · intro zero h
    rw [quotient L _ h]
    apply congrArg (_ * ·)
    have e : (air s opening).sums (data D v) 0 - (air s opening).sums (data D v) 1 =
        ∑ i, cut (data D v 27) i := by
      simp only [air,sums,show (0 : Fin 4).val % 2 = 0 by decide,
        show (1 : Fin 4).val % 2 ≠ 0 by decide,show (0 : Fin 4).val < 2 by decide,
        show (1 : Fin 4).val < 2 by decide,true_or,false_or,if_true]
      exact activeSum _
    rw [e]
    refine (summed s (trace D v) z.1 h _ ?_).symm
    intro i hi
    have b := zero i
    simp only [air,rows,hi,Bool.false_eq_true,
      if_false,show (31 : Fin 33).val = 31 by decide,if_true] at b
    exact b
  · intro zero h
    rw [quotient L _ h]
    apply congrArg (_ * ·)
    have e : (air s opening).sums (data D v) 2 - (air s opening).sums (data D v) 3 =
        ∑ i, cut (data D v 28) i := by
      simp only [air,sums,show (2 : Fin 4).val % 2 = 0 by decide,
        show (3 : Fin 4).val % 2 ≠ 0 by decide,show ¬ (2 : Fin 4).val < 2 by decide,
        show ¬ (3 : Fin 4).val < 2 by decide,true_or,false_or,if_true,if_false]
      exact activeSum _
    rw [e]
    refine (summed s (trace D v) z.2 h _ ?_).symm
    intro i hi
    have b := zero i
    simp only [air,rows,show ¬ (32 : Fin 33).val < 31 by decide,hi,Bool.false_eq_true,
      if_false,show (32 : Fin 33).val ≠ 31 by decide] at b
    exact b

theorem copyTests (C : Codes D) (T : Messages M F G) (p : Strategy (Game D m))
    (read : (msg D m w p .copy : Copies F) = copies s D C T.base) :
    CopyTests D (air s opening) m T w p (links s) := by
  refine ⟨characteristic,copy_identity s opening,?_,fun v _ _ => logUp s D opening w v⟩
  intro u hu
  rw [read]
  exact captures s D C T u hu

#print axioms activeSum
#print axioms logUp
#print axioms copyTests
end V2.Sound.IOP.Payment
