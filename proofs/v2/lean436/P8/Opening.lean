import P8.TerminalDegree

noncomputable section
namespace V2.Sound.IOP.Payment
open Finset
open scoped Classical V2.Sound.Concrete
local notation "Z" => V2.ZK.Concrete.Points
open V2.ZK.Concrete (shifted maskIndex)

def pts (x : Point) : Z := ⟨x,0,0,0,0,0,0⟩
def openedAt (t : Trace F) (x : Point) : Opening := fun b c =>
  ∑ j, t c j * V2.ZK.Concrete.weights (pts x) b.val (number j).val

def summand (s : Statement) (t : Trace F) (z : Challenges F) (θ : F)
    (y : Point) (μ η : F) (x : Point) :=
  terminalAt s z θ y μ η x (openedAt t x)

local notation "m" => Record.excluded
theorem answersAt (s : Statement) (D : Geometry M F G) (w : Coins D m) (v : Tuple F) :
    terminal D (completeAir s D) m w (trueAnswers D (completeAir s D) m w v) =
    summand s (data D v) (w .copy) (w .theta) (w .equality) (w .mu) (w .eta) (w .masked) := by
  have h (b : Fin 4) (c : Col) :
      trueAnswers D (completeAir s D) m w v (Fin.castLE (by decide : 4 ≤ 7) b) c =
        openedAt (data D v) (w .masked) b c := by
    let r : Point := w .masked
    change trueAnswers D (completeAir s D) m w v (Fin.castLE (by decide : 4 ≤ 7) b) c =
      openedAt (data D v) r b c
    unfold trueAnswers
    rw [← Function.leftInverse_invFun D.e.injective (openedAt _ _ _ _)]
    apply congrArg (Function.invFun D.e)
    simp only [openedAt,map_sum,map_mul,dot,forms,completeAir,pointWeights,Fin.val_castLE,
      if_pos b.isLt,pts,r]
  have he : (fun b : Fin 4 => trueAnswers D (completeAir s D) m w v
      (Fin.castLE (by decide : 4 ≤ 7) b)) = openedAt (data D v) (w .masked) :=
    funext fun b => funext (h b)
  rw [terminal,he]
  rfl

namespace Degree
variable (r : Point) (i : Fin 10)
local notation "x" => fun t => Function.update r i t

theorem carryD (j : Fin 10) :
    Degree (if j < i then 1 else 0) (fun t => ∏ k : Fin 10, if j < k then x t k else 1) := by
  by_cases lt : j < i
  · rw [if_pos lt]
    apply oneVariable id Function.injective_id i _ (fun _ _ => le_rfl)
    intro k
    exact branch _ (atVar r i k) (const 1)
  · rw [if_neg lt]
    have eq (t : F) : (∏ k : Fin 10, if j < k then x t k else 1) =
        ∏ k : Fin 10, if j < k then r k else 1 := by
      apply prod_congr rfl
      intro k _
      by_cases h : j < k
      · simp only [if_pos h,Function.update_of_ne (show k ≠ i by omega)]
      · rw [if_neg h,if_neg h]
    simp only [eq]
    exact const _

theorem successorD (j : Fin 10) :
    Degree 1 (fun t => shifted (pts (x t)) 1 j) := by
  have a := atVar r i j
  have b := carryD r i j
  have c := (scale 2 a).mul b
  exact ((a.weaken (by split <;> decide : _ ≤ 1)).add
    (b.weaken (by split <;> decide))).sub (c.weaken (by split_ifs <;> omega))

theorem shiftedD (b : ℕ) (hb : b ≠ 1) (j : Fin 10) :
    Degree (if j = i then 1 else 0) (fun t => shifted (pts (x t)) b j) := by
  simp only [shifted,pts,hb,if_false]
  exact branch _ (atVar r i j) (branch _ ((const 1).sub (atVar r i j)) (atVar r i j))

variable (t : Trace F)
theorem stateD (b : Fin 4) (hb : b.val < 3) (ne : b.val ≠ 1) (c : Col) :
    Degree 1 (fun u => openedAt t (x u) b c) := by
  simp only [openedAt,V2.ZK.Concrete.weights,if_pos hb]
  apply sum
  intro k
  apply scale
  apply oneVariable id Function.injective_id i _ (fun _ _ => le_rfl)
  exact fun j => chooseSide _ (shiftedD r i _ ne j)

theorem nextD (c : Col) : Degree 10 (fun u => openedAt t (x u) 1 c) := by
  simp only [openedAt,V2.ZK.Concrete.weights,if_pos (by decide : (1 : Fin 4).val < 3)]
  apply sum
  intro k
  apply scale
  exact prod (fun _ : Fin 10 => 1) (fun j => chooseSide _ (successorD r i j)) (by simp)

theorem maskD : Degree 27 (fun u => openedAt t (x u) 3 29) := by
  simp only [openedAt,V2.ZK.Concrete.weights,if_neg (by decide : ¬(3 : Fin 4).val < 3),
    if_pos (by decide : (3 : Fin 4).val = 3),pts]
  apply sum
  intro k
  apply scale
  apply sum
  intro j
  apply sum
  intro d
  apply branch
  · exact (((atVar r i j).weaken (by split <;> decide : _ ≤ 1)).pow d.val).weaken (by omega)
  · exact const _
end Degree

theorem individual (s : Statement) (t : Trace F) (z : Challenges F)
    (θ : F) (y : Point) (μ η : F) : Individual (summand s t z θ y μ η) :=
  fun r i => Degree.terminalD s r i (a := fun u => openedAt t (Function.update r i u))
    (Degree.stateD r i t 0 (by decide) (by decide)) (Degree.nextD r i t)
    (Degree.stateD r i t 2 (by decide) (by decide)) (Degree.maskD r i t) z θ y μ η

#print axioms answersAt
#print axioms Degree.successorD
#print axioms individual
end V2.Sound.IOP.Payment
