import Priv.P7.Screen
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
namespace V2.ZK.Honest
open MvPolynomial
open scoped Classical

variable {A K I : Type} [Fintype A] [Field K] [Fintype I] [DecidableEq I]
  {p : PMF A} {n d : ℕ} {a : ℝ}

theorem degreeRows (P : Matrix I I (MvPolynomial (Fin n) K)) (r : I → ℕ)
    (entries : ∀ i j, (P i j).totalDegree ≤ r i) :
    P.det.totalDegree ≤ ∑ i, r i := by
  have constant (z : ℤ) : totalDegree (z : MvPolynomial (Fin n) K) = 0 := by
    rw [← map_intCast (C : K →+* MvPolynomial (Fin n) K),totalDegree_C]
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [constant,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum fun i _ => entries (σ i) i).trans_eq (Equiv.sum_comp σ r)

/-- It suffices to check one determinant value and individual row
degrees. All intermediate screens and their coefficient tests are derived. -/
theorem rankScreen {x : A → Fin n → K} (hx : Predict p x a)
    (P : Matrix I I (MvPolynomial (Fin n) K)) (r : I → ℕ)
    (entries : ∀ i j, (P i j).totalDegree ≤ r i) (budget : ∑ i, r i ≤ d)
    (witness : Fin n → K) (ok : (P.map (eval witness)).det ≠ 0) :
    ∃ s : Screen p K (A → Prop) n d a, Nonempty (Chain s) ∧
      ∀ i, ¬Chain.fails s i → (P.map (eval (x i))).rank = Fintype.card I := by
  have nonzero : P.det ≠ 0 := by
    intro h
    apply ok
    exact ((eval witness).map_det P).symm.trans (by rw [h,map_zero])
  obtain ⟨s,b,final⟩ := construct hx P.det nonzero ((degreeRows P r entries).trans budget)
  refine ⟨s,⟨b⟩,fun i good => ?_⟩
  have alive := b.survives i (mt (b.firstRoot i).mpr good) (Fin.last n)
  rw [final,RingHom.map_det] at alive
  exact Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr alive))

theorem budgets :
    let w := 10+55+10+27+3*1024
    let v := 3*1024+55+7+6
    5*w = 15870 ∧ w+64*6+84*3+14*v = 47770 ∧
    w+128*6+168*3+21*v = 70386 ∧ (4+8+12)*21*255 = 128520 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms degreeRows
#print axioms rankScreen
#print axioms budgets
end V2.ZK.Honest
