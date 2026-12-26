import Priv.P10.Transform

noncomputable section
namespace V2.ZK.Concrete.Fibre.Base
open Sound Sound.RO PMF Honest Honest.Trial MvPolynomial
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

def degreeAt (i : ℕ) := if i < 35 then rowCost (i%7) else 0
theorem traceCost : ∑ i : Fin 119, degreeAt i.val = 15870 := by
  rw [Fin.sum_univ_eq_sum_range,show 119 = 35+84 by decide,Finset.sum_range_add]
  have z (i : ℕ) : degreeAt (35+i) = 0 := if_neg (by omega)
  simp only [z,Finset.sum_const_zero,add_zero]
  have blocks (n : ℕ) (hn : n ≤ 5) :
      ∑ i ∈ Finset.range (7*n), degreeAt i = 3174*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Finset.sum_range_add,ih (by omega),Nat.mul_succ]
      congr 1
      have h (j : ℕ) (hj : j ∈ Finset.range 7) : degreeAt (7*n+j) = rowCost j := by
        have lt := Finset.mem_range.mp hj
        rw [degreeAt,if_pos (by omega),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt lt]
      rw [Finset.sum_congr rfl h]
      decide
  exact blocks 5 le_rfl

variable (e : Fin orderF ≃ F)
include e
theorem clearedForm (i : Fin 119) (j : ℕ) :
    ∃ f : MvPolynomial (Fin 65) M, f.totalDegree ≤ degreeAt i.val ∧
      ∀ x, eval x f = cleared (sample x) i j := by
  by_cases h : i.val < 35
  · simp only [cleared,dif_pos h,degreeAt,if_pos h]
    exact entry e _ _ (by omega) _
  · let a := leaf (sample 0) (i.val-35) j
    refine ⟨C a,by rw [totalDegree_C]; omega,fun x => ?_⟩
    rw [eval_C,cleared,dif_neg h]
    rfl

attribute [local irreducible] column
theorem matrixForm (i : Fin 119) (k : Fin 221) :
    ∃ f : MvPolynomial (Fin 65) M, f.totalDegree ≤ degreeAt i.val ∧
      ∀ x, eval x f = matrix (sample x) i k := by
  let j := column common k.val
  obtain ⟨g,d,h⟩ := clearedForm e i j
  obtain ⟨b,c,t⟩ := clearedForm e i 1023
  by_cases a : inactive j
  · exact ⟨g-b,(totalDegree_sub _ _).trans (max_le d c),fun x => by
      simp only [matrix,← show j = column common k.val from rfl,if_pos a,map_sub,h,t]⟩
  · exact ⟨g,d,fun x => by
      simp only [matrix,← show j = column common k.val from rfl,if_neg a,h,sub_zero]⟩

def passesTrace := ∃ (x : Vec) (c : Fin 119 → Fin 221),
  ((matrix (sample x)).submatrix id c).det ≠ 0

theorem tracePolynomial (h : passesTrace) :
    ∃ t : MvPolynomial (Fin 65) M, t ≠ 0 ∧ t.totalDegree ≤ 15870 ∧
      ∀ i, circleOK e i → eval (Sampling.coords e i) t ≠ 0 →
        Dependence.Minor (traceMatrix (fixedPoints e i)) 119 := by
  obtain ⟨x,c,h⟩ := h
  choose P d v using fun i j => matrixForm e i (c j)
  let B : Matrix (Fin 119) (Fin 119) (MvPolynomial (Fin 65) M) := P
  have eq (u) : eval u B.det = ((matrix (sample u)).submatrix id c).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun i j => v i j u)
  refine ⟨B.det,?_,(Honest.degreeRows B _ d).trans_eq traceCost,fun i hi ha => ?_⟩
  · intro z
    exact h ((eq x).symm.trans (by rw [z,map_zero]))
  rw [eq,agrees e i hi] at ha
  exact traceMinor _ c ha

theorem fromThree (t : passesTrace) (h : passes) :
    let d := model e Domain.node
    let μ := uniformOfFintype Pool
    9387089/10000000 < chance μ (fun i => Honest.guard d i = .inr (some i)) ∧
    yes (retry μ (Honest.guard d) Honest.noPublication 8 []) < 1992/10^13 := by
  obtain ⟨f,hf,df,ef⟩ := tracePolynomial e t
  obtain ⟨g,b,hg,dg,hb,db,both⟩ := twoTests e h
  apply fromSpecialisation e f g b hf df hg (dg.trans (by decide)) hb (db.trans (by decide))
  exact fun i c a y z => ⟨fixedNodes,ef i c a,both i c y z⟩

#print axioms traceCost
#print axioms matrixForm
#print axioms tracePolynomial
#print axioms fromThree
end V2.ZK.Concrete.Fibre.Base
