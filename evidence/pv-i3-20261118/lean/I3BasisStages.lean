import I3RootWrapper
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial

def rootCount (i : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => if i=j then rootCount i j else rootCount i j+1

def rootStage (i : Nat) : Nat → Polynomial M31Exact
  | 0 => 1
  | j+1 => if i=j then rootStage i j else rootStage i j*(X-C (j : M31Exact))

def denomStage (i : Nat) : Nat → M31Exact
  | 0 => 1
  | j+1 => if i=j then denomStage i j else denomStage i j*((i : M31Exact)-j)

theorem rootCount_formula (i j : Nat) : rootCount i j = if i<j then j-1 else j := by
  induction j with
  | zero => simp [rootCount]
  | succ j ih =>
    by_cases he : i=j
    · subst i; simp [rootCount,ih]
    · by_cases hi : i<j
      · have hj : i<j+1 := by omega
        have hp : 0<j := by omega
        simp only [rootCount,ite_eq_right he,ih,ite_eq_left hi,ite_eq_left hj]
        omega
      · have hj : ¬i<j+1 := by omega
        simp only [rootCount,ite_eq_right he,ih,ite_eq_right hi,ite_eq_right hj]

theorem rootCount_before (i j : Nat) (hi : i<28) (hj : j<28) (hne : i≠j) :
    rootCount i j≤26 := by
  rw [rootCount_formula]
  split_ifs <;> omega

theorem rootStage_degree (i j : Nat) : (rootStage i j).natDegree ≤ rootCount i j := by
  induction j with
  | zero => simp [rootStage,rootCount]
  | succ j ih =>
    by_cases he : i=j
    · simpa only [rootStage,rootCount,ite_eq_left he] using ih
    · simp only [rootStage,rootCount,ite_eq_right he]
      calc
        _ ≤ (rootStage i j).natDegree + (X-C (j : M31Exact)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ rootCount i j+1 := by
          have hr : (X-C (j : M31Exact)).natDegree ≤ 1 := Polynomial.natDegree_X_sub_C_le _
          omega

theorem denomStage_nonzero (i : Fin 28) (j : Nat) (hj : j≤28) : denomStage i.val j ≠ 0 := by
  induction j with
  | zero => simp [denomStage]
  | succ j ih =>
    by_cases he : i.val=j
    · simpa only [denomStage,ite_eq_left he] using ih (by omega)
    · simp only [denomStage,ite_eq_right he]
      apply mul_ne_zero (ih (by omega))
      apply sub_ne_zero.mpr
      intro h
      have hh := nodes_distinct (a₁:=i) (a₂:=⟨j,by omega⟩) h
      exact he (congrArg Fin.val hh)

#print axioms rootCount_formula
#print axioms rootCount_before
#print axioms rootStage_degree
#print axioms denomStage_nonzero
end I3
