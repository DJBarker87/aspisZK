import I3PoseidonGroupStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def matrixGroups {F : Type*} [CommRing F] (p : Nat → F) : Nat → Nat → F
  | 0 => p
  | n+1 => matrixGroup (matrixGroups p n) n

theorem matrixGroup_congr {F : Type*} [CommRing F] (p q : Nat → F) (g j : Nat)
    (hg : g<4) (hj : j<16) (hp : ∀ i, i<16 → p i=q i) : matrixGroup p g j=matrixGroup q g j := by
  unfold matrixGroup
  split
  · rw [hp (4*g) (by omega),hp (4*g+1) (by omega),hp (4*g+2) (by omega),hp (4*g+3) (by omega)]
  · exact hp j hj

theorem matrixGroups_degree (p : Nat → Polynomial QM31Exact) (n j d : Nat)
    (hn : n≤4) (hj : j<16) (hp : ∀ i, i<16 → (p i).natDegree≤d) :
    (matrixGroups p n j).natDegree≤d := by
  induction n generalizing j with
  | zero => exact hp j hj
  | succ n ih =>
    exact matrixGroup_degree _ n j d (by omega) hj (by intro i hi; exact ih i (by omega) hi)

theorem matrixGroup_eval (p : Nat → Polynomial QM31Exact) (g j : Nat) (x : QM31Exact) :
    (matrixGroup p g j).eval x=matrixGroup (fun i => (p i).eval x) g j := by
  unfold matrixGroup
  split
  · unfold externalMatrixRow
    split <;> simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]
  · rfl

theorem matrixGroups_eval (p : Nat → Polynomial QM31Exact) (n j : Nat) (x : QM31Exact) :
    (matrixGroups p n j).eval x=matrixGroups (fun i => (p i).eval x) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [matrixGroups,matrixGroup_eval]
    have hf : (fun i => (matrixGroups p n i).eval x)=matrixGroups (fun i => (p i).eval x) n := by
      funext i
      exact ih i
    rw [hf]
    rfl

#print axioms matrixGroup_congr
#print axioms matrixGroups_degree
#print axioms matrixGroup_eval
#print axioms matrixGroups_eval
end I3
