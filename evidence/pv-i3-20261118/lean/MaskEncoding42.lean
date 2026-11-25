import MaskMap42a
import OracleMatch41c
import TerminalEval42a
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem linearSuffix_congr42 (p q : Nat → Polynomial QM31Exact)
    (hc : ∀ i, i < 10 → p i = q i) (k : Nat) : linearSuffix p k = linearSuffix q k := by
  unfold linearSuffix
  apply Finset.sum_congr rfl
  intro i hi
  exact hc i (Finset.mem_Ico.mp hi).2

theorem linearWeighted_congr42 (p q : Nat → Polynomial QM31Exact)
    (hc : ∀ i, i < 10 → p i = q i) (k : Nat) : linearWeighted p k = linearWeighted q k := by
  unfold linearWeighted
  apply Finset.sum_congr rfl
  intro i hi
  exact linearSuffix_congr42 p q hc i

theorem linearForm_congr42 (a b : QM31Exact) (p q : Nat → Polynomial QM31Exact)
    (hc : ∀ i, i < 10 → p i = q i) : linearFormPolynomial a b p = linearFormPolynomial a b q := by
  simp only [linearFormPolynomial, linearSuffix_congr42 p q hc, linearWeighted_congr42 p q hc]

attribute [local irreducible] selectedMaskPolynomial

theorem selectedMaskMap_coord_congr42 (p q : Nat → Polynomial QM31Exact) (v : Fin 29 → Polynomial QM31Exact)
    (hc : ∀ i, i < 10 → p i = q i) : selectedMaskMap41 p v = selectedMaskMap41 q v := by
  change selectedMaskPolynomial (fun i => v (maskIndex41 i)) (fun i => v (maskIndex41 (16+i))) (v 27) p =
    selectedMaskPolynomial (fun i => v (maskIndex41 i)) (fun i => v (maskIndex41 (16+i))) (v 27) q
  simp only [selectedMaskPolynomial, linearForm_congr42 3 22 p q hc, linearForm_congr42 275 150 p q hc]

def publicWeight42 (l : Fin 29) (point : List QM31Exact) : QM31Exact :=
  (selectedMaskMap41 (fun i => C (point.getD i 0)) (Pi.single l 1)).eval 0

/-- ADDED public-record statement for the linking lane: all 29 weights,
including the two zero-weight lanes, are the emitted unit-lane table. -/
def PublicWeights42 (w : Fin 29 → List QM31Exact → QM31Exact) : Prop :=
  ∀ l point, w l point = publicWeight42 l point

attribute [local irreducible] selectedMaskMap41

theorem maskWeights42_of_record (w : Fin 29 → List QM31Exact → QM31Exact) (added_weights : PublicWeights42 w)
    (point : List QM31Exact) (coord : Nat → Polynomial QM31Exact) (z : QM31Exact)
    (hc : ∀ i : Fin 10, (coord i.val).eval z = point.getD i.val 0) : MaskWeights41 w point coord z := by
  intro l
  let unit : Fin 29 → Polynomial QM31Exact := Pi.single l 1
  have hv : (fun j : Fin 29 => freeze42 z (unit j)) = unit := by
    funext j
    by_cases h : j = l
    · subst j; simp [unit]
    · simp [unit, Pi.single_apply, h, Ne.symm h]
  have hm := selectedMaskMap41_map42 (freeze42 z) (freeze_C42 z) coord unit
  rw [hv] at hm
  have he := hm.trans (selectedMaskMap_coord_congr42 (fun i => freeze42 z (coord i))
    (fun i => C (point.getD i 0)) unit (fun i hi => by
      rw [freeze_apply42, hc ⟨i,hi⟩]))
  have heval := congrArg (fun p : Polynomial QM31Exact => p.eval 0) he
  have hval : (selectedMaskMap41 coord unit).eval z = publicWeight42 l point := by
    simpa only [freeze_apply42, Polynomial.eval_C, publicWeight42, unit] using heval
  exact (added_weights l point).trans hval.symm

#print axioms maskWeights42_of_record
end I3
