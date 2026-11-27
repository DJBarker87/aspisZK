import MaskEncoding42
import OracleMatch41c
import TerminalEval42a
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

attribute [local irreducible] selectedMaskMap41 selectedMaskPolynomial

theorem maskWeights42_at_point (w : Fin 29 → List QM31Exact → QM31Exact) (point : List QM31Exact) (added_weights : ∀ l, w l point = publicWeight42 l point)
    (coord : Nat → Polynomial QM31Exact) (z : QM31Exact)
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
  exact (added_weights l).trans hval.symm

#print axioms maskWeights42_at_point

/-- ADDED statement about g.w on the opened, ten-coordinate domain only. -/
def PublicWeightsOnPoints42 (w : Fin 29 → List QM31Exact → QM31Exact) : Prop :=
  ∀ point, point.length = 10 → ∀ l, w l point = publicWeight42 l point

theorem maskWeights42_on_points (w : Fin 29 → List QM31Exact → QM31Exact)
    (added_weights : PublicWeightsOnPoints42 w) (point : List QM31Exact) (hlen : point.length = 10)
    (coord : Nat → Polynomial QM31Exact) (z : QM31Exact)
    (hc : ∀ i : Fin 10, (coord i.val).eval z = point.getD i.val 0) : MaskWeights41 w point coord z :=
  maskWeights42_at_point w point (added_weights point hlen) coord z hc

#print axioms maskWeights42_on_points
end I3
