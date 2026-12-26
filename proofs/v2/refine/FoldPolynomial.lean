import Polynomial
import P9.Packet

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential

open Polynomial
local instance : Fact (Irreducible (quadratic F)) := ⟨field_tower.1⟩
open scoped Classical

theorem eval_fold_round (x : Bytes) (b t : G) :
    (foldRound x b).val.eval t =
      (((((readG x 5 * t + readG x 4) * t + (b / 4 - readG x 0)) * t +
        readG x 3) * t + readG x 2) * t + readG x 1) * t + readG x 0 := by
  simp [foldRound,ofFn_eq_sum_monomial,Fin.sum_univ_succ,eval_monomial]
  ring

#print axioms eval_fold_round
end
end V2.Refine
