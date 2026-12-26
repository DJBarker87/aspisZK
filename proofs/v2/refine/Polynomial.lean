import Six
import Cubic
import P9.Packet
import Mathlib.Algebra.Polynomial.OfFn

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic
 AspisV2.aspis_core.field.decic
open Polynomial IOP.Sequential
local instance : Fact (Irreducible (quadratic F)) := ⟨field_tower.1⟩
open scoped Classical

theorem skip_eval {K : Type} [Field K] (a : Fin 2 → K) (t : K) :
    (skip (d := 1) a).val.eval t = a 0 + a 1*t^2 := by
  simp [skip,ofFn_eq_sum_monomial,Fin.sum_univ_succ,eval_monomial]

theorem evaluate_quad (x : Bytes) (b : G) (t : F) :
    evaluate x b t = (restore (d := 1) (quad x) b).val.eval (algebraMap F G t) := by
  simp only [IOP.Sequential.restore,IOP.boundary,quad,eval_add,eval_mul,eval_C,eval_X,skip_eval,Fin.val_zero,
    Fin.val_one,evaluate,restoreEval]
  ring

theorem cubic_fold {I : Type} (h : IOP.Block I G) (i : I) (x a b c d : Decic)
    (hx : CanonG x) (ha : CanonG a) (hb : CanonG b) (hc : CanonG c) (hd : CanonG d)
    (e₀ : h (i,0) = absG a) (e₁ : h (i,1) = absG b)
    (e₂ : h (i,2) = absG c) (e₃ : h (i,3) = absG d) :
    ∃ z, cubic_g x (Array.make 4#usize [a,b,c,d]) = Result.ok z ∧ CanonG z ∧
      absG z = IOP.fold (absG x) h i := by
  obtain ⟨z,r,g,e⟩ := cubic _ _ _ _ _ hx ha hb hc hd
  refine ⟨z,r,g,?_⟩
  simp [e,IOP.fold,IOP.Lane,Fin.sum_univ_succ,e₀,e₁,e₂,e₃]
  ring

#print axioms skip_eval
#print axioms evaluate_quad
#print axioms cubic_fold
end
end V2.Refine
