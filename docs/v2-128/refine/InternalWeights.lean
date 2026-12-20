import InternalConstants
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


theorem double_weight (a b c : Quintic) (l : Vector24)
    (ha : CanonF a) (hb : CanonF b) (hc : CanonF c)
    (va : absF a = l 6) (vb : absF b = l 7) (vc : absF c = l 8)
    (j : ℕ) (hj : j < 2) :
    ∃ cst, m31_dot (Array.to_slice (Array.make 3#usize [a,b,c]))
      (Array.to_slice (Array.make 3#usize [rc24 (16+j),rc24 (18+j),rc24 (20+j)])) = Result.ok cst ∧
      CanonF cst ∧ absF cst = doubleRC l j := by
  obtain ⟨v,e,cv,rv⟩ := dot3 a b c (rc24 (16+j)) (rc24 (18+j)) (rc24 (20+j))
    ha hb hc (rc24_canon _ (by omega)) (rc24_canon _ (by omega)) (rc24_canon _ (by omega))
  refine ⟨v,e,cv,?_⟩
  rw [rv,va,vb,vc,rc24_value (16+j) (by omega),
    rc24_value (18+j) (by omega),
    rc24_value (20+j) (by omega)]
  simp only [doubleRC]

theorem quad_weight (a b c d : Quintic) (l : Vector24)
    (ha : CanonF a) (hb : CanonF b) (hc : CanonF c) (hd : CanonF d)
    (va : absF a = l 2) (vb : absF b = l 3) (vc : absF c = l 4) (vd : absF d = l 5)
    (j : ℕ) (hj : j < 4) :
    ∃ cst, m31_dot (Array.to_slice (Array.make 4#usize [a,b,c,d]))
      (Array.to_slice (Array.make 4#usize [rc24 (0+j),rc24 (4+j),rc24 (8+j),rc24 (12+j)])) = Result.ok cst ∧
      CanonF cst ∧ absF cst = quadRC l j := by
  obtain ⟨v,e,cv,rv⟩ := dot4 a b c d (rc24 (0+j)) (rc24 (4+j)) (rc24 (8+j)) (rc24 (12+j))
    ha hb hc hd (rc24_canon _ (by omega)) (rc24_canon _ (by omega)) (rc24_canon _ (by omega)) (rc24_canon _ (by omega))
  refine ⟨v,e,cv,?_⟩
  rw [rv,va,vb,vc,vd,rc24_value (0+j) (by omega),
    rc24_value (4+j) (by omega),
    rc24_value (8+j) (by omega),
    rc24_value (12+j) (by omega)]
  simp only [quadRC,Nat.zero_add]

#print axioms double_weight
#print axioms quad_weight
end
end V2.Refine
