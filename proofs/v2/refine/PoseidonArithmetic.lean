import Square
import Horner
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential
open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

-- Adapted from state_poseidon_pow5_refines in AspisSemanticPoseidonArithmetic.
theorem power_five (x : Quintic) (hx : CanonF x) :
    ∃ z, Quintic.pow5 x = Result.ok z ∧ CanonF z ∧ absF z = absF x ^ 5 := by
  obtain ⟨a,ea,ca,ra⟩ := f_square x hx
  obtain ⟨b,eb,cb,rb⟩ := f_square a ca
  obtain ⟨z,ez,cz,rz⟩ := f_mul b x cb hx
  refine ⟨z,by simp only [Quintic.pow5,ea,eb,ez,bind_ok],cz,?_⟩
  rw [rz,rb,ra]
  ring

theorem reduce_twice (x : U64) :
    ∃ z, red_u64 x = Result.ok z ∧ CanonM31 z ∧ absM31 z = (x.val : M) := by
  have h := mersenneFold_u64_bound x.val (by have := U64.le_max x; omega)
  obtain ⟨z,e,c,r⟩ := red1_refines (fold64 x) (by rw [fold_val]; omega)
  rw [fold_val,mersenneFold_residue] at r
  refine ⟨z,?_,c,r⟩
  simp only [red_u64,fold_eq,bind_ok]
  simpa only [red1,fold_eq,bind_ok] using e

def add3raw (x a b c i j k : U32) :=
  U64.wrapping_add (U64.wrapping_add (U64.wrapping_add (UScalar.cast .U64 x)
    (wide a i)) (wide b j)) (wide c k)

theorem reduce_three {x a b c i j k : U32} (hx : CanonM31 x)
    (ha : CanonM31 a) (hb : CanonM31 b) (hc : CanonM31 c)
    (hi : CanonM31 i) (hj : CanonM31 j) (hk : CanonM31 k) :
    ∃ z, red_u64 (add3raw x a b c i j k) = Result.ok z ∧ CanonM31 z ∧
      absM31 z = absM31 x + absM31 a * absM31 i + absM31 b * absM31 j + absM31 c * absM31 k := by
  have f := sum_fit (sum_fit (sum_fit (addend hx) (product_fit ha hi) (by decide))
    (product_fit hb hj) (by decide)) (product_fit hc hk) (by decide)
  obtain ⟨z,e,c,r⟩ := reduce_twice (add3raw x a b c i j k)
  exact ⟨z,e,c,r.trans f.2⟩

#print axioms power_five
#print axioms reduce_twice
#print axioms reduce_three
end
end V2.Refine
