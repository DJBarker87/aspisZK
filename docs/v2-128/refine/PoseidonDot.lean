import PoseidonArithmetic
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential
open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

set_option maxRecDepth 4096

def shift24 (x a b c : F) (i j k : U32) :=
  x + a * algebraMap M F (absM31 i) + b * algebraMap M F (absM31 j) +
    c * algebraMap M F (absM31 k)

theorem poseidon_dot (x a b c : Quintic) (i j k : U32)
    (hx : CanonF x) (ha : CanonF a) (hb : CanonF b) (hc : CanonF c)
    (hi : CanonM31 i) (hj : CanonM31 j) (hk : CanonM31 k) :
    ∃ z, add_dot3_m31 x (Array.make 3#usize [a,b,c]) i j k = Result.ok z ∧ CanonF z ∧
      absF z = shift24 (absF x) (absF a) (absF b) (absF c) i j k := by
  let w := Array.make 3#usize [a,b,c]
  have e : Array.index_usize w 0#usize = Result.ok a ∧ Array.index_usize w 1#usize = Result.ok b ∧
      Array.index_usize w 2#usize = Result.ok c := ⟨rfl,rfl,rfl⟩
  obtain ⟨ea,eb,ec⟩ := e
  obtain ⟨x0,x1,x2,x3,x4⟩ := hx
  obtain ⟨a0,a1,a2,a3,a4⟩ := ha
  obtain ⟨b0,b1,b2,b3,b4⟩ := hb
  obtain ⟨c0,c1,c2,c3,c4⟩ := hc
  obtain ⟨z0,e0,h0,r0⟩ := reduce_three x0 a0 b0 c0 hi hj hk
  obtain ⟨z1,e1,h1,r1⟩ := reduce_three x1 a1 b1 c1 hi hj hk
  obtain ⟨z2,e2,h2,r2⟩ := reduce_three x2 a2 b2 c2 hi hj hk
  obtain ⟨z3,e3,h3,r3⟩ := reduce_three x3 a3 b3 c3 hi hj hk
  obtain ⟨z4,e4,h4,r4⟩ := reduce_three x4 a4 b4 c4 hi hj hk
  refine ⟨five z0 z1 z2 z3 z4,?_,⟨h0,h1,h2,h3,h4⟩,?_⟩
  · change add_dot3_m31 x w i j k = _
    unfold add3raw wide at e0 e1 e2 e3 e4
    simp only [add_dot3_m31,bind_lift,bind_ok,ea,eb,ec,idx0,idx1,idx2,idx3,idx4,e0,e1,e2,e3,e4,five]
  · rw [abs_five,r0,r1,r2,r3,r4,eval5_add,eval5_add,eval5_add]
    simp only [shift24,absF,eval5,map_mul]
    ring

#print axioms poseidon_dot
end
end V2.Refine
