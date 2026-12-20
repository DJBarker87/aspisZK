import DotLoop
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


theorem dot3 (a b c : Quintic) (i j k : U32)
    (ha : CanonF a) (hb : CanonF b) (hc : CanonF c)
    (hi : CanonM31 i) (hj : CanonM31 j) (hk : CanonM31 k) :
    ∃ z, m31_dot (Array.to_slice (Array.make 3#usize [a,b,c]))
      (Array.to_slice (Array.make 3#usize [i,j,k])) = Result.ok z ∧ CanonF z ∧
      absF z = absF a * baseWeight i + absF b * baseWeight j + absF c * baseWeight k := by
  let x := Array.to_slice (Array.make 3#usize [a,b,c])
  let w := Array.to_slice (Array.make 3#usize [i,j,k])
  let s0 := dotInitial
  have h0 := dot_zero
  let s1 := dotNext s0 a i
  have h1 := dot_bound h0 (by decide) ha hi
  have e0 := dot_step x w s0 0#usize 1#usize a i (by change 0 < 3; decide) (by apply UScalar.val_eq_imp; rw [next_val _ 4#usize (by decide)]; rfl) rfl rfl
  let s2 := dotNext s1 b j
  have h2 := dot_bound h1 (by decide) hb hj
  have e1 := dot_step x w s1 1#usize 2#usize b j (by change 1 < 3; decide) (by apply UScalar.val_eq_imp; rw [next_val _ 4#usize (by decide)]; rfl) rfl rfl
  let s3 := dotNext s2 c k
  have h3 := dot_bound h2 (by decide) hc hk
  have e2 := dot_step x w s2 2#usize 3#usize c k (by change 2 < 3; decide) (by apply UScalar.val_eq_imp; rw [next_val _ 4#usize (by decide)]; rfl) rfl rfl
  obtain ⟨z,ez,cz,rz⟩ := dot_finish s3
  refine ⟨z,?_,cz,?_⟩
  · change m31_dot x w = _
    rw [start_dot,e0,e1,e2,dot_done x w s3 _ (by change ¬3 < 3; decide)]
    simp only [bind_ok,ez]
  · simpa only [zero_add] using rz.trans h3.2.2

theorem dot4 (a b c d : Quintic) (i j k l : U32)
    (ha : CanonF a) (hb : CanonF b) (hc : CanonF c) (hd : CanonF d)
    (hi : CanonM31 i) (hj : CanonM31 j) (hk : CanonM31 k) (hl : CanonM31 l) :
    ∃ z, m31_dot (Array.to_slice (Array.make 4#usize [a,b,c,d]))
      (Array.to_slice (Array.make 4#usize [i,j,k,l])) = Result.ok z ∧ CanonF z ∧
      absF z = absF a * baseWeight i + absF b * baseWeight j + absF c * baseWeight k + absF d * baseWeight l := by
  let x := Array.to_slice (Array.make 4#usize [a,b,c,d])
  let w := Array.to_slice (Array.make 4#usize [i,j,k,l])
  let s0 := dotInitial
  have h0 := dot_zero
  let s1 := dotNext s0 a i
  have h1 := dot_bound h0 (by decide) ha hi
  have e0 := dot_step x w s0 0#usize 1#usize a i (by change 0 < 4; decide) (by apply UScalar.val_eq_imp; rw [next_val _ 4#usize (by decide)]; rfl) rfl rfl
  let s2 := dotNext s1 b j
  have h2 := dot_bound h1 (by decide) hb hj
  have e1 := dot_step x w s1 1#usize 2#usize b j (by change 1 < 4; decide) (by apply UScalar.val_eq_imp; rw [next_val _ 4#usize (by decide)]; rfl) rfl rfl
  let s3 := dotNext s2 c k
  have h3 := dot_bound h2 (by decide) hc hk
  have e2 := dot_step x w s2 2#usize 3#usize c k (by change 2 < 4; decide) (by apply UScalar.val_eq_imp; rw [next_val _ 4#usize (by decide)]; rfl) rfl rfl
  let s4 := dotNext s3 d l
  have h4 := dot_bound h3 (by decide) hd hl
  have e3 := dot_step x w s3 3#usize 4#usize d l (by change 3 < 4; decide) (by apply UScalar.val_eq_imp; rw [next_val _ 4#usize (by decide)]; rfl) rfl rfl
  obtain ⟨z,ez,cz,rz⟩ := dot_finish s4
  refine ⟨z,?_,cz,?_⟩
  · change m31_dot x w = _
    rw [start_dot,e0,e1,e2,e3,dot_done x w s4 _ (by change ¬4 < 4; decide)]
    simp only [bind_ok,ez]
  · simpa only [zero_add] using rz.trans h4.2.2

#print axioms dot3
#print axioms dot4
end
end V2.Refine
