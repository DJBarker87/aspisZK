import F2AverageReadyFinal

/-! Unused witness allowance at the full route capacity. Retain the
quadratic saving for smaller budgets and the constant at zero. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Routing
open WitnessHardnessN1
open UtxoConservation (epsP2Coll)

def reserve (N : Nat) : ℚ :=
  191/2^223 + 255*(N:ℚ)/2^144 +
  3*(N:ℚ)*(2^113+2^33-(N:ℚ))/2^249

theorem row_budget (N t b n : Nat) (hn : N ≤ 2^113+2^33)
    (c d : ℚ) (hc : c ≤ 2^20 * ((min 8000 (N+1):Nat)/p8))
    (hd : d ≤ 2^20 * (((t*b:Nat):ℚ)/p8))
    (h : min 8000 (N+1) + t*b + n ≤ 2^95*N + 2^11) :
    epsP2Coll N + c + d + epsB4 (2^20) N + ((2^20:Nat):ℚ)*((n:ℚ)/p8) +
      reserve N ≤ (((N:ℚ)+1)/2^115 + 3*(N:ℚ)/2^34)/2^100 := by
  have hq : (N:ℚ) ≤ 2^113+2^33 := by exact_mod_cast hn
  have hcap : ((min 8000 (N+1):Nat):ℚ) + ((t*b:Nat):ℚ) + n ≤
      2^95*(N:ℚ) + 2^11 := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg N)
  norm_num [reserve,epsB4,epsKeyRec,p8,epsP2Coll,MerkleForest.poseidon2BirthdayBound,
    MerkleForest.poseidon2DigestCard] at hc hd hcap ⊢
  linarith only [hc,hd,hcap,h2,Nat.cast_nonneg (α := ℚ) N]

#print axioms row_budget
end AspisE2E.F2Average.Routing
