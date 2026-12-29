import nkwallet.join.RetryLawNK
noncomputable section
namespace V2.Coupling.NK.R3
open PMF Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Honest ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire SimSound3 SimSound3.NK
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

def cost (h m : ℕ) : ℝ :=
  (m*h + (m:ℝ)*(m-1)/2) / (radix : ℝ)

private theorem step (h m : ℕ) :
    birthday h (m+1) ≤ birthday h m + ((h:ℝ)+m)/radix := by
  let N := (radix:ℝ)
  have pos : 0 < N := by unfold N; exact Nat.cast_pos.mpr (by unfold radix; positivity)
  let a := (((radix-h).descFactorial m : ℕ) : ℝ) / N^m
  have le : a ≤ 1 := by
    apply (div_le_one (by positivity : 0 < N^m)).mpr
    unfold N
    exact_mod_cast (Nat.descFactorial_le_pow (radix-h) m).trans
      (Nat.pow_le_pow_left (Nat.sub_le radix h) m)
  let b := (((radix-h-m : ℕ) : ℝ)) / N
  have small : 1 - b ≤ ((h:ℝ)+m)/N := by
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ pos,one_mul]
    unfold N
    exact_mod_cast (show radix ≤ h + m + (radix - h - m) by omega)
  have bound : 0 ≤ 1-b := by
    apply sub_nonneg.mpr
    apply (div_le_one pos).mpr
    unfold N
    exact_mod_cast (show radix-h-m ≤ radix by omega)
  have recEq : birthday h (m+1) = 1 - a*b := by
    unfold birthday a b N
    rw [Nat.descFactorial_succ,Nat.cast_mul,pow_succ,div_mul_div_comm,mul_comm ((↑(radix-h-m : ℕ)):ℝ)]
  rw [recEq]
  change 1-a*b ≤ 1-a + ((h:ℝ)+m)/N
  linarith only [small,mul_le_mul_of_nonneg_right le bound]

theorem unionBound (h m : ℕ) : birthday h m ≤ cost h m := by
  induction m with
  | zero => simp [birthday,cost]
  | succ m ih =>
    refine (step h m).trans ((add_le_add_left ih _).trans ?_)
    unfold cost
    push_cast
    exact le_of_eq (by ring)

theorem emptyCampaign : cost 0 (8*2^20) < (1:ℝ)/2^211 := by
  norm_num [cost,radix]

#print axioms unionBound
#print axioms emptyCampaign
end V2.Coupling.NK.R3
