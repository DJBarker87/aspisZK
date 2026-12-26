import Priv.P12.Pair

noncomputable section
namespace V2.ZK.Packed.Eval
open Sound Concrete Concrete.Fibre Honest.Trial
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
local notation "ι" => algebraMap M F
local notation "φ" => algebraMap M G

def full (i j : ℕ) :=
  if i = 4 then
    if j < 1024 ∧ selected j then
      x ((if j < 320 then j-64 else j-704)/32) ^ (j%16 + 14*(j/16%2))
    else 0
  else front i j

theorem full_eq {a : Points} (h : Fixed a) (i j : ℕ) :
    W a i j = ι (full i j) := by
  unfold full
  split
  · subst i
    split
    next hj =>
      simp only [selected,decide_eq_true_eq] at hj
      let u : Fin 10 := ⟨(if j < 320 then j-64 else j-704)/32,by split <;> omega⟩
      let v : Fin 28 := ⟨j%16+14*(j/16%2),by omega⟩
      have eq : j = maskIndex u v := by
        simp only [u,v,maskIndex]
        split_ifs <;> omega
      exact (congrArg (W a 4) eq).trans ((onMask a u v).trans (by rw [h.1,map_pow]))
    next hj =>
      have ne (u : Fin 10) (v : Fin 28) : j ≠ maskIndex u v := by
        rintro rfl
        exact hj (position u v).symm
      simp only [W,weights,show (4:ℕ) ≠ 0 by decide,show (4:ℕ) < 8 by decide,
        if_false,if_true,show 4-1 = 3 by decide,lt_self_iff_false,ne,Finset.sum_const_zero,map_zero]
  · exact front_eq h _ _ (by intro; contradiction)

def dualAt (j : ℕ) := sum (fun k => real (43^k * full k j)) 8
def dualPair (A : Pair) (i : ℕ) :=
  quarter (sum (fun h => times (dualAt (4*i+h)) (power A ((4-h)%4))) 4)

def fold (A B : Pair) (r j : ℕ) : Pair :=
  let i := j/4
  let t := j%4
  let s := i%4
  if r < 64 then if j/16 = r then times (power A t) (power B s) else 0
  else if r < 148 then
    if s = (r-64)%4 then times (power A t)
      (real (basisAt (101 + ((((r-64)/4)%21 : ℕ) : M)) (4*(j/16)) 8))
    else 0
  else
    let d := (r-148)/2
    if r%2 = 0 then
      if t ≤ d ∧ d < t+4 then quarter (dualAt (4*i+(t+8-d)%4)) else 0
    else if s ≤ d ∧ d < s+4 then quarter (times (power A t) (dualPair A (4*(i/4)+(s+8-d)%4))) else 0

variable {a : Points} {A B : Pair} (h : Fixed a) (hk : a.kappa = 43)
  (ha : a.alpha = embed A) (hb : a.beta = embed B)
include h hk
theorem dualAt_eq (j : ℕ) : dualWeight a j = embed (dualAt j) := by
  simp only [dualWeight,dualAt,embSum,embReal,map_sum,map_mul,map_pow,hk,map_ofNat,
    full_eq h,← IsScalarTower.algebraMap_apply M F G]

include ha
theorem dualPair_eq (i : ℕ) : dual a i = embed (dualPair A i) := by
  simp only [dual,dualPair,embQuarter,embSum,embTimes,embPow,ha,dualAt_eq h hk]

include hb
theorem fold_eq (r j : ℕ) : L a r j = embed (fold A B r j) := by
  have ez : embed 0 = 0 := by simp [embed]
  simp only [L,fold,apply_ite embed,ez,embQuarter,embTimes,embPow,embReal,ha,hb,
    dualAt_eq h hk,dualPair_eq h hk ha,h.2.2,fixedNodes,basis_eq,
    ← IsScalarTower.algebraMap_apply M F G]

#print axioms full_eq
#print axioms dualAt_eq
#print axioms dualPair_eq
#print axioms fold_eq
end V2.ZK.Packed.Eval
