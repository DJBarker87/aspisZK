import Priv.P12.Weights
import Priv.P8.Coordinates

noncomputable section
namespace V2.ZK.Packed.Eval
open Sound Concrete
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
local notation "ι" => algebraMap M F
local notation "φ" => algebraMap M G
local notation "ρ" => AdjoinRoot.root (quadratic F)

abbrev Pair := M × M
def embed (v : Pair) := φ v.1 + ρ * φ v.2
def real (x : M) : Pair := (x,0)
def times (v w : Pair) : Pair := (v.1*w.1-v.2*w.2,v.1*w.2+v.2*w.1)
def power (v : Pair) : ℕ → Pair
  | 0 => real 1
  | n+1 => times (power v n) v

theorem square : ρ^2 = -1 := by
  have h : Polynomial.aeval (ρ : G) (quadratic F) = 0 := by
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  have z := (congrArg (Polynomial.aeval (ρ : G)) (quadratic_eq F)).symm.trans h
  rw [map_add,map_pow,Polynomial.aeval_X,map_one] at z
  exact eq_neg_of_add_eq_zero_left z

theorem embReal (v : M) : embed (real v) = φ v := by simp [embed,real]
theorem embAdd (v w : Pair) : embed (v+w) = embed v + embed w := by
  simp [embed]
  ring
theorem embTimes (v w : Pair) : embed (times v w) = embed v * embed w := by
  simp only [embed,times,map_sub,map_mul,map_add]
  linear_combination -(φ v.2 * φ w.2) * square
theorem embPow (v : Pair) (k : ℕ) : embed (power v k) = embed v ^ k := by
  induction k with
  | zero => rw [power,embReal,map_one,pow_zero]
  | succ k ih => rw [power,embTimes,ih,pow_succ]

def sum (v : ℕ → Pair) : ℕ → Pair
  | 0 => (0,0)
  | n+1 => sum v n + v n

theorem embSum (v : ℕ → Pair) (n : ℕ) :
    embed (sum v n) = ∑ i ∈ Finset.range n, embed (v i) := by
  induction n with
  | zero => simp [sum,embed]
  | succ n ih => rw [sum,embAdd,ih,Finset.sum_range_succ]

def quarter (z : Pair) := times z (real (4:M)⁻¹)

theorem embQuarter (v : Pair) : embed (quarter v) = embed v/4 := by
  rw [quarter,embTimes,embReal,map_inv₀,map_ofNat,div_eq_mul_inv]

def part (v : Pair) (i : ℕ) := if i = 0 then v.1 else v.2

theorem coordinate (v : Pair) (i : ℕ) (h : i < 2) :
    coord field_tower.1.ne_zero (embed v) i = ι (part v i) := by
  have eq : unpack (ι v.1,ι v.2) = embed v := by
    simp only [unpack,Concrete.pair,LinearMap.add_apply,LinearMap.smulRight_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,Algebra.smul_def,mul_one,
      ← IsScalarTower.algebraMap_apply M F G,embed,mul_comm ρ]
  have z := unpackInj ((Concrete.recover (embed v)).trans eq.symm)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact congrArg Prod.fst z
  · exact congrArg Prod.snd z

#print axioms square
#print axioms embReal
#print axioms embAdd
#print axioms embTimes
#print axioms embPow
#print axioms embSum
#print axioms embQuarter
#print axioms coordinate
end V2.ZK.Packed.Eval
