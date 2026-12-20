import Priv.P10.Shared
import Priv.P8.Crossings

noncomputable section
namespace V2.ZK.Campaign.Seeded
open Hybrid Hybrid.Lazy Sound.RO
open scoped V2.Sound.Concrete
set_option exponentiation.threshold 512
set_option autoImplicit false

def loss := samplingCost + 8*(272*atom radix orderF)
def limit (n q k p : ℕ) := q + 1369*k + 2^28*(p+n)
def total (n q k p : ℕ) :=
  min 1 (n * (Secret.cost internal 200 (limit n q k p) radix + loss))

theorem floorValue :
    loss = 8 * (3/(2:ℝ)^256 + 29595/2^496) +
      24576 * (381116250383543610507298442165971595567872/2^256)^2 +
      2176 * (2535301206359416914826800145153/2^256) := by
  unfold loss samplingCost tail rejected atom
  rw [ceiling,remainder]
  unfold radix
  push_cast
  ring

theorem monotone (q k p : ℕ) : Monotone (fun n => total n q k p) := by
  intro n m h
  apply min_le_min le_rfl
  have l : limit n q k p ≤ limit m q k p := by unfold limit; omega
  have nn : 0 ≤ loss := by rw [floorValue]; positivity
  exact mul_le_mul (Nat.cast_le.mpr h) (add_le_add (Secret.cost_mono _ _ _ l) le_rfl)
    (add_nonneg (by unfold Secret.cost; positivity) nn) (Nat.cast_nonneg _)

theorem evaluation :
    total (2^20) (2^96) (2^20) (2^20) =
      1221920743741236125604462089850233627836313334777799044657396127057494009939076048059147396983787489976219 /
      (24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392 : ℝ) := by
  rw [total,floorValue]
  norm_num [Secret.cost,internal,limit,radix,min_def]

theorem boundary :
    total 61504 (2^96) (2^20) (2^20) < dy 128 ∧
    dy 128 < total 61505 (2^96) (2^20) (2^20) ∧
    total 61504 (2^96) 0 0 < dy 128 ∧ dy 128 < total 61505 (2^96) 0 0 ∧
    61680 * loss < dy 128 ∧ dy 128 < 61681 * loss := by
  simp only [total,floorValue,dy,min_lt_iff,lt_min_iff]
  norm_num [Secret.cost,internal,limit,radix]

theorem largest (n : ℕ) :
    total n (2^96) (2^20) (2^20) ≤ dy 128 ↔ n ≤ 61504 := by
  constructor
  · intro h
    by_contra ne
    exact boundary.2.1.not_ge ((monotone _ _ _ (show 61505 ≤ n by omega)).trans h)
  · exact fun h => (monotone _ _ _ h).trans boundary.1.le

theorem oracleOnly :
    (2:ℝ)^20 * Secret.cost internal 200 (limit (2^20) (2^96) (2^20) (2^20)) radix < dy 132 ∧
    dy 124 < (2:ℝ)^20 * loss := by
  rw [floorValue]
  norm_num [dy,Secret.cost,internal,limit,radix]

#print axioms floorValue
#print axioms monotone
#print axioms evaluation
#print axioms boundary
#print axioms largest
#print axioms oracleOnly
end V2.ZK.Campaign.Seeded
