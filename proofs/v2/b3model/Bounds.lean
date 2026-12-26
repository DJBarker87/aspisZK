import b3model.Ledger

noncomputable section
namespace V2Model.B3
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option exponentiation.threshold 768
set_option maxRecDepth 4096

/-- The older formula counts a fixed 21,345 draws plus a variable count.
B3 adds four base draws for each of two extra inactive rows. -/
def draws := 8246 + (21353 - 21345)
def D (n r : ℕ) := privacyBoundOfFree draws pin3RetryGeom n r 0 0
def sampling (n : ℕ) := (n : ℝ) * samplingLossOfFree draws

def overhead (n Q : ℕ) :=
  let s := Q + 1124*n
  Work.coupling n s + (Work.algebra s + (Work.birthday s + Work.marked s))

def error (n Q : ℕ) := D n Q + overhead n Q

theorem counts :
    1023 + 2 * (811 - 1) = 2643 ∧
    21345 + draws = 29599 ∧ internalOfFree draws = 151520128 := by decide

theorem geom : (109859231 / 100000000 : ℝ) ≤ pin3RetryGeom ∧
    pin3RetryGeom ≤ (109859241 / 100000000 : ℝ) :=
  ⟨geom_sum_ge_const.trans geom_cost_lower, geom_cost_upper.trans geom_sum_le_const⟩

theorem enclosure :
    let x := D (2^20) (2^96)
    620900/10^45 < x ∧ x < 620901/10^45 ∧ x < 1/(2:ℝ)^130 := by
  have est := geom
  unfold D privacyBoundOfFree
  generalize pin3RetryGeom = g at *
  norm_num [internalOfFree, samplingLossOfFree, draws, V2.ZK.Hybrid.Lazy.Secret.cost,
    V2.ZK.Campaign.Seeded.Strict.limit,V2.Sound.RO.radix,V2.Sound.N]
  constructor
  · linarith
  · constructor <;> linarith

theorem geom_nn : 0 ≤ pin3RetryGeom := (by norm_num : (0:ℝ) ≤ 109859231/100000000).trans geom.1

theorem sampling_nn (n : ℕ) : 0 ≤ sampling n := by
  unfold sampling samplingLossOfFree
  positivity

theorem sampling_le (n r : ℕ) : sampling n ≤ D n r := by
  have := geom_nn
  unfold D sampling privacyBoundOfFree V2.ZK.Hybrid.Lazy.Secret.cost
  dsimp only
  repeat refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem monotone {n r n' r' : ℕ} (hn : n ≤ n') (hr : r ≤ r') : D n r ≤ D n' r' := by
  have := geom_nn
  unfold D privacyBoundOfFree V2.ZK.Hybrid.Lazy.Secret.cost V2.ZK.Campaign.Seeded.Strict.limit
    samplingLossOfFree
  dsimp only
  gcongr

theorem overhead_nn (n Q : ℕ) : 0 ≤ overhead n Q := by
  have hf : (0 : ℚ) ≤ V2.Sound.RO.factor := le_max_of_le_left (le_max_of_le_left zero_le_one)
  have ha : (0 : ℚ) ≤ V2.Sound.readLimit := by
    unfold V2.Sound.readLimit V2.Sound.unit133
    positivity
  unfold overhead Work.coupling Work.algebra Work.birthday Work.marked
  dsimp only
  positivity

#print axioms counts
#print axioms enclosure
#print axioms monotone
#print axioms sampling_le
#print axioms overhead_nn
end V2Model.B3
