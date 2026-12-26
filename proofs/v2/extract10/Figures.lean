import extract10.Joint

noncomputable section
namespace V2Model.Extract10.Figures
open V2Model.B3 V2Model.B3.Joint3 V2Model.B3.Together V2Model.FG
open V2Model.Redirect3 V2.Redirect2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option exponentiation.threshold 768

local notation "N" => (2^20 : ℕ)
local notation "Q" => (2^96 : ℕ)
local notation "U" => (3248488448 : ℕ)
local notation "W" => workExt (Q + 1124*N) N N
local notation "T" => Q + (U + W)

theorem work : W = 694751757087584145404627577208832 ∧
    T = 694830985250098409742224369647616 ∧
    Extract10.overhead N N = 83886144 ∧ T + 52 < 2^128 ∧ T + 83886144 < 2^128 := by
  rw [workExt_eq]
  norm_num [Extract10.overhead]

/-- Tighten the rational enclosure in B3.Figures.recovery96. -/
theorem recovery : error N Q < (4794856149063 : ℝ)/10^24 := by
  have priv : D N Q < (1 : ℝ)/2^130 := enclosure.2.2
  have factor : V2.Sound.RO.factor < 1 + 1 / (2 : ℚ)^95 := by
    linarith only [V2.Sound.RO.factor_small]
  have read : V2.Sound.RO.factor * V2.Sound.readLimit < (659000000000001 / 10^15 : ℚ)/2^133 := by
    exact (mul_lt_mul_of_pos_right factor
      (by norm_num [V2.Sound.readLimit,V2.Sound.unit133])).trans_le
        (by norm_num [V2.Sound.readLimit,V2.Sound.unit133])
  have upper : ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) <
      (659000000000001 / 10^15 : ℝ)/2^133 := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr read
  have alg := mul_lt_mul_of_pos_left upper (show (0 : ℝ) < ((Q + 1124*N : ℕ) : ℝ) by positivity)
  unfold error B3.overhead Work.algebra
  dsimp only
  rw [← add_assoc]
  refine lt_trans (add_lt_add (add_lt_add_left priv _) (add_lt_add_left alg _)) ?_
  norm_num [Work.birthday, Work.marked, Work.coupling, Nat.choose_two_right, V2.Sound.RO.radix]

theorem nonnegative : 0 ≤ error N Q := by
  have h : 0 ≤ V2.Sound.RO.factor := le_max_of_le_left (le_max_of_le_left zero_le_one)
  have d : 0 ≤ D N Q := (sampling_nn _).trans (sampling_le _ _)
  unfold error B3.overhead Work.algebra Work.coupling Work.birthday Work.marked
  dsimp only
  unfold V2.Sound.readLimit V2.Sound.unit133 V2.Sound.RO.radix
  positivity

def fresh (level : ℕ) := min 1 (ownerLimit level N N T + workCurve level (T + 4))
def total (level : ℕ) := combined level N N Q N Q T

theorem freshBounds : fresh 128 = 1 ∧
    (3190508935 : ℝ)/10^17 < fresh 155 ∧ fresh 155 < (3190508936 : ℝ)/10^17 := by
  unfold fresh ownerLimit oneLoss
  rw [work.2.1,work.2.2.1]
  norm_num [V2.Sound.p,cappedWork,workCurve]

theorem saturated : total 128 = D N Q + 1 := by
  unfold total combined
  apply congrArg (D N Q + ·)
  apply min_eq_left
  refine le_trans ?_ (add_le_add_left (add_le_add_left
    (le_add_of_nonneg_left nonnegative) _) _)
  rw [work.2.1]
  norm_num [ownerLimit,oneLoss,Extract10.overhead,V2.Sound.p,searches,workDesign,
    treeCostLinear,cappedWork,workCurve]

theorem combinedBounds :
    (Q : ℝ) / 2^128 < total 155 ∧ total 155 < (3190999071 : ℝ)/10^17 := by
  unfold total combined
  constructor
  · refine lt_of_lt_of_le ?_ (le_add_of_nonneg_left ((sampling_nn _).trans (sampling_le _ _)))
    apply lt_min (by norm_num)
    refine lt_of_lt_of_le ?_ (add_le_add_left (add_le_add_left
      (le_add_of_nonneg_left nonnegative) _) _)
    rw [work.2.1]
    norm_num [ownerLimit,oneLoss,Extract10.overhead,V2.Sound.p,searches,workDesign,
      treeCostLinear,cappedWork,workCurve]
  · refine lt_trans (add_lt_add enclosure.2.2 ((min_le_right _ _).trans_lt
      (add_lt_add_left (add_lt_add_left (add_lt_add_left recovery _) _) _))) ?_
    rw [work.2.1]
    norm_num [ownerLimit,oneLoss,Extract10.overhead,V2.Sound.p,searches,workDesign,
      treeCostLinear,cappedWork,workCurve]

#print axioms work
#print axioms recovery
#print axioms nonnegative
#print axioms freshBounds
#print axioms saturated
#print axioms combinedBounds
end V2Model.Extract10.Figures
