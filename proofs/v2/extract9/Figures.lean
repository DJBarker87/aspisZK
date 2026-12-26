import extract9.Joint

noncomputable section
namespace V2Model.Extract9.Figures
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
    N + 5*N ≤ T ∧ T + 52 < 2^128 ∧ T + N < 2^128 := by
  rw [workExt_eq]
  norm_num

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
  unfold error overhead Work.algebra
  dsimp only
  rw [← add_assoc]
  refine lt_trans (add_lt_add (add_lt_add_left priv _) (add_lt_add_left alg _)) ?_
  norm_num [Work.birthday, Work.marked, Work.coupling, Nat.choose_two_right, V2.Sound.RO.radix]

def fresh (level : ℕ) := ownerBound level N N N T + workCurve level (T + 4)
def total (level : ℕ) := Joint3.limit level N N Q N Q U N W (surcharge level N N T)

theorem freshBounds :
    fresh 128 < (4083849490 : ℝ)/10^15 ∧ fresh 155 < (3051619152 : ℝ)/10^23 := by
  unfold fresh ownerBound surcharge
  rw [work.2.1]
  norm_num [keyCost,Capacity.exclusions,V2.Sound.p,cappedWork,workCurve]

private theorem upper (level : ℕ) :
    total level < 1/(2:ℝ)^130 + ((4794856149063 : ℝ)/10^24 +
      keyCost (N + 5*N) N N T 6 + searches (workDesign level) T +
      surcharge level N N T + treeCostLinear level T) := by
  unfold total Joint3.limit
  apply add_lt_add enclosure.2.2
  refine (min_le_right _ _).trans_lt ?_
  exact add_lt_add_left (add_lt_add_left (add_lt_add_left (add_lt_add_left recovery _) _) _) _

theorem combined :
    total 128 < (1837732750 : ℝ)/10^14 ∧ total 155 < (4931867015 : ℝ)/10^21 := by
  constructor
  · refine (upper 128).trans ?_
    rw [work.2.1]
    norm_num [keyCost,Capacity.exclusions,V2.Sound.p,searches,workDesign,
      treeCostLinear,surcharge,cappedWork,workCurve]
  · refine (upper 155).trans ?_
    rw [work.2.1]
    norm_num [keyCost,Capacity.exclusions,V2.Sound.p,searches,workDesign,
      treeCostLinear,surcharge,cappedWork,workCurve]

#print axioms work
#print axioms recovery
#print axioms freshBounds
#print axioms combined
end V2Model.Extract9.Figures
