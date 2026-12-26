import extract8.Joint

noncomputable section
namespace V2Model.Extract8.Figures
open V2Model.B3 V2Model.B3.Joint3 V2Model.B3.Together V2Model.FG
open V2Model.Redirect3 V2.Redirect2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

local notation "N" => (2^20 : ℕ)
local notation "Q" => (2^96 : ℕ)
local notation "U" => (3248488448 : ℕ)
local notation "W" => workExt (Q + 1124*N) N N

theorem work : W = 694751757087584145404627577208832 ∧
    Q + (U + W) = 694830985250098409742224369647616 ∧ Q + (U + W) + 52 < 2^128 := by
  rw [workExt_eq]
  norm_num

theorem gap :
    1/(2:ℝ)^146 < loss N N ∧ loss N N < 1/(2:ℝ)^145 := by
  norm_num [loss,V2.Sound.p]

def total (level : ℕ) := Joint3.limit level N N Q N Q U N W (loss N N)

private theorem upper (level : ℕ) :
    total level < 1/(2:ℝ)^130 + ((659000012 : ℝ)/10^9/2^37 +
      keyCost (N + 5*N) N N (Q + (U + W)) 6 +
      searches (workDesign level) (Q + (U + W)) + 1/(2:ℝ)^145 +
      treeCostLinear level (Q + (U + W))) := by
  unfold total Joint3.limit
  apply add_lt_add enclosure.2.2
  refine (min_le_right _ _).trans_lt ?_
  exact add_lt_add_left (add_lt_add (add_lt_add_left (add_lt_add_left
    V2Model.B3.Figures.recovery96 _) _) gap.2) _

theorem combined :
    total 128 < (16335403 : ℝ)/10^12 ∧ total 155 < (49166535 : ℝ)/10^19 := by
  constructor
  · refine (upper 128).trans ?_
    rw [work.2.1]
    norm_num [keyCost,Capacity.exclusions,V2.Sound.p,searches,workDesign,
      treeCostLinear,cappedWork,workCurve]
  · refine (upper 155).trans ?_
    rw [work.2.1]
    norm_num [keyCost,Capacity.exclusions,V2.Sound.p,searches,workDesign,
      treeCostLinear,cappedWork,workCurve]

theorem withExcess (level : ℕ) (ε : ℝ) (nn : 0 ≤ ε) :
    Joint3.limit level N N Q N Q U N W (loss N N + ε) ≤ total level + ε := by
  have grow (a b c d : ℝ) :
      a + min 1 (b + (c + ε) + d) ≤ a + min 1 (b + c + d) + ε := by
    rcases le_total 1 (b + c + d) with hi | lo
    · rw [min_eq_left hi]
      linarith only [min_le_left (1 : ℝ) (b + (c + ε) + d),nn]
    · rw [min_eq_right lo]
      linarith only [min_le_right (1 : ℝ) (b + (c + ε) + d)]
  unfold total Joint3.limit
  exact grow _ _ _ _

#print axioms withExcess
#print axioms work
#print axioms gap
#print axioms combined
end V2Model.Extract8.Figures
