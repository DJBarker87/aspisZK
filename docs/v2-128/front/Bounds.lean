import front.Joint
import d1campaign.Bounds

noncomputable section
namespace V2Model.D1Route.Concrete
open V2Model.D1Route.Campaign
open FG FG.Capacity FG.Chain FG.Routed Redirect3 V2.Redirect2 V2.Campaign V2.Cost2.Security
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 768

local notation "N" => (2 ^ 20 : ℕ)
local notation "Offers" => (2 ^ 40 : ℕ)
local notation "Q" => (2 ^ 96 : ℕ)
def auxiliary := ceiling N N Offers (8*N) (3*N) N (14*N)
local notation "t" => (Q + auxiliary)

theorem counts :
    2972*N = 3116367872 ∧ 57*Offers = 62672162783232 ∧
    3*(8*N) + N + 10*N + 14*N = 51380224 ∧ 2*(3*N + Offers) = 2199029547008 ∧
    3*(Offers + 3*N) = 3298544320512 ∧ auxiliary = 68172904398848 ∧
    ceiling N N N (8*N) (3*N) N (14*N) = 3248488448 ∧
    5912*(Q+1124*N) + 99014419355*Offers = 468396896893198269258311244185600 ∧
    t + 6 < 2^128 := by decide

theorem key96 :
    (1 : ℝ)/2^67 < keyCost (N+5*N) N Offers t 6 ∧ keyCost (N+5*N) N Offers t 6 < (1 : ℝ)/2^66 := by
  norm_num [keyCost, exclusions, auxiliary, ceiling, V2.Sound.p]

theorem curves96 :
    (crBound (t+4) : ℝ) < (1 : ℝ)/2^117 ∧
    (saltCRBound (t+6) : ℝ) < (1 : ℝ)/2^115 := by
  have a : crBound (t+4) < (1 : ℚ)/2^117 := by
    rw [crBound, ite_eq_left (by norm_num [pM, auxiliary, ceiling]), Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM, auxiliary, ceiling])
  have b : saltCRBound (t+6) < (1 : ℚ)/2^115 := by
    rw [saltCRBound, ite_eq_left (by norm_num [pM, auxiliary, ceiling]), Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM, auxiliary, ceiling])
  exact ⟨by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr a,
    by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr b⟩


def design (v : ℕ) : ℚ := min 1 ((v : ℚ)^2 / 2^256)

theorem design96 : (design (t+6) : ℝ) < (1 : ℝ)/2^63 := by
  have a : design (t+6) < (1 : ℚ)/2^63 :=
    (min_le_right _ _).trans_lt (by norm_num [auxiliary, ceiling])
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_lt (K := ℝ)).mpr a

theorem joint96 (curve : ℕ → ℚ) (binding : (curve (t+6) : ℝ) ≤ (1 : ℝ)/2^63) :
    jointBound N Q auxiliary (keyCost (N+5*N) N Offers t 6) curve <
      (659000050 : ℝ)/10^9/2^37 := by
  refine (min_le_right _ _).trans_lt ?_
  linarith only [recovery96, key96.2, curves96.1, curves96.2, binding]

theorem both96 :
    let K := keyCost (N+5*N) N Offers t 6
    jointBound N Q auxiliary K saltCRBound < (659000014 : ℝ)/10^9/2^37 ∧
    jointBound N Q auxiliary K design < (659000050 : ℝ)/10^9/2^37 := by
  refine ⟨(min_le_right _ _).trans_lt ?_,joint96 _ design96.le⟩
  linarith only [recovery96, key96.2, curves96.1, curves96.2]

#print axioms counts
#print axioms key96
#print axioms curves96
#print axioms design96
#print axioms joint96
#print axioms both96
end V2Model.D1Route.Concrete
