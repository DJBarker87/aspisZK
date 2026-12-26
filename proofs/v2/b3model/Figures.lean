import front.Bounds
import b3model.Adaptive

noncomputable section
namespace V2Model.B3.Figures
open V2.ZK3 V2.SimSound3 V2.Cost2 FG D1Route Redirect3 V2.Redirect2 V2.Campaign V2.Cost2.Security
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 768

local notation "N" => (2 ^ 20 : ℕ)
local notation "Offers" => (2 ^ 40 : ℕ)
local notation "Q" => (2 ^ 96 : ℕ)

def total (n q u : ℕ) (K : ℝ) (B : ℕ → ℚ) :=
  min 1 (error n q + K + 2 * (crBound (q+u+4) : ℝ) +
    (saltCRBound (q+u+6) : ℝ) + 2 * (B (q+u+6) : ℝ))

theorem compose {α : Type} (p : PMF α) (main otherNF otherOpening : α → Prop)
    (n q u : ℕ) (K : ℝ) (B : ℕ → ℚ)
    (a : mass p main ≤ fullBoundB3 n q u 6 K B)
    (b : mass p otherNF ≤ (crBound (q+u+4) : ℝ))
    (c : mass p otherOpening ≤ (B (q+u+6) : ℝ)) :
    mass p (fun z => main z ∨ otherNF z ∨ otherOpening z) ≤ total n q u K B := by
  refine le_min (yes_le_one _) ?_
  have h := splitMass p (fun z => main z ∨ otherNF z ∨ otherOpening z)
    main (fun z => otherNF z ∨ otherOpening z) (fun _ e => e)
  have j := splitMass p (fun z => otherNF z ∨ otherOpening z) otherNF otherOpening (fun _ e => e)
  linarith only [h,j,a.trans (min_le_right _ _),b,c]

theorem recovery96 :
    error N Q < (659000012 : ℝ)/10^9/2^37 := by
  have priv : D N Q < (1 : ℝ)/2^130 := enclosure.2.2
  have factor : V2.Sound.RO.factor < 1 + 1 / (2 : ℚ)^95 := by
    linarith only [V2.Sound.RO.factor_small]
  have read : V2.Sound.RO.factor * V2.Sound.readLimit < (6590000001 / 10^10 : ℚ)/2^133 := by
    exact (mul_lt_mul_of_pos_right factor
      (by norm_num [V2.Sound.readLimit,V2.Sound.unit133])).trans_le
        (by norm_num [V2.Sound.readLimit,V2.Sound.unit133])
  have upper : ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) <
      (6590000001 / 10^10 : ℝ)/2^133 := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr read
  have alg := mul_lt_mul_of_pos_left upper (show (0 : ℝ) < ((Q + 1124*N : ℕ) : ℝ) by positivity)
  unfold error overhead Work.algebra
  dsimp only
  rw [← add_assoc]
  refine lt_trans (add_lt_add (add_lt_add_left priv _) (add_lt_add_left alg _)) ?_
  norm_num [Work.birthday, Work.marked, Work.coupling, Nat.choose_two_right, V2.Sound.RO.radix]


theorem campaign96 :
    let u := Campaign.allowance
    total N Q u (keyCost (N+5*N) N Offers (Q+u) 6) saltCRBound <
      (659000014 : ℝ)/10^9/2^37 := by
  intro u
  refine (min_le_right _ _).trans_lt ?_
  unfold u
  linarith only [recovery96, Campaign.key96.2, Campaign.curves96.1, Campaign.curves96.2]

theorem front96 :
    let u := Concrete.auxiliary
    let K := keyCost (N+5*N) N Offers (Q+u) 6
    total N Q u K saltCRBound < (659000014 : ℝ)/10^9/2^37 ∧
    total N Q u K Concrete.design < (659000050 : ℝ)/10^9/2^37 := by
  dsimp only
  constructor <;> refine (min_le_right _ _).trans_lt ?_ <;>
    linarith only [recovery96, Concrete.key96.2, Concrete.curves96.1, Concrete.curves96.2, Concrete.design96]

theorem normalised96 {x : ℝ} (pos : 0 ≤ x) (cap : x ≤ (659000050 : ℝ)/10^9/2^37) :
    (x / (2:ℝ)^96)^5 < 1 / (2:ℝ)^668 := by
  apply (pow_le_pow_left₀ (div_nonneg pos (by positivity))
    (div_le_div_of_nonneg_right cap (by positivity)) 5).trans_lt
  rw [show 668 = 133*5 + 3 by decide, pow_add, pow_mul,
    show (659000050 : ℝ)/10^9/2^37/2^96 = (659000050/10^9)/2^133 by norm_num, div_pow]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_assoc, mul_right_comm]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

#print axioms compose
#print axioms recovery96
#print axioms campaign96
#print axioms front96
#print axioms normalised96
end V2Model.B3.Figures
