import joint.Limits
import joint.Settled
import joint.Linked

noncomputable section
namespace V2Model.B3.Together.Referee
open V2Model.B3.Together
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 768

local notation "N0" => (2^20 : ℕ)
local notation "Q0" => (2^96 : ℕ)
local notation "K0" => (2^40 : ℕ)
local notation "U0" => D1Route.Concrete.auxiliary

/-- Linear 128-bit attack-work curve `min(1, v / 2^128)` used in WORK.md and
REFEREE-D1CAMPAIGN.md (contrast `birthday 128 v = min(1, (v / 2^128)^2)`). -/
def linear128 (v : ℕ) : ℝ := min 1 ((v : ℝ) / 2^128)
def linearDesign : Costs := ⟨linear128, linear128, linear128⟩

/-- Replacing `birthday 128` with `linear128` pushes the Q = 2^96 bound strictly
above 2^-30 (strictly below 126 work-normalised bits when divided by Q = 2^96). -/
theorem probe_linear128_below_126_work_bits :
    (1 : ℝ) / 2^30 < ceiling linearDesign N0 N0 Q0 K0 Q0 U0 N0 := by
  have h4 : linear128 (Q0 + U0 + 4) = ((Q0 + U0 + 4 : ℕ) : ℝ) / 2^128 := by
    apply min_eq_right
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  have h6 : linear128 (Q0 + U0 + 6) = ((Q0 + U0 + 6 : ℕ) : ℝ) / 2^128 := by
    apply min_eq_right
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  have hsum : (1 : ℝ) / 2^30 < searches linearDesign (Q0 + U0) := by
    unfold searches linearDesign; dsimp only; rw [h4, h6]
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
  have hlt1 : error N0 Q0 + keyCost (N0 + 5*N0) N0 K0 (Q0 + U0) 6 + searches linearDesign (Q0 + U0) < 1 := by
    unfold searches linearDesign; dsimp only; rw [h4, h6]
    have hK := D1Route.Concrete.key96.2
    have hA := Figures.recovery96
    norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling] at *
    linarith
  have hD : (0 : ℝ) ≤ D N0 Q0 := (sampling_nn N0).trans (sampling_le N0 Q0)
  have hK : (0 : ℝ) ≤ keyCost (N0 + 5*N0) N0 K0 (Q0 + U0) 6 :=
    le_trans (by positivity) D1Route.Concrete.key96.1.le
  have hA : (0 : ℝ) ≤ error N0 Q0 := by
    unfold error overhead; dsimp only
    have halg : (0 : ℝ) ≤ Work.algebra (Q0 + 1124*N0) := by
      unfold Work.algebra
      have hq : (0 : ℚ) ≤ V2.Sound.RO.factor * V2.Sound.readLimit := by
        unfold V2.Sound.RO.factor V2.Sound.readLimit V2.Sound.unit133; positivity
      exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hq)
    have hc : (0 : ℝ) ≤ Work.coupling N0 (Q0 + 1124*N0) := by unfold Work.coupling; positivity
    have hb : (0 : ℝ) ≤ Work.birthday (Q0 + 1124*N0) := by unfold Work.birthday; positivity
    have hm : (0 : ℝ) ≤ Work.marked (Q0 + 1124*N0) := by unfold Work.marked; positivity
    linarith [hD, halg, hc, hb, hm]
  unfold ceiling
  rw [min_eq_right hlt1.le]
  exact hsum.trans_le (le_add_of_nonneg_of_le hD (le_add_of_nonneg_of_le (add_nonneg hA hK) le_rfl))

/-- At Q = 2^96, the quadratic `birthday 128` curve sits ~24 bits below `error N Q`,
whereas the linear `linear128` curve dominates `error N Q` and exceeds the `price 128` cap. -/
theorem probe_linear128_refutes_price128 :
    (659000100 : ℝ)/10^9/2^37 < ceiling linearDesign N0 N0 Q0 K0 Q0 U0 N0 :=
  lt_trans (by norm_num) probe_linear128_below_126_work_bits

/-- At `t = Q + U + 6`, `birthday 155 t` is strictly smaller than the ideal-permutation
bound `saltCRBound t` (by roughly a factor of 4.5). -/
theorem probe_birthday155_below_saltCRBound :
    birthday 155 (Q0 + U0 + 6) < (saltCRBound (Q0 + U0 + 6) : ℝ) := by
  have hb : birthday 155 (Q0 + U0 + 6) ≤ (((Q0 + U0 + 6 : ℕ) : ℝ) / 2^155)^2 :=
    min_le_right _ _
  have hs : (((Q0 + U0 + 6 : ℕ) : ℝ) / 2^155)^2 < (saltCRBound (Q0 + U0 + 6) : ℝ) := by
    have hq : (((Q0 + U0 + 6 : ℕ) : ℚ) / 2^155)^2 < saltCRBound (Q0 + U0 + 6) := by
      rw [saltCRBound, ite_eq_left (by norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]),
          Nat.choose_two_right]
      apply lt_min
      · norm_num [D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
      · norm_num [pM, D1Route.Concrete.auxiliary, D1Route.Concrete.ceiling]
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hq
  exact hb.trans_lt hs

/-- `Example.game.accept` accepts empty-proof offers (`[]`, `[]`) independent of the
oracle trace, and `Example.batch.extract` always returns `none`. -/
theorem probe_example_degenerate_acceptance_and_extraction :
    (∀ tr k, Example.game.accept tr (One.offer (Build.request k)) ∧
      (One.offer (Build.request k)).proof = [] ∧
      (One.offer (Build.request k)).claims = []) ∧
    (∀ b sw i, Example.batch.extract b sw i = none) :=
  ⟨fun _ k => ⟨⟨k, rfl⟩, rfl, rfl⟩, fun _ _ _ => rfl⟩

/-- Both `Example` and `Settled` reuse `Build.wTraceLog`, which has zero change
and fails the PIN-5 entry guard `Build.passesChange`. -/
theorem probe_example_zero_change (x : Keys 1) :
    ¬ Build.passesChange (Build.wTraceLog (x 0)) ∧
    cellM (Example.menu.rows x ()) 508 6 = 0 ∧
    cellM (Example.Settled.rows.rows x ()) 508 6 = 0 :=
  ⟨Build.rejected (x 0), (Build.zeroChange (x 0)).1, (Build.zeroChange (x 0)).1⟩

/-- `Example.report` compares the deposit note to itself, so `Settlement.reported`
is identically `False` in `Example.instanceB3`. -/
theorem probe_example_report_self_pair (z : Sample 1 1 1) :
    (Example.report z).a.origin = (Example.report z).b.origin ∧
    ¬ Settlement.reported (Example.book.ledger z) (Example.report z) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, _, ne, _⟩
  exact ne rfl

#print axioms probe_linear128_below_126_work_bits
#print axioms probe_linear128_refutes_price128
#print axioms probe_birthday155_below_saltCRBound
#print axioms probe_example_degenerate_acceptance_and_extraction
#print axioms probe_example_zero_change
#print axioms probe_example_report_self_pair
end V2Model.B3.Together.Referee
