import AspisRRComposition
import Mathlib.Algebra.BigOperators.Fin

/-! A sufficient full-record erasure condition for coin rejection, and a
counterexample when the sampled pole value remains in the table. -/
set_option autoImplicit false
namespace AspisRR.CoinReject

/-- Full-record laws: b is the common public rejection sublaw; t is the
candidate publication sublaw. All nonpublic rejects have the SAME normalized
full-record law rho, independent of the pole value and coin. p is real pole
mass and z is mass reaching that test. These equations include the table/log,
not just the returned Option. -/
def realWeight {R : Type} (b accepted rho : R → ℚ) (p : ℚ) (r : R) : ℚ :=
  b r + p * rho r + accepted r

def idealWeight {R : Type} (b candidate rho : R → ℚ) (z δ : ℚ) (r : R) : ℚ :=
  b r + δ * z * rho r + (1-δ) * candidate r

/-- The common rejection footprint and conditional pole bound suffice. The
candidate may retain every successful read. Normalization is only needed to
interpret the nonnegative weights as probability laws, not for this inequality.
The density bound is conditional on reaching the nonpublic pole test. -/
theorem erased_reject_density {R : Type} (b accepted candidate rho : R → ℚ)
    (p z δ : ℚ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hp : 0 ≤ p) (hpz : p ≤ δ*z)
    (hb : ∀ r, 0 ≤ b r) (hrho : ∀ r, 0 ≤ rho r)
    (ha : ∀ r, 0 ≤ accepted r) (hac : ∀ r, accepted r ≤ candidate r)
    (r : R) :
    realWeight b accepted rho p r ≤
      poleFactor δ * idealWeight b candidate rho z δ r := by
  have hd : 0 < 1-δ := by linarith
  have hf : 0 < poleFactor δ := inv_pos.mpr hd
  have cancel : poleFactor δ * (1-δ) = 1 := inv_mul_cancel₀ (ne_of_gt hd)
  have reject : p * rho r ≤ δ*z*rho r :=
    mul_le_mul_of_nonneg_right hpz (hrho r)
  have small : (1-δ) * realWeight b accepted rho p r ≤
      idealWeight b candidate rho z δ r := by
    unfold realWeight idealWeight at *
    nlinarith [hb r, ha r, hac r, mul_nonneg hp (hrho r)]
  have h := mul_le_mul_of_nonneg_left small (le_of_lt hf)
  calc
    realWeight b accepted rho p r =
        (poleFactor δ * (1-δ)) * realWeight b accepted rho p r := by rw [cancel, one_mul]
    _ ≤ _ := by simpa only [mul_assoc] using h

/-- Four equiprobable challenge values, one pole, no public rejection. The
rejected full record retains (challenge=0, reply=none). The ideal coin is
independent with probability 1/4. Reads/addresses are identical on both sides;
the table value reveals the pole correlation. -/
theorem retained_challenge_counterexample :
    (1/4 : ℚ) ≤ 1/4 ∧
    ¬ (1/4 : ℚ) ≤ poleFactor (1/4) * (1/16) := by
  norm_num [poleFactor]

/-- Real full-record mass for (challenge value, rejection bit). -/
def realRetained (i : Fin 4) (reject : Bool) : ℚ :=
  if reject = decide (i = 0) then 1/4 else 0

/-- Independent coin with probability 1/4, retaining that same sampled value. -/
def idealRetained (_i : Fin 4) (reject : Bool) : ℚ :=
  if reject then 1/16 else 3/16

theorem retained_laws :
    (∀ i b, 0 ≤ realRetained i b ∧ 0 ≤ idealRetained i b) ∧
    (∑ i, (realRetained i false + realRetained i true)) = 1 ∧
    (∑ i, (idealRetained i false + idealRetained i true)) = 1 ∧
    ¬ realRetained 0 true ≤ poleFactor (1/4) * idealRetained 0 true := by
  constructor
  · intro i b
    simp only [realRetained, idealRetained]
    split <;> cases b <;> norm_num
  · norm_num [realRetained, idealRetained, Fin.sum_univ_succ, poleFactor]

/-- Even an unconditional pole-density bound need not survive a public filter:
public rejection is 3/4, and the remaining quarter is exactly the pole. Real
always rejects; ideal rejects with 3/4+(1/4)(1/4)=13/16. This example concerns
conditional rates, independently of full-record footprint leakage. -/
theorem public_filter_rates :
    (1 : ℚ) > 3/4 + (1/4)*(1/4) := by norm_num

#print axioms erased_reject_density
#print axioms retained_challenge_counterexample
#print axioms retained_laws
#print axioms public_filter_rates
end AspisRR.CoinReject
