import privd1.Campaign

noncomputable section
namespace V2Model.PrivD1
open D1Route V2.Redirect2 V2.Sound.IOP
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

/-- Count all failing key vectors once, regardless of the number of
zero sentinel limbs in the menu. -/
theorem uniformRefusal {h : ℕ} (μ : PMF (Keys h))
    (uniform : WalletKeysIndependentUniform μ) (G : Keys h → Prop) :
    sentinelAbortMass μ G =
      ((Finset.univ.filter (fun x => ¬ G x)).card : ℝ) /
        ((V2.Sound.p : ℝ) ^ (10*h)) := by
  have card : Fintype.card (Keys h) = V2.Sound.p ^ (10*h) := by
    simp [Keys,Key,Payment.Digest,ZMod.card,pow_mul]
  rw [refusalSum,show μ = _ from uniform, div_eq_mul_inv]
  simp only [V2.ZK.uniformOfFintype_apply,ENNReal.toReal_inv,
    card,Nat.cast_pow]
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : G x <;> simp [hx]

/-- Leave the geometric sum symbolic. Its eight terms correspond
to the prover retry rule, independently of preflight refusal. -/
theorem exact96 :
    D (2^20) (2^96) =
      5704349895550894055478731396709780615451578668594827587873912595673069166739337899199096937007818596247 /
      24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392 +
      491 / 2^140 * pin3RetryGeom := by
  unfold D pin3PrivacyBound privacyBoundOfFree
  generalize pin3RetryGeom = g
  norm_num [internalOfFree,samplingLossOfFree,V2.ZK.Hybrid.Lazy.Secret.cost,
    V2.ZK.Campaign.Seeded.Strict.limit,V2.Sound.RO.radix,V2.Sound.N]
  ring

/-- The precise threshold on δ for a given distance target B when
the simulator always runs. -/
theorem threshold (δ B : ℝ) :
    let E := D (2^20) (2^96)
    δ + (1-δ) * E < B ↔ δ < (B-E)/(1-E) := by
  intro E
  have lt : E < 1 := privacyD1_96.2.2.trans (by norm_num)
  rw [lt_div_iff₀ (sub_pos.mpr lt)]
  constructor <;> intro bound <;> linarith only [bound]

#print axioms uniformRefusal
#print axioms exact96
#print axioms threshold
end V2Model.PrivD1
