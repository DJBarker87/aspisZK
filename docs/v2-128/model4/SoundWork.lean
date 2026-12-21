import model4.Accounting
import model4.Birthday

noncomputable section
namespace V2Model.Work
open V2.Redirect2 V2.Campaign V2.Cost2 V2.Cost2.Security V2.Sound.Geom
open V2.ZK3 V2.ZK3.Hybrid.Lazy V2.SimSound3
open V2.ZK3.Campaign.Seeded.Online.Wire V2.MultiRho3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

def algebra (s : ℕ) : ℝ :=
  (s : ℝ) * ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ)
def coupling (n s : ℕ) : ℝ := 1369 * (n : ℝ) * s / V2.Sound.RO.radix
def error (n Q : ℕ) : ℝ :=
  let s := Q + 1124 * n
  pin3PrivacyBound n Q 0 0 + coupling n s + (algebra s + (birthday s + marked s))

theorem exactError (n r : ℕ) : Live.overhead n r = error n r := by
  unfold Live.overhead oracleCost error coupling algebra
  rw [Live.pin3PrivacyBound_eq, splitJ]
  push_cast
  rfl

theorem increase (n : ℕ) {r Q : ℕ} (le : r ≤ Q) : error n r ≤ error n Q := by
  have hp : pin3PrivacyBound n r 0 0 ≤ pin3PrivacyBound n Q 0 0 := by
    rw [Live.pin3PrivacyBound_eq, Live.pin3PrivacyBound_eq]
    unfold Joint.campaignBound
    refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _))
      (Joint.badBound_mono_r (by omega))
    exact Secret.cost_mono _ _ _ (by unfold V2.ZK3.Campaign.Seeded.Strict.limit; omega)
  have hs : r + 1124*n ≤ Q + 1124*n := by omega
  have hr := Nat.cast_le (α := ℝ) |>.mpr hs
  have hf : (0 : ℚ) ≤ V2.Sound.RO.factor := le_max_of_le_left (le_max_of_le_left zero_le_one)
  have ha : (0 : ℚ) ≤ V2.Sound.readLimit := by
    unfold V2.Sound.readLimit V2.Sound.unit133
    positivity
  have hc : (0 : ℝ) ≤ ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) :=
    Rat.cast_nonneg.mpr (mul_nonneg hf ha)
  unfold error
  refine add_le_add (add_le_add hp ?_) (add_le_add ?_ (add_le_add ?_ ?_))
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)
  · exact mul_le_mul_of_nonneg_right hr hc
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hs)) (by positivity)
  · exact div_le_div_of_nonneg_right (mul_le_mul hr (add_le_add hr le_rfl)
      (by positivity) (by positivity)) (by positivity)

variable {I V : Type} {h m n r k Q : ℕ}
    {d : Schedule h m} {build : Public h m → Live.Plan I V n r k}
    (S : Live.Setting d build) (law : PMF (Keys h))
    (M : Live.RunningModellingPremises d build S.honestData law)
    {runs : PMF ((Keys h × Live.CampaignOut I V) × List (Call k))}
    (A : WorkAccounting S law M Q runs)

private theorem impossible {α : Type} (μ : PMF α) (P : α → Prop)
    (no : ∀ x ∈ μ.support, ¬ P x) : mass μ P = 0 := by
  unfold V2.Campaign.mass V2.ZK.yes
  rw [PMF.map_apply]
  have eq : ∀ x, (if P x then μ x else 0) = 0 := by
    intro x
    by_cases hx : μ x = 0
    · simp [hx]
    · simp [no x hx]
  simp [eq]

include A in
/-- Recovery for the complete batch, without any Poseidon2 game or external
reduction-cost premise. The client can request payments between oracle calls. -/
theorem soundWork :
    mass (run S law M) (Live.badSoundEvent d build S.honestData) ≤ min 1 (error n Q) := by
  let b := fun x => build (publish d x)
  let dist := fun x => runWith traceOrder v2EquivF_comp (b x).family (S.honestData x)
    (record (b x).client [] []) (M.seedLaw x)
  change mass (Live.jointCampaign law dist) _ ≤ _
  rw [Live.mass_jointCampaign_of_iff law dist (Live.badSoundEvent d build S.honestData)
      (fun x v => ¬ Live.explained (b x).family (b x).client (b x).submit (S.honestData x) v)
      (fun _ => Iff.rfl), jointMass_eq_avg M.keysUniform]
  refine le_min ((avg_mono (fun _ => yes_le_one _)).trans_eq (avg_const 1)) ?_
  refine (avg_mono fun x => ?_).trans ((avg_const (Live.overhead n r)).le.trans
    ((exactError n r).le.trans (increase n (A.reads S law M))))
  have priv := runningPrivacy v2EquivF_comp (b x).family (S.honestData x)
    (record (b x).client [] []) (M.seedLaw x) (M.seedEntropy x) r 0 0 (by omega) (M.rustMasked x)
  refine (Live.simulate_of_close (b x).family (b x).client k (dist x) priv _).trans ?_
  apply le_of_eq
  rw [impossible, zero_add]
  rintro sw hs ⟨bad,ok⟩
  exact bad ⟨Live.replayValid _ _ (S.honestData x) (S.honestGeom x) (S.honestExtra x) _,
    sw, hs, rfl, ok⟩

#print axioms exactError
#print axioms increase
#print axioms soundWork
end V2Model.Work
