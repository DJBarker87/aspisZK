import P12.Certificates
import P12.Report

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open PMF Honest Hybrid Hybrid.Lazy Sound.RO Sound.IOP
open Forest.Derivation.Extended
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
variable (e : Fin orderF ≃ Sound.F) {a : Input} (w : Witness a) (u : Schedule.Rest)
local notation "node" => Trial.Domain.node
local notation "d" => Trial.model e node
local notation "μ" => uniformOfFintype Trial.Pool
local notation "g" => StrictRank.check e node

/-- Count a seed or private sampler failure as a failure to publish. -/
def aborted :=
  (uniformOfFintype Observer.Bundle).bind fun t =>
    PMF.pure (Checked.observe e node (Payment.relation a.statement w.1)
      (Trial.payment a.statement e node w.1 (w.2.2.1 u)) w.2.1
      (fun _ _ _ _ => false) (fun _ _ => true) (fun _ => true) 8 t [])

theorem retryCeiling (bound : chance μ (fun i => g i ≠ .inr (some i)) ≤ 897443/10000000) :
    yes (retry μ g noPublication 8 []) ≤ (897443/10000000)^8 + ((8:ℕ):ℝ)*(1/2^70) := by
  have r : rejectRate μ g ≤ chance μ (fun i => g i ≠ .inr (some i)) := by
    unfold rejectRate chance avg
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs <;> first | norm_num; done | skip
    rename_i yes no
    rw [not_ne_iff.mp no] at yes
    exact False.elim (Bool.false_ne_true yes)
  have s : chance μ (fun i => g i = .inr none) ≤ (Rate.scan : ℝ) := by
    have early (i : Trial.Pool) (h : g i = .inr none) : (d i).scan = none := by
      simp only [StrictRank.check] at h
      split_ifs at h <;> first | assumption | cases h
    apply le_trans _ (Trial.scan e d)
    unfold chance avg
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs <;> first | norm_num; done | exact absurd (early _ (by assumption)) (by assumption)
  have tiny : (Rate.scan : ℝ) ≤ 1 / 2^70 := by
    unfold Rate.scan
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  exact allErrors μ g 8 [] (by norm_num) (by norm_num)
    (by positivity) (r.trans bound) (s.trans tiny)

theorem liveness : yes (aborted e w u) < 4208/10^12 := by
  have b := StrictRank.stopped a.statement e node w.1 (w.2.2.1 u) w.2.1
    (fun _ _ _ _ => PMF.pure false) (fun _ _ => PMF.pure true) (fun _ => PMF.pure true)
  have h := b (fun z => PMF.pure z)
  have same : simulated (publicData d) (fun _ _ _ _ => PMF.pure false)
      (fun _ _ => PMF.pure true) = (noPublication : List Reason → Option (Option Trial.Pool) → PMF Bool) := by
    funext rs t
    rcases t with _|(_|j)
    · rfl
    · rfl
    · simp only [simulated,terminal,simTape]; unfold dummy; simp only [bind_const,noPublication]; rfl
  rw [same,PMF.bind_pure,PMF.bind_pure] at h
  unfold aborted
  rw [Checked.observation]
  have e₀ := (le_abs_self _).trans h
  have tiny : samplingCost < (1:ℝ)/2^200 := by
    change Strict.loss < _
    rw [Strict.floorValue]
    norm_num
  have refined :
      yes (retry μ g noPublication 8 []) ≤ (897443/10000000)^8 + ((8:ℕ):ℝ)*(1/2^70) := by
    have z := (Honest.Trial.Four.failure e Packed.Eval.tests).trans_lt
      (by have h := (Rat.cast_lt (K := ℝ)).mpr Honest.Trial.Four.upper; push_cast at h; exact h : (Honest.Trial.Four.cost : ℝ) < 897443/10000000)
    exact retryCeiling e z.le
  exact (sub_le_iff_le_add.mp e₀).trans_lt ((add_lt_add_of_lt_of_le tiny refined).trans (by norm_num))

#print axioms liveness
end V2.ZK.Campaign.Seeded.Online
