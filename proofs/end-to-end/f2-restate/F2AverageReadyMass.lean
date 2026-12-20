import F2AverageReadyLink
import F2MorningTraceMarginal

/-! Exact disjoint accounting on the original sigma law. The signed
raw discrepancy is for one stopped event on the outer marginal. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Native
open Classical F2Morning F2Keyed HonestCall ManySpend.PublicSampler ManySpend.FiniteLaw
open PTOP.T1AssemblyPivot (indicator)

theorem balance {Ω : Type} (L : HonestCall.Law Ω) (E B M D : Ω → Prop)
    (h : ∀ w, M w → B w) :
    L.mass (fun w => E w ∧ B w) =
      L.mass D - L.mass (fun w => D w ∧ ¬ (E w ∧ M w)) +
      L.mass (fun w => E w ∧ M w ∧ ¬ D w) +
      L.mass (fun w => E w ∧ B w ∧ ¬ M w) := by
  rw [show ∀ a b c d e : ℚ, (a = b - c + d + e) ↔ a+c = b+d+e by
    intros; constructor <;> intro <;> linarith]
  simp only [mass_expectation,← expectation_add]
  apply congrArg (expectation L)
  funext w
  by_cases hm : M w
  · have hb := h w hm
    by_cases hd : D w <;> by_cases he : E w <;> simp [indicator,hm,hb,hd,he]
  · simp [indicator,hm,add_comm]

variable {I : Type} (Phi : HonestCall.Law I) (fill : HonestCall.Law RawFillCell)
    (c : Policy) (n : Nat) (hist : List Receipt) (raw : I → Tape n)

def refused (x : Tape n) := ¬ clean (receipts (controller c) n hist x)

def delta := Phi.mass (fun i => refused c n hist (raw i)) -
  (tapeLaw fill (entropyCampaignHorizon 2 n)).mass (refused c n hist)

theorem delta_bound (err : ℚ)
    (h : ∀ test, (push Phi raw).mass test ≤
      (tapeLaw fill (entropyCampaignHorizon 2 n)).mass test + err) :
    delta Phi fill c n hist raw ≤ err := by
  have hh := h (refused c n hist)
  rw [mass_expectation,expectation_push,← mass_expectation] at hh
  unfold delta
  linarith only [hh]

theorem stopped_bound (s : ℚ) (hs : 0 ≤ s) (h1 : s ≤ 1)
    (step : ∀ prev a, clean prev → c prev = some a → s ≤ a.prob fill)
    (hh : clean hist) :
    1 - (entropyCampaignLaw fill 2 (controller c) n hist).mass clean ≤ 1 - s^n := by
  apply sub_le_sub_left
  apply stopped_clean fill (controller c) s hs h1 _ n hist hh
  intro prev p hp he
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp he
  rw [action_mass]
  exact step prev a hp ha

theorem sigma_refusal {D : I → Type} (L : ∀ i, HonestCall.Law (D i)) :
    (F2Keyed.Law.sigmaD Phi L).mass (fun w => refused c n hist (raw w.1)) =
      1 - (entropyCampaignLaw fill 2 (controller c) n hist).mass clean +
        delta Phi fill c n hist raw := by
  rw [sigmaD_tape_mass Phi L (fun i => refused c n hist (raw i)),delta,
    ← refused_product]
  unfold refused
  ring

#print axioms balance
#print axioms delta_bound
#print axioms stopped_bound
#print axioms sigma_refusal
end AspisE2E.F2Average.Native
