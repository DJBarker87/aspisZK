import AspisRR224Fresh

/-! Monotonicity of the existing FreshKS score in its produced-root list. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round277
open AspisRR AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.SourceDuplexStep AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
attribute [local instance] Classical.propDecidable

/-- Enlarging the produced-root list preserves reuse for the same run. -/
theorem reused_mono (small large : Run → List State) (r : Run)
    (hsub : ∀ x, x ∈ small r → x ∈ large r) :
    RootSplit.Reused small r → RootSplit.Reused large r := by
  rintro ⟨p, hp, k, hk, hr⟩
  exact ⟨p, hp, k, hk, hsub _ hr⟩

/-- For a fixed run, adding produced roots can only decrease its FreshKS score. -/
theorem freshKS_score_mono (small large : Run → List State) (r : Run)
    (hsub : ∀ x, x ∈ small r → x ∈ large r) :
    HonestIdeal.coinScore (RootSplit.FreshKS large) r ≤
      HonestIdeal.coinScore (RootSplit.FreshKS small) r := by
  unfold HonestIdeal.coinScore
  apply mean_mono
  intro c
  unfold HonestIdeal.indicator
  by_cases h : RootSplit.FreshKS large r c
  · have hs : RootSplit.FreshKS small r c := ⟨h.1, fun hr => h.2 (reused_mono small large r hsub hr)⟩
    simp only [if_pos h, if_pos hs, le_refl]
  · simp only [if_neg h]
    split <;> norm_num

#print axioms reused_mono
#print axioms freshKS_score_mono
end AspisRR.Round277
end
