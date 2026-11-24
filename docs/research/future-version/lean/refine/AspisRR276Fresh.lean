import AspisRR274Rational
import AspisRR224Fresh

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round276
open AspisV8R19.SourceDuplexStep AspisV8R19.OracleResampling
open FS FS2 R0C.V3 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open OraclePortStoredExperimentC4 RawRecordedOracleExtractionMassBin
attribute [local instance] Classical.propDecidable

/-- Reuse persists when the produced roots for a fixed run grow. -/
theorem reused_mono (small large : Run → List State) (r : Run)
    (h : ∀ x, x ∈ small r → x ∈ large r) :
    RootSplit.Reused small r → RootSplit.Reused large r := by
  rintro ⟨p, hp, k, hk, hr⟩
  exact ⟨p, hp, k, hk, h _ hr⟩

/-- For a fixed run and coins, adding produced roots cannot create FreshKS. -/
theorem freshKS_mono (small large : Run → List State) (r : Run)
    (c : HonestIdeal.Coins) (h : ∀ x, x ∈ small r → x ∈ large r) :
    RootSplit.FreshKS large r c → RootSplit.FreshKS small r c := by
  rintro ⟨hf, hn⟩
  exact ⟨hf, fun hr => hn (reused_mono small large r h hr)⟩

/-- The same monotonicity holds for the extractor-coin score. -/
theorem freshKS_score_mono (small large : Run → List State) (r : Run)
    (h : ∀ x, x ∈ small r → x ∈ large r) :
    HonestIdeal.coinScore (RootSplit.FreshKS large) r ≤
      HonestIdeal.coinScore (RootSplit.FreshKS small) r := by
  unfold HonestIdeal.coinScore
  apply mean_mono
  intro c
  unfold HonestIdeal.indicator
  split <;> split <;> simp_all [freshKS_mono small large r c h]

#print axioms reused_mono
#print axioms freshKS_mono
#print axioms freshKS_score_mono
end AspisRR.Round276
end
