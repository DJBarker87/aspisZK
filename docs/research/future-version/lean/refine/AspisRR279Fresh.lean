import AspisRR278Produced
import AspisRR276Fresh

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round279
open FS FS2 AspisR1 AspisRR.Round228 AspisRR.Round272 AspisRR.Round278
open AspisV8R19.SourceDuplexStep AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4

/-- For any fixed submission run, the concrete cut's visit roots give an
upper bound on the score obtained with all block visit roots. -/
theorem block_fresh_score_le (bs : List KBlk) (r : Run) :
    HonestIdeal.coinScore (RootSplit.FreshKS (fun _ => blockRoots bs)) r ≤
      HonestIdeal.coinScore (RootSplit.FreshKS (fun _ => blockRoots (cut bs))) r := by
  exact AspisRR.Round276.freshKS_score_mono _ _ r (blockRoots_cut_subset bs)

#print axioms block_fresh_score_le
end AspisRR.Round279
end
