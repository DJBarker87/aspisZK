import Pathwise
import CombinedHistory
import ReachedLaw

noncomputable section
namespace V2.Coupling.CampaignLog
open AspisV2Prover aspis_statement.pool_v1.f5w24_types
open Sound.RO Sound.RO.Exchange ZK3 ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire Cost2 Universal
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

/-- Integer powers give the comparison with 130 + 6/25 bits. -/
theorem bits : (limit * 2^130)^25 * 64 < 1 := by
  have hi : limit * 2^130 ≤ 846/1000 :=
    le_trans (mul_le_mul_of_nonneg_right ZK3.Pin3.campaign.2.1.le (by positivity)) (by norm_num)
  have lo : 0 ≤ limit := le_trans (by norm_num) ZK3.Pin3.campaign.1.le
  have step := pow_le_pow_left₀ (mul_nonneg lo (by positivity)) hi 25
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right step (by norm_num)) (by norm_num)

variable {K I V E Q : Type} [Fintype K] (keys : PMF K)
    (family : K → I → PublicPayment)
    (w : ∀ x j, Online.Witness (statement (family x j)))
    (pub : K → I → PairForestTerminalStatement24) (rows : K → I → Prover7.Rows)
    (lib : Prover11.Pinned11) (other : Retry5.Output → Wire.Result)
    (user : K → Client I V (2^20) (2^96)) (body : Body)
    (execute : (Trace × List I × V) → List E) (queries : E → List Q) (invoke : Q → Settlement.Call)
local notation "experiment" => law coefficient keys family w pub rows lib other user body execute queries invoke

theorem pathComparison
    (valid : ∀ x j, (w x j).2.1.1 = logical (rows x j))
    (path : ∀ x, Pathwise.onSupport coefficient v2EquivF_comp (family x) (w x)
      (inputs (pub x) (rows x)) lib (client user x)) :
    Close ((experiment).map fun y => reveal execute (y.1,y.2.out))
      ((simulated keys family user).map (reveal execute)) limit ∧
    (limit * 2^130)^25 * 64 < 1 := by
  refine ⟨?_,bits⟩
  have h : Close (issued coefficient keys family w pub rows other user)
      (simulated keys family user) limit :=
    Hybrid.Lazy.PrivateDraws.constant _ _ _ fun x =>
      SimSound3.Close.map (Pathwise.privatePath coefficient v2EquivF_comp (family x) (w x)
        (inputs (pub x) (rows x)) lib other (client user x) (path x)
        (fun j => arithmetic v2EquivF_comp (rows x j) (w x j) (valid x j))
        (2^96) (2^20) (2^20) (by omega)) (fun y => (x,y))
  rw [← marginal coefficient keys family w pub rows lib other user body execute queries invoke] at h
  have step := SimSound3.Close.map h (reveal execute)
  rw [PMF.map_comp] at step
  exact step

#print axioms bits
#print axioms pathComparison
end V2.Coupling.CampaignLog
