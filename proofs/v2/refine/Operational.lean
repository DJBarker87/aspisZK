import HostVerifier
import FreshAnswers
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe
noncomputable section

variable (H : Bytes → Block) (spec : SHA H)
  (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (slices : Option f5w24_verify.CanonicalPublicSlices) (proof : Slice U8) (s : SolanaDigest)

local notation "host" => Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices
  pub slices proof s
local notation "plan" => Observed.verify_unobserved_with_slices pub slices proof s

include spec in
theorem verifier_execution (ks : List Bytes) (r : Result (core.result.Result Unit verifier.Error)) :
    (∃ ps, Executes host ps r ∧ ps.map keyBytes = ks) ↔
      f5w24_one_tx.verify_unobserved_with_slices sha pub slices proof s = r ∧
      r ≠ .div ∧ callsOf plan H = ks := by
  rw [operational _ H spec,obs_verify_unobserved_with_slices,
    Observed.back_verify_unobserved_with_slices]

include spec in
theorem execution_replay {ps r} (ev : Executes host ps r)
    (t : Trace) (known : Consistent H t) (keys rest : List Bytes)
    (split : ps.map keyBytes = keys ++ rest)
    (w : Words keys.length) (compatible : freshAnswers H t keys w) :
    byteRun (onlineUser plan t.length) keys.length t w = history H keys ++ t := by
  obtain ⟨run,live,eq⟩ := (verifier_execution H spec pub slices proof s _ r).mp ⟨ps,ev,split⟩
  exact verifier_prefix H spec pub slices proof s (run.symm ▸ live) t known keys rest eq w compatible

#print axioms verifier_execution
#print axioms execution_replay
end
end V2.Refine
