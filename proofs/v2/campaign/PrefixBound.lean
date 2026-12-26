import MeterTranscript
import MeterTrees

namespace V2.Campaign.Meter
open Aeneas Aeneas.Std AspisV2 V2.Refine V2.Refine.Explicit
open AspisV2.aspis_r1_cost_probe f5w24_format
open ControlFlow
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

set_option maxHeartbeats 1800000

abbrev verifier := Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices

theorem dispatch_eq (d : Handler) : ∀ pub o b s,
    (verifier pub o b s).run d =
      f5w24_one_tx.verify_unobserved_with_slices (dispatch d) pub o b s :=
  dispatch_verify_unobserved_with_slices d

theorem verifierCost : ∀ pub o b s, Cost (verifier pub o b s) 1369 := by
  intros
  unfold verifier
  rw [← exact_verify_unobserved_with_slices]
  unfold Cost Explicit.verify_unobserved_with_slices
  walk
  bill (preparation _ _ _ _ _)
  walk
  bill (finalChecks _ _ _ _ _ _ _ _)
  walk
  bill (authentication _ _ _ _)
  walk

theorem prefix_bound {pub o b s l out} (h : Trail (verifier pub o b s) l out) :
    l.length ≤ 1369 := (verifierCost _ _ _ _ h).1

structure Prefix where
  pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24
  slices : Option f5w24_verify.CanonicalPublicSlices
  proof : Slice U8
  digest : SolanaDigest
  reads : Reads
  outcome : Option (core.result.Result Unit verifier.Error)
  run : Trail (verifier pub slices proof digest) reads outcome

#print axioms dispatch_eq
#print axioms prefix_bound

end
end V2.Campaign.Meter
