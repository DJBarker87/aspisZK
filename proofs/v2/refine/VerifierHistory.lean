import Observe48
import RecordedCalls
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe
noncomputable section

theorem verifier_history (H : Bytes → Block) (h : SHA H)
    (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
    (slices : Option f5w24_verify.CanonicalPublicSlices)
    (proof : Slice U8) (s : SolanaDigest) (base : Trace) (known : Consistent H base)
    (r : Result (core.result.Result Unit verifier.Error)) (live : r ≠ .div)
    (run : f5w24_one_tx.verify_unobserved_with_slices sha pub slices proof s = r) :
    let p := Observed.verify_unobserved_with_slices pub slices proof s
    let ks := callsOf p H
    (∃ n, ∀ m ≥ n, (p.view m).read H = some (ks,r)) ∧
    byteRun (onlineUser p base.length) ks.length base (answersFor H ks) = history H ks ++ base := by
  intro p ks
  have eq : p.erase = r := (Observed.back_verify_unobserved_with_slices pub slices proof s).trans run
  have e : p.erase ≠ .div := eq ▸ live
  refine ⟨?_,recorded_calls p H h e base known⟩
  rw [← eq]
  exact stable_calls p H h e

#print axioms verifier_history
end
end V2.Refine
