import Tape
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe
noncomputable section

variable (pub : aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24)
  (slices : Option f5w24_verify.CanonicalPublicSlices) (b : Slice U8) (s : SolanaDigest)

local notation "plan" => Observed.verify_unobserved_with_slices pub slices b s
local notation "program" => Code.aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices pub slices b s
local notation "verifyWith" => fun d => f5w24_one_tx.verify_unobserved_with_slices (dispatch d) pub slices b s

theorem verifier_answers (H : Bytes → Block) (finite : verifyWith (oracle H) ≠ .div) :
    Sees plan H (callsOf plan H) (verifyWith (oracle H)) ∧
    ∀ t : Trap, verifyWith (marked H t) =
      firstFailure t (callsOf plan H) (verifyWith (oracle H)) := by
  have run := visit program H
  rw [dispatch_verify_unobserved_with_slices] at run
  obtain ⟨ks,ev⟩ := run finite
  have equal := ev.calls
  rw [obs_verify_unobserved_with_slices] at equal
  rw [equal]
  constructor
  · rw [← obs_verify_unobserved_with_slices]
    exact ev.read
  intro t
  simpa only [dispatch_verify_unobserved_with_slices] using ev.intercept t

/-- Keep all n words, including words consumed on hits. If the verifier
finishes early, discard only the later calls of the padded online user. -/
theorem verifier_tape (base : Trace) (n : ℕ) (w : Words n) :
    let log := byteRun (onlineUser plan base.length) n base w
    let H := completion log
    let ks := callsOf plan H
    verifyWith (oracle H) ≠ .div →
      log.drop (n - ks.length) = history H (ks.take n) ++ base ∧
      ∀ t : Trap, verifyWith (marked H t) = firstFailure t ks (verifyWith (oracle H)) := by
  intro log H ks finite
  obtain ⟨seen,test⟩ := verifier_answers pub slices b s H finite
  exact ⟨seen.prefix base [] ks rfl n w (completion_consistent log),test⟩

#print axioms verifier_answers
#print axioms verifier_tape
end
end V2.Refine
