import ClientAttempt
import ClientTasks
import WriterBridge
noncomputable section
namespace V2.ClientProof.Seeded
open Aeneas Aeneas.Std Coupling Sound.RO Sound.RO.Exchange ProverRefine2
open AspisV2Client f5w24_prover
open V2.ClientProof.Interval (Seed Output)
open Construction (blank array_eq_u8_iff)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 150

def nonzero (x : Inputs) :=
  x.2.1 ≠ blank ∧ x.2.2.2.2.1 ≠ blank ∧ x.2.2.2.2.2 ≠ blank

abbrev clientSecret :=
  AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
abbrev proverSecret :=
  AspisV2Prover.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture

theorem invalid (x : Inputs) (bad : ¬nonzero x) :
    clientSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .fail .assertionFailure ∧
    proverSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .fail .assertionFailure := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  change ¬(b ≠ blank ∧ e ≠ blank ∧ f ≠ blank) at bad
  unfold clientSecret proverSecret
  unfold AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
    AspisV2Prover.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
  simp only [← show blank = Array.repeat 32#usize 0#u8 from rfl,array_eq_u8_iff,bind_ok,massert]
  by_cases hb : b = blank
  · simp [hb]
  by_cases he : e = blank
  · simp [hb,he]
  have hf : f = blank := by by_contra ne; exact bad ⟨hb,he,ne⟩
  simp [hb,he,hf]

variable (H : MultiRho3.Hash) (w : WorkerScratch24)
variable (s : CPublic) (t : CTrace) (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)

theorem early {α β : Type} {x : Result α} (h : x = .fail .assertionFailure)
    (k : α → Result β) : Std.bind x k = .fail .assertionFailure := by
  rw [h,bind_fail]

theorem failedClient (v : Output) (x : Inputs) (bad : ¬nonzero x) :
    ClientHash.AspisV2Client.f5w24_prover.resume (host H) (fast H) s t v x =
      .fail .assertionFailure := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  have h : clientSecret b e f = .fail .assertionFailure := (invalid _ bad).1
  unfold clientSecret at h
  delta ClientHash.AspisV2Client.f5w24_prover.resume
  simp only [aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    bind_ok]
  apply early h

theorem failedProver (v : Output) (x : Inputs) (bad : ¬nonzero x) :
    OpenHash.AspisV2Prover.f5w24_prover.resume (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x =
      .fail .assertionFailure := by
  obtain ⟨a,b,c,d,e,f⟩ := x
  have h : proverSecret b e f = .fail .assertionFailure := (invalid _ bad).2
  unfold proverSecret at h
  delta OpenHash.AspisV2Prover.f5w24_prover.resume
  simp only [AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    bind_ok]
  apply early h

def checkedSuffix (seed : Seed) :=
  ∀ v, s.encode_public_bytes = .ok (.Ok v) → ∀ x, fromClient H v seed = .ok x → nonzero x →
    remaining H w (ClientHash.AspisV2Client.f5w24_prover.resume (host H) (fast H) s t v x) =
    OpenHash.AspisV2Prover.f5w24_prover.resume (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x

theorem includeErrors (seed : Seed) (h : checkedSuffix H w s t lo hi seed) :
    suffix H w s t lo hi seed := by
  intro v enc x run
  by_cases good : nonzero x
  · exact h v enc x run good
  rw [failedClient H s t v x good,failedProver H s t lo hi v x good]
  rfl

#print axioms invalid
#print axioms includeErrors
end V2.ClientProof.Seeded
