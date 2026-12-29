import nkwallet.join.ClientResumeNK
import SecretExit

noncomputable section
namespace V2.ClientProof.Seeded.NK
open Aeneas Aeneas.Std Coupling Sound.RO Sound.RO.Exchange ProverRefine2
open Coupling.Fourteen.Worker AspisV2Client f5w24_prover
open V2.ClientProof.Dispatch V2.ClientProof.Dispatch.NK
open V2.ClientProof.Interval (Seed Output)
open V2.ClientProof.Seeded (Inputs nonzero stopped stops jointStop wrapC wrapP
  propagate pairStop early)
open Construction (blank array_eq_u8_iff)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.maxSteps 150

variable (H : MultiRho3.Hash) (w : WorkerScratch24)

def remainingNK (op : Coordinator.Next ProverSessionC1) :=
  let submit := send H (Workspace.fresh w) false
  serial (branch op fun x a sa => submit .c1 a sa fun va =>
    branch (ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.finish_c1
      (host H) (fast H) x va) fun y b sb => submit .c2 b sb fun vb =>
    branch (ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC2.finish_c2
      (host H) (fast H) y vb) fun z c sc => submit .folded c sc fun vc =>
    Coordinator.finish (ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionFolded.finish_folded
      (host H) (fast H) z vc))

variable (s : CPublic) (t : CTrace) (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)

def suffixNK (seed : Seed) :=
  ∀ v, s.encode_public_bytes = .ok (.Ok v) → ∀ x, fromClientNK H v seed = .ok x →
    remainingNK H w (ClientHashNK.AspisV2ClientPin8.f5w24_prover.resume (host H) (fast H) s t v x) =
    OpenHashPin8.AspisV2ProverPin8.f5w24_prover.resume (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x

theorem exitNK (input : Result Inputs) (client : Inputs → Coordinator.Next ProverSessionC1)
    (prover : Inputs → Retry5.NK.Trial)
    (h : ∀ x, input = .ok x → remainingNK H w (client x) = prover x) :
    remainingNK H w (Std.bind input client) = Std.bind input prover := by
  cases input with
  | div => simp only [bind_div]; rfl
  | vis e k =>
    cases e
    simp only [bind_vis]
    change Result.vis _ _ = Result.vis _ _
    congr 1
    funext x
    cases x
  | ret x => simp only [bind_ok]; exact h x rfl

theorem attemptNK (master : Digest) (i : Fin 8) (v : Output)
    (enc : s.encode_public_bytes = .ok (.Ok v))
    (h : suffixNK H w s t lo hi (block (MultiRho3.attemptSeed H master i))) :
    serial (stagesNK H (Workspace.fresh w) s t (block (MultiRho3.attemptSeed H master i)) false) =
      Coupling.NK.trial H (statement s) (trace t) master lo hi i := by
  let seed := block (MultiRho3.attemptSeed H master i)
  change remainingNK H w (ClientHashNK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt
    (host H) (fast H) s t seed) = _
  have hblk : Coupling.NK.block = block := rfl
  have hhost : Coupling.NK.host H = host H := rfl
  have hfast : Coupling.NK.fast H = fast H := rfl
  have hpd : ProverRefine2.NK.pureDigest32 (Coupling.NK.block ∘ H) = pureDigest32 (block ∘ H) := rfl
  rw [Coupling.NK.trial, hhost, hfast, hpd, hblk, factorClientNK H s t seed v enc,
    factorProverNK H s t lo hi seed v ((encode s).trans enc), ← samePrefixNK]
  exact exitNK H w _ _ _ (h v enc)

abbrev clientSecretNK :=
  AspisV2ClientPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
abbrev proverSecretNK :=
  AspisV2ProverPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture

theorem eq_clientSecretNK : @clientSecretNK = @V2.ClientProof.Seeded.clientSecret := by
  unfold clientSecretNK V2.ClientProof.Seeded.clientSecret
  unfold AspisV2ClientPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
    AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
  rfl

theorem eq_proverSecretNK : @proverSecretNK = @V2.ClientProof.Seeded.proverSecret := by
  unfold proverSecretNK V2.ClientProof.Seeded.proverSecret
  unfold AspisV2ProverPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
    AspisV2Prover.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
  rfl

theorem failedClientNK (v : Output) (x : Inputs) (bad : ¬nonzero x) :
    ClientHashNK.AspisV2ClientPin8.f5w24_prover.resume (host H) (fast H) s t v x =
      .fail .assertionFailure := by
  obtain ⟨a, b, c, d, e, f⟩ := x
  have h : clientSecretNK b e f = .fail .assertionFailure := by
    rw [eq_clientSecretNK]; exact (V2.ClientProof.Seeded.invalid _ bad).1
  unfold clientSecretNK at h
  delta ClientHashNK.AspisV2ClientPin8.f5w24_prover.resume
  simp only [AspisV2ClientPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    bind_ok]
  apply early h

theorem failedProverNK (v : Output) (x : Inputs) (bad : ¬nonzero x) :
    OpenHashPin8.AspisV2ProverPin8.f5w24_prover.resume (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x =
      .fail .assertionFailure := by
  obtain ⟨a, b, c, d, e, f⟩ := x
  have h : proverSecretNK b e f = .fail .assertionFailure := by
    rw [eq_proverSecretNK]; exact (V2.ClientProof.Seeded.invalid _ bad).2
  unfold proverSecretNK at h
  delta OpenHashPin8.AspisV2ProverPin8.f5w24_prover.resume
  simp only [AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    bind_ok]
  apply early h

def checkedSuffixNK (seed : Seed) :=
  ∀ v, s.encode_public_bytes = .ok (.Ok v) → ∀ x, fromClientNK H v seed = .ok x → nonzero x →
    remainingNK H w (ClientHashNK.AspisV2ClientPin8.f5w24_prover.resume (host H) (fast H) s t v x) =
    OpenHashPin8.AspisV2ProverPin8.f5w24_prover.resume (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x

theorem includeErrorsNK (seed : Seed) (h : checkedSuffixNK H w s t lo hi seed) :
    suffixNK H w s t lo hi seed := by
  intro v enc x run
  by_cases good : nonzero x
  · exact h v enc x run good
  rw [failedClientNK H s t v x good, failedProverNK H s t lo hi v x good]
  rfl

theorem sameExitNK (v : Output) (x : Inputs) (valid : nonzero x) (h : jointStop x) :
    remainingNK H w (ClientHashNK.AspisV2ClientPin8.f5w24_prover.resume (host H) (fast H) s t v x) =
    OpenHashPin8.AspisV2ProverPin8.f5w24_prover.resume (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x := by
  obtain ⟨e, c, p⟩ := h
  have hc : ClientHashNK.AspisV2ClientPin8.f5w24_prover.resume (host H) (fast H) s t v x = stopped e := by
    have bad : clientSecretNK x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = stopped e := by
      rw [eq_clientSecretNK]; exact V2.ClientProof.Seeded.clientStops x valid e c
    obtain ⟨a, b, ctx, r, u, f⟩ := x
    delta ClientHashNK.AspisV2ClientPin8.f5w24_prover.resume
    simp only [AspisV2ClientPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
      bind_ok]
    apply propagate bad
  have hp : OpenHashPin8.AspisV2ProverPin8.f5w24_prover.resume (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x = stopped e := by
    have bad : proverSecretNK x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = stopped e := by
      rw [eq_proverSecretNK]; exact V2.ClientProof.Seeded.proverStops x valid e p
    obtain ⟨a, b, ctx, r, u, f⟩ := x
    delta OpenHashPin8.AspisV2ProverPin8.f5w24_prover.resume
    simp only [AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
      bind_ok]
    apply propagate bad
  rw [hc, hp]
  cases e <;> rfl

def continuingNK (seed : Seed) :=
  ∀ v, s.encode_public_bytes = .ok (.Ok v) → ∀ x, fromClientNK H v seed = .ok x →
    nonzero x → ¬jointStop x →
    remainingNK H w (ClientHashNK.AspisV2ClientPin8.f5w24_prover.resume (host H) (fast H) s t v x) =
    OpenHashPin8.AspisV2ProverPin8.f5w24_prover.resume (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x

theorem checkedNK (seed : Seed) (h : continuingNK H w s t lo hi seed) :
    checkedSuffixNK H w s t lo hi seed := by
  intro v hv x hx valid
  by_cases joint : jointStop x
  · exact sameExitNK H w s t lo hi v x valid joint
  exact h v hv x hx valid joint

#print axioms attemptNK
#print axioms includeErrorsNK
#print axioms checkedNK
end V2.ClientProof.Seeded.NK
