import ExternalResults
import EncodedJobs
noncomputable section
namespace V2.ClientProof.Seeded
open Aeneas Aeneas.Std Coupling Sound.RO Sound.RO.Exchange ProverRefine2
open AspisV2Client f5w24_prover
open V2.ClientProof.Interval (Seed Output)
open Construction (blank array_eq_u8_iff)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.maxSteps 120

def stopped {α : Type} : Option Error → Result α
  | none => .div
  | some e => .fail e

def stops {α : Type} (wrap : Seed → Result α) (x : Inputs) (e : Option Error) :=
  wrap x.2.2.2.2.1 = stopped e ∨
    (∃ a, wrap x.2.2.2.2.1 = .ok a) ∧ wrap x.2.2.2.2.2 = stopped e

theorem propagate {α β : Type} {v : Result α} {e : Option Error} (h : v = stopped e)
    (k : α → Result β) : Std.bind v k = stopped e := by
  rw [h]
  cases e <;> simp only [stopped,bind_fail,bind_div]

theorem pairStop {α β : Type} {wrap : Seed → Result α} {x : Inputs} {e : Option Error}
    (h : stops wrap x e) (k : α → α → Result β) :
    Std.bind (wrap x.2.2.2.2.1) (fun a => Std.bind (wrap x.2.2.2.2.2) (k a)) = stopped e := by
  rcases h with early|⟨⟨a,ha⟩,late⟩
  · exact propagate early _
  rw [ha,bind_ok]
  exact propagate late _

theorem clientStops (x : Inputs) (valid : nonzero x) (e : Option Error) (h : stops wrapC x e) :
    clientSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = stopped e := by
  obtain ⟨n,f,l⟩ := valid
  unfold clientSecret AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
  simp [← show blank = Array.repeat 32#usize 0#u8 from rfl,array_eq_u8_iff,n,f,l,massert]
  exact pairStop (β := AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) h (fun a b => .ok ⟨x.2.1,a,b⟩)

theorem proverStops (x : Inputs) (valid : nonzero x) (e : Option Error) (h : stops wrapP x e) :
    proverSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = stopped e := by
  obtain ⟨n,f,l⟩ := valid
  unfold proverSecret AspisV2Prover.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
  simp [← show blank = Array.repeat 32#usize 0#u8 from rfl,array_eq_u8_iff,n,f,l,massert]
  exact pairStop (β := AspisV2Prover.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) h (fun a b => .ok ⟨x.2.1,a,b⟩)

def jointStop (x : Inputs) := ∃ e, stops wrapC x e ∧ stops wrapP x e

variable (H : MultiRho3.Hash) (w : WorkerScratch24)
variable (s : CPublic) (t : CTrace) (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)

theorem sameExit (v : Output) (x : Inputs) (valid : nonzero x) (h : jointStop x) :
    remaining H w (ClientHash.AspisV2Client.f5w24_prover.resume (host H) (fast H) s t v x) =
    OpenHash.AspisV2Prover.f5w24_prover.resume (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x := by
  obtain ⟨e,c,p⟩ := h
  have hc : ClientHash.AspisV2Client.f5w24_prover.resume (host H) (fast H) s t v x = stopped e := by
    have bad := clientStops x valid e c
    obtain ⟨a,b,ctx,r,u,f⟩ := x
    delta ClientHash.AspisV2Client.f5w24_prover.resume
    simp only [aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,bind_ok]
    apply propagate bad
  have hp : OpenHash.AspisV2Prover.f5w24_prover.resume (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x = stopped e := by
    have bad := proverStops x valid e p
    obtain ⟨a,b,ctx,r,u,f⟩ := x
    delta OpenHash.AspisV2Prover.f5w24_prover.resume
    simp only [AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
      bind_ok]
    apply propagate bad
  rw [hc,hp]
  cases e <;> rfl

def continuing (seed : Seed) :=
  ∀ v, s.encode_public_bytes = .ok (.Ok v) → ∀ x, fromClient H v seed = .ok x →
    nonzero x → ¬jointStop x →
    remaining H w (ClientHash.AspisV2Client.f5w24_prover.resume (host H) (fast H) s t v x) =
    OpenHash.AspisV2Prover.f5w24_prover.resume (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x

theorem checked (seed : Seed) (h : continuing H w s t lo hi seed) :
    checkedSuffix H w s t lo hi seed := by
  intro v hv x hx valid
  by_cases joint : jointStop x
  · exact sameExit H w s t lo hi v x valid joint
  exact h v hv x hx valid joint

theorem separateResults (seed : Seed) (v : Output) (enc : s.encode_public_bytes = .ok (.Ok v))
    (x : Inputs) (run : fromClient H v seed = .ok x) (valid : nonzero x)
    (c : wrapC x.2.2.2.2.1 = .div) (p : wrapP x.2.2.2.2.1 = .fail .assertionFailure) :
    Workspace.readyJobs H w s t seed ∧ ¬continuing H w s t lo hi seed := by
  have bad := (mismatch H w s t lo hi seed v enc x run valid c p).2
  have noStart : ∀ state data salt, ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
      (host H) (fast H) s t seed = .ok (.Ok (state,data,salt)) → False := by
    intro state data salt start
    rw [factorClient H s t seed v enc,run,bind_ok] at start
    have exit := clientExit x valid c
    obtain ⟨a,b,ctx,r,u,f⟩ := x
    delta ClientHash.AspisV2Client.f5w24_prover.resume at start
    simp only [aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,bind_ok] at start
    unfold clientSecret at exit
    simp [exit] at start
  exact ⟨⟨fun _ _ _ h => False.elim (noStart _ _ _ h),fun _ _ _ h => False.elim (noStart _ _ _ h)⟩,
    fun h => bad (includeErrors _ _ _ _ _ _ _ (checked _ _ _ _ _ _ _ h))⟩

#print axioms sameExit
#print axioms separateResults
end V2.ClientProof.Seeded
