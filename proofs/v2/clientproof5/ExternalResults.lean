import SecretChecks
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

open AspisV2Client in
def wrapC (b : Seed) :=
  AspisV2Client.zeroize.Zeroizing.new (AspisV2Client.Array.Insts.ZeroizeZeroize 32#usize
    (AspisV2Client.zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) b

def wrapP (b : Seed) :=
  _root_.zeroize.Zeroizing.new (AspisV2Prover.Array.Insts.ZeroizeZeroize 32#usize
    (AspisV2Prover.zeroize.Zeroize.Blanket AspisV2Prover.U8.Insts.ZeroizeDefaultIsZeroes)) b

theorem clientExit (x : Inputs) (valid : nonzero x) (stop : wrapC x.2.2.2.2.1 = .div) :
    clientSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .div := by
  obtain ⟨n,f,l⟩ := valid
  unfold wrapC at stop
  unfold clientSecret AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
  simp [← show blank = Array.repeat 32#usize 0#u8 from rfl,array_eq_u8_iff,n,f,l,massert,stop]

theorem proverExit (x : Inputs) (valid : nonzero x) (stop : wrapP x.2.2.2.2.1 = .fail .assertionFailure) :
    proverSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .fail .assertionFailure := by
  obtain ⟨n,f,l⟩ := valid
  unfold wrapP at stop
  unfold proverSecret AspisV2Prover.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.deterministic_spend_fixture
  simp [← show blank = Array.repeat 32#usize 0#u8 from rfl,array_eq_u8_iff,n,f,l,massert,stop]

variable (H : MultiRho3.Hash) (w : WorkerScratch24)
variable (s : CPublic) (t : CTrace) (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)

theorem diverged {α β : Type} {x : Result α} (h : x = .div)
    (k : α → Result β) : Std.bind x k = .div := by rw [h,bind_div]

theorem mismatch (seed : Seed) (v : Output) (enc : s.encode_public_bytes = .ok (.Ok v))
    (x : Inputs) (run : fromClient H v seed = .ok x) (valid : nonzero x)
    (c : wrapC x.2.2.2.2.1 = .div) (p : wrapP x.2.2.2.2.1 = .fail .assertionFailure) :
    Workspace.tasks H w s t seed ∧ ¬suffix H w s t lo hi seed := by
  have hc : ClientHash.AspisV2Client.f5w24_prover.resume (host H) (fast H) s t v x = .div := by
    have bad := clientExit x valid c
    obtain ⟨a,b,ctx,r,e,f⟩ := x
    delta ClientHash.AspisV2Client.f5w24_prover.resume
    simp only [aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,bind_ok]
    apply diverged bad
  have hp : OpenHash.AspisV2Prover.f5w24_prover.resume (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x = .fail .assertionFailure := by
    have bad := proverExit x valid p
    obtain ⟨a,b,ctx,r,e,f⟩ := x
    delta OpenHash.AspisV2Prover.f5w24_prover.resume
    simp only [AspisV2Prover.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
      bind_ok]
    apply early bad
  constructor
  · intro state data salt start
    rw [factorClient H s t seed v enc,run,bind_ok,hc] at start
    simp at start
  intro h
  have eq := h v enc x run
  rw [hc,hp] at eq
  change Result.div = Result.fail _ at eq
  simp [Result.fail] at eq

#print axioms mismatch
end V2.ClientProof.Seeded
