import ClientResume
noncomputable section
namespace V2.ClientProof.Seeded
open Aeneas Aeneas.Std Coupling Sound.RO Sound.RO.Exchange ProverRefine2
open Coupling.Fourteen.Worker AspisV2Client f5w24_prover
open V2.ClientProof.Dispatch
open V2.ClientProof.Interval (Seed Output)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

variable (H : MultiRho3.Hash) (w : WorkerScratch24)

def remaining (op : Coordinator.Next ProverSessionC1) :=
  let submit := send H (Workspace.fresh w) false
  serial (branch op fun x a sa => submit .c1 a sa fun va =>
    branch (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.finish_c1
      (host H) (fast H) x va) fun y b sb => submit .c2 b sb fun vb =>
    branch (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC2.finish_c2
      (host H) (fast H) y vb) fun z c sc => submit .folded c sc fun vc =>
    Coordinator.finish (ClientHash.AspisV2Client.f5w24_prover.ProverSessionFolded.finish_folded
      (host H) (fast H) z vc))

variable (s : CPublic) (t : CTrace) (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)

def suffix (seed : Seed) :=
  ∀ v, s.encode_public_bytes = .ok (.Ok v) → ∀ x, fromClient H v seed = .ok x →
    remaining H w (ClientHash.AspisV2Client.f5w24_prover.resume (host H) (fast H) s t v x) =
    OpenHash.AspisV2Prover.f5w24_prover.resume (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x

theorem exit (input : Result Inputs) (client : Inputs → Coordinator.Next ProverSessionC1)
    (prover : Inputs → Retry5.Trial)
    (h : ∀ x, input = .ok x → remaining H w (client x) = prover x) :
    remaining H w (Std.bind input client) = Std.bind input prover := by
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

theorem attempt (master : Digest) (i : Fin 8) (v : Output)
    (enc : s.encode_public_bytes = .ok (.Ok v))
    (h : suffix H w s t lo hi (block (MultiRho3.attemptSeed H master i))) :
    serial (stages H (Workspace.fresh w) s t (block (MultiRho3.attemptSeed H master i)) false) =
      trial H (statement s) (trace t) master lo hi i := by
  let seed := block (MultiRho3.attemptSeed H master i)
  change remaining H w (ClientHash.AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt
    (host H) (fast H) s t seed) = _
  rw [trial,factorClient H s t seed v enc,factorProver H s t lo hi seed v ((encode s).trans enc),
    ← samePrefix]
  exact exit H w _ _ _ (h v enc)

theorem scheduled (master : Digest) (i : Fin 8) (v : Output)
    (enc : s.encode_public_bytes = .ok (.Ok v)) (plan : Plan)
    (new : WorkerScratch24.new = .ok (.Ok w))
    (jobs : Workspace.pending H w s t (block (MultiRho3.attemptSeed H master i)))
    (h : suffix H w s t lo hi (block (MultiRho3.attemptSeed H master i))) :
    run plan (stages H (Workspace.fresh w) s t (block (MultiRho3.attemptSeed H master i)) true) =
      trial H (statement s) (trace t) master lo hi i := by
  have ready := Workspace.ready H w new s t _ jobs
  exact (sequential H _ s t _ plan ((Workspace.preparedIff H w new s t _).mpr ready)).trans
    (attempt H w s t lo hi master i v enc h)

#print axioms scheduled
end V2.ClientProof.Seeded
