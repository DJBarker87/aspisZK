"""Extract both post-constructor continuations from the checked PIN-5 sources."""
from pathlib import Path

src = Path("proof4/src/ClientResume.lean").read_text()
out = Path("proof6/src")
parts = [src[:src.index("namespace AspisV2Client")].replace(
    "import ClientPrefix\nimport ClientReady", "import SecretPair")]
for who in ("Client", "Prover"):
    first = src.index("namespace AspisV2" + who)
    body = src[first:src.index("namespace V2.ClientProof.Seeded", first)]
    body = body[:body.index("  let attempt ←")] + body[body.index("  let nonce_store ←"):]
    body = body.replace("f5w24_prover.resume", "f5w24_prover.withSecrets")
    body = body.replace("Seeded.Inputs) :", """Seeded.Inputs)
  (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) :""")
    parts.append(body)
    client = who == "Client"
    prefix = ("ClientHash" if client else "OpenHash") + ".AspisV2" + who + ".f5w24_prover."
    params = "" if client else "(lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)"
    args = "s t" if client else "(pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi ()"
    parts.append(f"""namespace V2.ClientProof.Seeded
open Coupling Sound.RO Sound.RO.Exchange ProverRefine2 AspisV2{who}

theorem resume{who} (H : MultiRho3.Hash) (s : CPublic) (t : CTrace)
    {params} (v : alloc.vec.Vec U8) (x : Inputs) (a : {who[0]}Secrets)
    (ok : {who.lower()}Secret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok a) :
    {prefix}resume (host H) (fast H) {args} v x =
    {prefix}withSecrets (host H) (fast H) {args} v x a := by
  obtain ⟨d,m,c,b,f,l⟩ := x
  change {who.lower()}Secret m f l = .ok a at ok
  unfold {who.lower()}Secret at ok
  delta {prefix}resume {prefix}withSecrets
  simp only [aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    bind_ok]
  have takeOk {{A B : Type}} {{z : Result A}} {{a : A}} (e : z = .ok a) (k : A → Result B) :
      Std.bind z k = k a := by rw [e,bind_ok]
  apply takeOk ok

end V2.ClientProof.Seeded
""")

parts.append("""namespace V2.ClientProof.Seeded
open Coupling Sound.RO Sound.RO.Exchange ProverRefine2 AspisV2Client f5w24_prover
variable (H : MultiRho3.Hash) (w : WorkerScratch24)
variable (s : CPublic) (t : CTrace) (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)

def reservedSuffix (seed : Interval.Seed) :=
  ∀ v, s.encode_public_bytes = .ok (.Ok v) → ∀ x, fromClient H v seed = .ok x →
    nonzero x → ∀ c p, sameSecrets x c p →
    clientSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok c →
    proverSecret x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok p →
    remaining H w (ClientHash.AspisV2Client.f5w24_prover.withSecrets (host H) (fast H) s t v x c) =
    OpenHash.AspisV2Prover.f5w24_prover.withSecrets (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x p

theorem resumeBoth (std : ZeroizingNewTransparent) (seed : Interval.Seed)
    (rest : reservedSuffix H w s t lo hi seed) : continuing H w s t lo hi seed := by
  intro v hv x hx ok _
  obtain ⟨c,p,hc,hp,same⟩ := constructedPair std x ok
  rw [resumeClient H s t v x c hc,resumeProver H s t lo hi v x p hp]
  exact rest v hv x hx ok c p same hc hp

#print axioms resumeBoth
end V2.ClientProof.Seeded
""")
(out/"ConstructedSecrets.lean").write_text("".join(parts))

