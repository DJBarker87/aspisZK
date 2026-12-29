#!/usr/bin/env python3
"""Generate the PIN-8 continuation & secret-factorization chain:
  1. ClientPrefixNK.lean
  2. ClientResumeNK.lean
  3. ClientAttemptNK.lean  (ClientAttempt + SecretChecks + SecretExit)
  4. ConstructedSecretsNK.lean  (ConstructedSecrets + SecretPair7)
  5. MonoContinuationNK.lean
"""
from pathlib import Path
import re
import sys
from textwrap import dedent, indent


def gen_prefix(cli_funs: Path, prv_funs: Path, out: Path) -> None:
    parts = ["""import nkwallet.join.SessionsNK
import nkwallet.join.ProverParityNK
import nkwallet.join.ClientParityNK
import ClientPrefix

noncomputable section
namespace V2.ClientProof.Seeded.NK
open Aeneas Aeneas.Std Coupling Sound.RO Sound.RO.Exchange ProverRefine2
open V2.ClientProof.Seeded (Inputs)
open V2.NKWallet.ProverParityNK V2.NKWallet.ClientParityNK
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable (H : MultiRho3.Hash)
"""]
    for path, name, base_ns, fn in [
        (cli_funs, "ClientPin8", "Client", "ProverSessionC1.start_attempt"),
        (prv_funs, "ProverPin8", "Prover", "prove_f5w24_attempt"),
    ]:
        source = path.read_text().split("def f5w24_prover." + fn + "\n")[1]
        start = source.index("    let s := alloc.vec.Vec.deref val")
        part = source[start : source.index("    let attempt ←", start)]
        part = part.replace("transport.Variant.S2", f"AspisV2{base_ns}.transport.Variant.S2")
        short = "ClientNK" if "Client" in name else "ProverNK"
        parts.append(f"open AspisV2{name} in\n")
        parts.append(f"def from{short} (val : alloc.vec.Vec U8) (seed : Block) : Result Inputs := do\n")
        if "Client" in name:
            inst = "f5w24_prover.Host.Insts.Aspis_coreDigestDigest32"
            assert part.count(inst) == 5, f"expected 5 occurrences of {inst}, got {part.count(inst)}"
            part = part.replace(inst + ".digest", "digest.digest").replace(inst, "digest")
            parts.append(f"    let digest := ClientHashNK.AspisV2ClientPin8.{inst} (host H) (fast H)\n")
        else:
            parts.append("    let aspis_coredigestDigest32Inst := pureDigest32 (block ∘ H)\n")
            parts.append("    let hash := ()\n")
        parts.append(part)
        parts.append("    Result.ok (a, a1, ctx_bytes, binding, a2, a3)\n\n")

    parts.append("""theorem samePrefixNK (val : alloc.vec.Vec U8) (seed : Block) :
    fromClientNK H val seed = fromProverNK H val seed := by
  simp only [fromClientNK, fromProverNK, lift, bind_ok,
    AspisV2ClientPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    AspisV2ProverPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1]
  with_unfolding_all rfl

#print axioms samePrefixNK
end V2.ClientProof.Seeded.NK
""")
    (out / "ClientPrefixNK.lean").write_text("".join(parts))
    print(f"Wrote {out / 'ClientPrefixNK.lean'}")


def gen_resume(cli_funs: Path, prv_funs: Path, out: Path) -> str:
    parts = ["""import nkwallet.join.ClientPrefixNK
import ClientReady

noncomputable section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.proofs false
set_option pp.maxSteps 150
"""]
    bodies = {}
    for client in [True, False]:
        name = "ClientPin8" if client else "ProverPin8"
        base_ns = "Client" if client else "Prover"
        short = "ClientNK" if client else "ProverNK"
        path = cli_funs if client else prv_funs
        fn = "ProverSessionC1.start_attempt" if client else "prove_f5w24_attempt"
        src = path.read_text().split("def f5w24_prover." + fn + "\n")[1].split("\n\n")[0]
        before = src.split("  (seed :")[0]
        after = src.split("  (seed : Array Std.U8 32#usize)")[1].split("  := do")[0]
        tail = src[src.index("    let attempt ←") : src.rindex("\n  | core.ops.control_flow.ControlFlow.Break")]
        body = (
            f"namespace AspisV2{name}\n"
            f"open AspisV2{base_ns}\n"
            f"def f5w24_prover.resume\n"
            f"{before}  (val : alloc.vec.Vec U8) (inputs : V2.ClientProof.Seeded.Inputs){after}  := do\n"
            f"  let (a, a1, ctx_bytes, binding, a2, a3) := inputs\n"
            f"  let context ← aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1 a a1\n"
            f"{indent(dedent(tail), '  ')}\n"
            f"end AspisV2{name}\n"
        )
        bodies[name] = body
        parts.append("\n" + body)
        abs_fn = "V2.ClientProof.Shared.NK.abstractHashNK" if client else "V2.Coupling.NK.abstractHash"
        parts.append(f"""namespace V2.NKWallet.ResumeGen
open Lean
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let _ ← ({abs_fn} ``AspisV2{name}.f5w24_prover.resume
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {{}}
end V2.NKWallet.ResumeGen
""")
        prefix = ("ClientHashNK." if client else "OpenHashPin8.") + f"AspisV2{name}.f5w24_prover."
        args = "s t" if client else "(pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi ()"
        params = "" if client else "(lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)"
        encoded = "s" if client else "(statement s)"
        enc_fn = (
            "AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes"
            if client
            else "AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes"
        )
        eq_enc = (
            "V2.NKWallet.ClientParityNK.eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes"
            if client
            else "V2.NKWallet.ProverParityNK.eq_aspis_statement_pool_v1_f5w24_types_PairForestTerminalStatement24_encode_public_bytes"
        )
        parts.append(f"""namespace V2.ClientProof.Seeded.NK
open Coupling Sound.RO Sound.RO.Exchange ProverRefine2 AspisV2{base_ns} AspisV2{name}

theorem factor{short} (H : MultiRho3.Hash) (s : CPublic) (t : CTrace)
    {params} (seed : Block) (v : alloc.vec.Vec U8)
    (enc : {encoded}.encode_public_bytes = .ok (.Ok v)) :
    {prefix}{fn} (host H) (fast H) {args} seed =
      Std.bind (from{short} H v seed) ({prefix}resume (host H) (fast H) {args} v) := by
  have enc8 : {enc_fn} {encoded} = .ok (.Ok v) := by
    rw [{eq_enc}]; exact enc
  unfold {prefix}{fn}
  rw [enc8, bind_ok]
  conv =>
    rhs
    simp only [from{short}, lift, bind_ok, Std.bind_assoc]
  delta {prefix}resume
  simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    AspisV2{name}.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    lift, bind_ok, uncurry]
  rfl

#print axioms factor{short}
end V2.ClientProof.Seeded.NK
""")
    txt = "".join(parts)
    (out / "ClientResumeNK.lean").write_text(txt)
    print(f"Wrote {out / 'ClientResumeNK.lean'}")
    return txt


def gen_attempt_and_secrets(out: Path) -> None:
    txt = """import nkwallet.join.ClientResumeNK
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
"""
    (out / "ClientAttemptNK.lean").write_text(txt)
    print(f"Wrote {out / 'ClientAttemptNK.lean'}")


def gen_constructed_and_mono(resume_src: str, out: Path) -> None:
    parts = ["""import nkwallet.join.ClientAttemptNK
import SecretPair7

noncomputable section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.proofs false
set_option pp.maxSteps 150
"""]
    for who in ("ClientPin8", "ProverPin8"):
        short = "ClientNK" if "Client" in who else "ProverNK"
        first = resume_src.index("namespace AspisV2" + who)
        body = resume_src[first : resume_src.index("namespace V2.ClientProof.Seeded.NK", first)]
        body = body[: body.index("  let attempt ←")] + body[body.index("  let nonce_store ←") :]
        body = body.replace("f5w24_prover.resume", "f5w24_prover.withSecrets")
        body = body.replace(
            "Seeded.Inputs) :",
            "Seeded.Inputs)\n  (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) :",
        )
        parts.append("\n" + body)
        client = "Client" in who
        prefix = ("ClientHashNK" if client else "OpenHashPin8") + f".AspisV2{who}.f5w24_prover."
        params = "" if client else "(lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)"
        args = "s t" if client else "(pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi ()"
        sec_t = "V2.ClientProof.Seeded.CSecrets" if client else "V2.ClientProof.Seeded.PSecrets"
        sec_f = "clientSecretNK" if client else "proverSecretNK"
        parts.append(f"""namespace V2.ClientProof.Seeded.NK
open Coupling Sound.RO Sound.RO.Exchange ProverRefine2 AspisV2{"Client" if client else "Prover"} AspisV2{who}

theorem resume{short} (H : MultiRho3.Hash) (s : CPublic) (t : CTrace)
    {params} (v : alloc.vec.Vec U8) (x : V2.ClientProof.Seeded.Inputs) (a : {sec_t})
    (ok : {sec_f} x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok a) :
    {prefix}resume (host H) (fast H) {args} v x =
    {prefix}withSecrets (host H) (fast H) {args} v x a := by
  obtain ⟨d, m, c, b, f, l⟩ := x
  change {sec_f} m f l = .ok a at ok
  unfold {sec_f} at ok
  delta {prefix}resume {prefix}withSecrets
  simp only [AspisV2{who}.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1, bind_ok]
  have takeOk {{A B : Type}} {{z : Result A}} {{a : A}} (e : z = .ok a) (k : A → Result B) :
      Std.bind z k = k a := by rw [e, bind_ok]
  apply takeOk ok

end V2.ClientProof.Seeded.NK
""")

    parts.append("""namespace V2.ClientProof.Seeded.NK
open Coupling Sound.RO Sound.RO.Exchange ProverRefine2 AspisV2Client f5w24_prover
open V2.ClientProof.Seeded (Inputs nonzero jointStop exactSecrets constructedPair7
  CSecrets PSecrets)
variable (H : MultiRho3.Hash) (w : WorkerScratch24)
variable (s : CPublic) (t : CTrace) (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)

def reservedSuffix7NK (seed : Interval.Seed) :=
  ∀ v, s.encode_public_bytes = .ok (.Ok v) → ∀ x, fromClientNK H v seed = .ok x →
    nonzero x → ∀ c p, exactSecrets x c p →
    clientSecretNK x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok c →
    proverSecretNK x.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = .ok p →
    remainingNK H w (ClientHashNK.AspisV2ClientPin8.f5w24_prover.withSecrets (host H) (fast H) s t v x c) =
    OpenHashPin8.AspisV2ProverPin8.f5w24_prover.withSecrets (host H) (fast H)
      (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x p

theorem resumeBoth7NK (seed : Interval.Seed)
    (rest : reservedSuffix7NK H w s t lo hi seed) : continuingNK H w s t lo hi seed := by
  intro v hv x hx ok noStop
  obtain ⟨c, p, hc, hp, exact⟩ := constructedPair7 x ok noStop
  rw [← eq_clientSecretNK] at hc
  rw [← eq_proverSecretNK] at hp
  rw [resumeClientNK H s t v x c hc, resumeProverNK H s t lo hi v x p hp]
  exact rest v hv x hx ok c p exact hc hp

#print axioms resumeBoth7NK
end V2.ClientProof.Seeded.NK
""")
    (out / "ConstructedSecretsNK.lean").write_text("".join(parts))
    print(f"Wrote {out / 'ConstructedSecretsNK.lean'}")

    # MonoContinuationNK.lean
    i1 = resume_src.index("namespace AspisV2ClientPin8")
    i2 = resume_src.index("namespace V2.NKWallet.ResumeGen", i1)
    mbody = resume_src[i1:i2]
    mbody = mbody[: mbody.index("  let attempt ←")] + mbody[mbody.index("  let nonce_store ←") :]
    mbody = mbody.replace("f5w24_prover.resume", "f5w24_prover.withSecretsMono")
    mbody = mbody.replace(
        "  (val : alloc.vec.Vec U8) (inputs : V2.ClientProof.Seeded.Inputs) :",
        """  (shared1024 : f5w24_prover.SharedLoPoints)
  (shared256 : f5w24_prover.SharedLoPoints)
  (val : alloc.vec.Vec U8) (inputs : V2.ClientProof.Seeded.Inputs)
  (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) :""",
    )
    mbody = mbody.replace(
        """  Result (core.result.Result (f5w24_prover.ProverSessionC1 × (alloc.vec.Vec
    Std.U8) × (Array Std.U8 32#usize)) verifier.Error)""",
        """  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (Array Std.Usize
    4#usize)) verifier.Error)""",
    )
    old_ret = """                let c1_packed ←
                  f5w24_prover.serialize_c1_packed base_coeffs1 a6
                ok (core.result.Result.Ok
                  ({
                     «public»,
                     public_bytes := val,
                     c1_salt_seed,
                     c2_salt_seed,
                     folded_salt_seed,
                     noised,
                     base_rows := base_rows1,
                     base_coeffs := base_coeffs1,
                     d_rows := val4,
                     d_coeffs := a6,
                     h1_pad_rows := val5,
                     h2_pad_rows := val6
                   }, c1_packed, c1_salt_seed))"""
    new_ret = """                let r15 ←
                  f5w24_prover.commit_c1_f5
                    f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 () true
                    shared1024 base_coeffs1 a6 c1_salt_seed
                let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r15
                match cf8 with
                | core.ops.control_flow.ControlFlow.Continue val8 =>
                  f5w24_prover.commit_helpers
                    f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 «public»
                    () true shared1024 shared256 c1_salt_seed c2_salt_seed
                    folded_salt_seed val8 base_coeffs1 a6 val noised base_rows1
                    val4 val5 val6
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    ((alloc.vec.Vec Std.U8) × (Array Std.Usize 4#usize))
                    (core.convert.FromSame verifier.Error) residual"""
    assert old_ret in mbody, "old_ret not found in MonoContinuationNK"
    mbody = mbody.replace(old_ret, new_ret, 1)
    mbody = re.sub(
        r"\(f5w24_prover\.ProverSessionC1\s*×\s*\(alloc\.vec\.Vec\s+Std\.U8\)\s*×\s*\(Array\s+Std\.U8\s+32#usize\)\)",
        "((alloc.vec.Vec Std.U8) × (Array Std.Usize 4#usize))",
        mbody,
    )
    assert "ProverSessionC1 ×" not in mbody, "Unreplaced ProverSessionC1 tuple!"

    mono_txt = (
        """import nkwallet.join.ConstructedSecretsNK

noncomputable section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.proofs false
set_option pp.maxSteps 150

"""
        + mbody
        + """
namespace V2.NKWallet.MonoGen
open Lean
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let _ ← (V2.ClientProof.Shared.NK.abstractHashNK ``AspisV2ClientPin8.f5w24_prover.withSecretsMono
      (mkFVar (← mkFreshFVarId)) (mkFVar (← mkFreshFVarId))).run {}
end V2.NKWallet.MonoGen

#print axioms ClientHashNK.AspisV2ClientPin8.f5w24_prover.withSecretsMono
"""
    )
    (out / "MonoContinuationNK.lean").write_text(mono_txt)
    print(f"Wrote {out / 'MonoContinuationNK.lean'}")


def main() -> None:
    if len(sys.argv) != 4:
        raise SystemExit("usage: gen_resume_nk.py <pin8-client-funs> <pin8-prover-funs> <out-dir>")
    cli_funs, prv_funs, out = [Path(a) for a in sys.argv[1:]]
    out.mkdir(parents=True, exist_ok=True)
    gen_prefix(cli_funs, prv_funs, out)
    rsrc = gen_resume(cli_funs, prv_funs, out)
    gen_attempt_and_secrets(out)
    gen_constructed_and_mono(rsrc, out)


if __name__ == "__main__":
    main()
