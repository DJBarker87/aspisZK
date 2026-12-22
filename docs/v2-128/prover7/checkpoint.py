"""Specialise the pinned prefix derivation to the trace projection at beforeHelpers."""
import argparse
import hashlib
from pathlib import Path
from textwrap import dedent, indent

PIN = "4852a568d452a16ca16bdf3c8cdaf24a5bf2b8f6966ad6b8ca8ccd68245abff4"


def source(path):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != PIN:
        raise ValueError("expected the staged PIN-5 AttemptRefine5.lean")
    lines = raw.decode().splitlines(keepends=True)

    def take(i, j):
        return "".join(lines[i-1:j])

    # Reuse the exact prefix equations. The original only describes the case
    # of a successful C1 commitment. Here we invert success of beforeHelpers.
    helpers = [(62, 63), (68, 73), (169, 194), (221, 234), (1576, 1587)]
    args = take(1604, 1640).replace("prove_f5w24_attempt_refines_to_commit_helpers", "checkpoint_state")
    args = args.replace("(trace : Trace24) (hwf : Trace24WF trace)", "(a : Rows)")
    return ("import Recovered7\n" + take(9, 21).replace("namespace V2.ProverRefine3",
            "namespace V2.Prover7\nopen V2.ProverRefine3")
        + "\n".join(take(i, j) for i, j in helpers)
        + "\n" + args + """    ∀ u, beforeHelpers inst «public» (trace a) shared1024 shared256 hash seed =
      Result.ok (core.result.Result.Ok u) →
      TraceStateRefines u.noised.state (Payment.base (masked (clean a) ms)) := by
""" + take(1688, 1746) + """  obtain ⟨noised, hnoised_eq, hnoised_wf, state⟩ :=
    noise_recovered inst hash O hO noise_seed a ms cnt_end hseq
""" + take(1749, 1773) + take(1778, 1798) + """  intro u
  unfold beforeHelpers
""" + indent(dedent(take(1806, 1839)), "  ") + """  cases hc : f5w24_prover.commit_c1_f5 inst hash true shared1024 base_coeffs1 d_coeffs
      (O (V2.ZK.Hybrid.Lazy.Forest.leafDomain ++ octets (value salt_root) ++ ctxBytes ++
        [byte aspis_core.r0.merkle.C1_TAG])) with
  | ret r =>
    cases r with
    | Ok tree =>
      rw [bind_ok,hbr_ok,bind_ok]
      intro h
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      subst u
      exact state
    | Err e =>
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_tc_ok]
      intro h
      change Result.ok (core.result.Result.Err e) = Result.ok (core.result.Result.Ok u) at h
      simp at h
  | div => simp only [bind_div]; intro h; simp at h
  | vis i k => simp only [bind_vis]; intro h; simp at h

#print axioms checkpoint_state
end
end V2.Prover7
""")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("src", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    output = args.src / "Checkpoint7.lean"
    generated = source(args.src / "AttemptRefine5.lean")
    if args.check:
        if generated != output.read_text():
            raise SystemExit("stale Checkpoint7.lean")
    else:
        output.write_text(generated)
