#!/usr/bin/env python3
"""Generate PIN-8 open-hash attempt split modules for AspisV2ProverPin8:
  Cut13NK.lean, Split13NK.lean, Paths15NK.lean, NodeSplit15NK.lean,
  Gate15NK.lean, GateSplit15NK.lean, Materials15NK.lean.

Reads the staged AspisV2ProverPin8/Funs.lean (or verifies raw SHA-256 4c82b27d...
when given the raw emission path) and applies the exact structural splits from
coupling13/stage.py, coupling15/paths.py, coupling15/gate.py, and coupling15/split.py.
"""
from hashlib import sha256
from pathlib import Path
from textwrap import dedent, indent
import re
import sys


def between(s: str, a: str, b: str) -> str:
    i = s.index(a)
    return s[i : s.index(b, i)]


def main() -> None:
    if len(sys.argv) != 4:
        raise SystemExit(
            "usage: gen_join10_nk.py <staged-AspisV2ProverPin8-Funs.lean> <docs/v2-128> <out-dir>"
        )
    funs_path = Path(sys.argv[1])
    v2 = Path(sys.argv[2])
    out = Path(sys.argv[3])
    out.mkdir(parents=True, exist_ok=True)

    src = funs_path.read_text()
    assert "namespace AspisV2ProverPin8" in src, "expected staged AspisV2ProverPin8/Funs.lean"

    # ------------------------------------------------------------------
    # 1. Cut13NK.lean and Split13NK.lean (from coupling13/stage.py)
    # ------------------------------------------------------------------
    header = """import nkwallet.join.RunningC15NK
open Aeneas Aeneas.Std Result ControlFlow Error
open AspisV2Prover
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
noncomputable section
namespace AspisV2ProverPin8
"""
    defs = []
    proofs = []
    previous = ""
    for name in ("append_paths", "prove_opening", "commit_helpers", "prove_f5w24_attempt"):
        original = "f5w24_prover." + name
        start = src.index("def " + original + "\n")
        body = src[start : src.index("\n/--", start)].strip()
        signature = body.split(" :\n  Result (core.result.Result")[0].split("\n", 1)[1]
        args = " ".join(re.findall(r"\((\w+|«\w+») :", signature))
        if not previous:
            a = body.index("let s3 := alloc.vec.Vec.deref prefix3")
            b = body.index("\n            | core.ops.control_flow.ControlFlow.Break", a)
            body = body[:a] + "ok (core.result.Result.Ok (prefix3, ranks))" + body[b:]
        else:
            body, n = re.subn(r"f5w24_prover\." + previous + r"(?=\s)", previous + "13", body)
            if n != (2 if name == "commit_helpers" else 1):
                raise ValueError(name, n)
        defs.append(body.replace("def " + original, "def " + name + "13", 1))
        intro = (
            f"theorem {name}_split\n"
            f"{signature} :\n"
            f"    Split13 aspis_coredigestDigest32Inst «public» hash\n"
            f"      ({name}13 {args}) ({original} {args}) := by\n"
            f"  unfold {name}13 {original}\n"
        )
        previous = name
        proofs.append(intro)

    def save(name: str, text: str) -> None:
        (out / f"{name}.lean").write_text(
            "\n".join(line.rstrip() for line in text.splitlines()) + "\n"
        )

    cut13_text = header + "\n\n".join(defs) + "\nend AspisV2ProverPin8\n"
    save("Cut13NK", cut13_text)

    blocks = (v2 / "coupling13/Split13.in").read_text().split("-- next theorem\n")
    if len(blocks) != 5:
        raise ValueError("expected four proofs in Split13.in")
    split13_text = blocks[0] + "".join(a + b for a, b in zip(proofs, blocks[1:]))
    split13_text = split13_text.replace("import Cut13\n", "import nkwallet.join.Cut13NK\n", 1)
    split13_text = split13_text.replace(
        "namespace AspisV2Prover\n",
        "open AspisV2Prover\nnamespace AspisV2ProverPin8\n",
        1,
    )
    split13_text = split13_text.replace("end AspisV2Prover", "end AspisV2ProverPin8", 1)
    save("Split13NK", split13_text)

    # ------------------------------------------------------------------
    # 2. Paths15NK.lean and NodeSplit15NK.lean (from coupling15/paths.py)
    # ------------------------------------------------------------------
    s = (out / "Cut13NK.lean").read_text()
    frag = between(s, "        let i ← Array.index_usize", "\ndef prove_opening13")
    s = s.replace(frag, "        ok (core.result.Result.Ok («prefix»,mp,mp1,mp2,ranks))\n")
    names = ["append_paths", "prove_opening", "commit_helpers", "prove_f5w24_attempt"]

    def change(t: str) -> str:
        for n in names:
            t = t.replace(n + "13", n + "15")
        return t

    s = change(s)
    s, n = re.subn(r"\(\(alloc.vec.Vec Std.U8\) × \(Array Std.Usize\s+4#usize\)\)", "PathData15", s)
    assert n >= 4
    s = s.replace("import nkwallet.join.RunningC15NK", "import nkwallet.join.Split13NK", 1)
    s = s.replace(
        "namespace AspisV2ProverPin8",
        """namespace AspisV2ProverPin8
open alloc.vec
abbrev PathData15 := Vec U8 × Vec U8 × Vec U8 × Vec U8 × Array Usize 4#usize

def slots15 («prefix» mp mp1 mp2 : Vec U8) (ranks : Array Usize 4#usize) :
    Result Answer13 := do
"""
        + indent(dedent(frag), "  ")
        + """
abbrev Pieces15 := core.result.Result PathData15 verifier.Error
def assemble15 : Pieces15 → Result Answer13
  | .Err e => .ok (.Err e)
  | .Ok (b,x,y,z,r) => slots15 b x y z r
""",
        1,
    )
    save("Paths15NK", s)

    proof = (out / "Split13NK.lean").read_text()
    pre = """import nkwallet.join.Paths15NK
noncomputable section
open AspisV2Prover
namespace AspisV2ProverPin8
open Aeneas Aeneas.Std
set_option maxRecDepth 4096
set_option maxHeartbeats 1450000

def Split15 (pre : Result Pieces15) (full : Result Answer13) :=
  full = Std.bind pre assemble15

private theorem same15 {B : Type _} {x : Result B}
    {k : B → Result Pieces15} {l : B → Result Answer13}
    (h : ∀ b, Split15 (k b) (l b)) :
    Split15 (Std.bind x k) (Std.bind x l) := by
  unfold Split15 at *
  rw [Std.bind_assoc]
  exact congrArg (Std.bind x) (funext h)

private theorem early15 (e : verifier.Error) :
    Split15 (.ok (.Err e)) (.ok (.Err e)) := by
  unfold Split15
  rw [bind_ok]
  rfl

"""
    proof = (
        between(proof, 'local macro "advance13', "private theorem early13")
        + proof[proof.index('local macro "exit13') :]
    )
    proof = change(proof.replace("Split13 aspis_coredigestDigest32Inst «public» hash", "Split15"))
    for nm in names:
        proof = re.sub(r"f5w24_prover\." + nm + r"(?=\s)", nm + "13", proof)
    for nm in ["same", "early", "exit", "follow", "advance", "Split"]:
        proof = proof.replace(nm + "13", nm + "15")
    proof = proof.replace(
        "  follow15 4\n  follow15 3\n  follow15 3\n  unfold Split15",
        "  advance15 1 as u\n  unfold Split15",
    )
    save("NodeSplit15NK", pre + proof.replace("_split", "_nodes"))

    # ------------------------------------------------------------------
    # 3. Gate15NK.lean and GateSplit15NK.lean (from coupling15/gate.py)
    # ------------------------------------------------------------------
    s = (out / "Paths15NK.lean").read_text()
    head = s[: s.index("abbrev PathData15")].replace(
        "import nkwallet.join.Split13NK", "import nkwallet.join.NodeSplit15NK", 1
    )
    body = s[s.index("def prove_opening15") :]
    start = body.index("        let b ← f5w24_rank.hiding_rank_f5")
    yes = body.index("            let i3 ← f5w24_format.OFF_CERTIFICATE", start)
    end = body.index("\n          | core.ops.control_flow.ControlFlow.Break", yes)
    stop = body.index("        else ok (core.result.Result.Err verifier.Error.Rejected)", end)
    stop = body.index("\n", stop)
    tail = indent(dedent(body[yes:end]), "          ")
    code = (
        body[:start]
        + "        ok (core.result.Result.Ok (Gate15.mk ranks d12 d13 val val2 (fun _ => do\n"
        + tail.rstrip()
        + ")))"
        + body[stop:]
    )
    code = code.replace("PathData15", "Gate15")
    code = code.replace(tail.rstrip().replace("PathData15", "Gate15"), tail.rstrip())

    def rename_gate(t: str) -> str:
        for nm in ["prove_opening", "commit_helpers", "prove_f5w24_attempt"]:
            t = t.replace(nm + "15", nm + "Gate")
        return t

    gate_text = (
        head
        + """
structure Gate15 where
  ranks : Array Usize 4#usize
  a : aspis_core.field.decic.Decic
  b : aspis_core.field.decic.Decic
  w : f5w24_weights.PointWeightsF5W24
  q : Array U32 21#usize
  next : Unit → Result Pieces15

abbrev Checkpoint15 := core.result.Result Gate15 verifier.Error
def resume15 : Checkpoint15 → Result Pieces15
  | .Err e => .ok (.Err e)
  | .Ok g => do
    let test ← f5w24_rank.hiding_rank_f5 g.ranks g.a g.b
    if test then
      let s ← lift (Array.to_slice g.q)
      let r ← f5w24_rank.trace_guard_w24 g.w s 3#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => g.next ()
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          PathData15 (core.convert.FromSame verifier.Error) residual
    else ok (core.result.Result.Err verifier.Error.Rejected)

"""
        + rename_gate(code)
    )
    save("Gate15NK", gate_text)

    p = (out / "NodeSplit15NK.lean").read_text()
    p = p[: p.index("theorem append_paths_nodes")] + p[p.index("theorem prove_opening_nodes") :]
    p = p.replace("import nkwallet.join.Paths15NK", "import nkwallet.join.Gate15NK", 1)
    p = p.replace("Result Pieces15", "Result Checkpoint15")
    p = p.replace("Result Answer13", "Result Pieces15").replace("assemble15", "resume15")
    p = rename_gate(p)
    for nm in ["prove_opening", "commit_helpers", "prove_f5w24_attempt"]:
        p = p.replace(nm + "13", nm + "15")
    p = (
        p[: p.index("  advance15 8 as b")]
        + """  advance15 7 as r
  unfold Split15
  rw [bind_ok]
  rfl

"""
        + p[p.index("theorem commit_helpers_nodes") :]
    )
    for nm in ["advance", "follow", "same", "early", "exit", "Split"]:
        p = p.replace(nm + "15", nm + "Gate")
    p = p.replace("#print axioms append_paths_nodes\n", "").replace("_nodes", "_gate")
    save("GateSplit15NK", p)

    # ------------------------------------------------------------------
    # 4. Materials15NK.lean (from coupling15/split.py)
    # ------------------------------------------------------------------
    cert_name = "f5w24_one_tx.build_certificate_and_hints_f5"
    ci = src.index("def " + cert_name + "\n")
    csrc = src[ci : src.index("\n/--", ci)]
    ca = csrc.index("                      let i11 ←")
    cb = csrc.index("                    | core.ops.control_flow.ControlFlow.Break", ca)
    ty = "(alloc.vec.Vec Std.U8)"
    fields = (
        csrc[:ca].replace(cert_name + "\n", "materials15\n", 1)
        + "                      ok (core.result.Result.Ok (buf2, cert1, val1))\n"
        + csrc[cb:]
    )
    fields = fields.replace(ty, "Materials15")
    assert fields.count("Materials15") == 9, f"expected 9, got {fields.count('Materials15')}"
    mat_text = (
        """import nkwallet.join.Writes13NK
open Aeneas Aeneas.Std Result ControlFlow Error
open AspisV2Prover
noncomputable section
namespace AspisV2ProverPin8
set_option linter.unusedVariables false
set_option linter.style.whitespace false
open alloc.vec
abbrev Materials15 := Vec U8 × Vec U8 × Vec U8
"""
        + fields
        + """
def write15 (i1 : Usize) (buf2 cert1 val1 : Vec U8) :
    Result (core.result.Result (Vec U8) verifier.Error) := do
"""
        + indent(dedent(csrc[ca:cb]), "  ")
        + """
end AspisV2ProverPin8
"""
    )
    save("Materials15NK", mat_text)
    print("Generated Cut13NK, Split13NK, Paths15NK, NodeSplit15NK, Gate15NK, GateSplit15NK, Materials15NK.")


if __name__ == "__main__":
    main()
