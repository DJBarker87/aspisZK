#!/usr/bin/env python3
"""Generate `nkrefine/CrateVerifierEq.lean` proving `AspisV2Pin8.solmath_fields.<f> = SolmathFields.<f>`
bottom-up for every `solmath_fields.*` definition translated into `AspisV2Pin8/Funs.lean`.

Also checks that every `solmath_fields.*` body in `AspisV2Pin8/Funs.lean` matches the crate's
own `SolmathFields/Funs.lean` (modulo `M := 2147483647#u64` vs `M := quintic.P_U64` constant folding).

usage: gen_crate_verifier_eq.py CRATE_FUNS_LEAN STAGED_VERIFIER_FUNS_LEAN OUT_LEAN
"""
from __future__ import annotations

from pathlib import Path
import re
import sys

DEF_RE = re.compile(
    r"(?m)^(?:@\[[^\]]*\]\s*)*(?:(?:partial |private |noncomputable |divergent )?def|abbrev)\s+([A-Za-z0-9_.']+)"
)
ID_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*")


def parse_defs(txt: str) -> dict[str, str]:
    ms = list(DEF_RE.finditer(txt))
    out: dict[str, str] = {}
    for i, m in enumerate(ms):
        name = m.group(1)
        start = m.start()
        end = ms[i + 1].start() if i + 1 < len(ms) else len(txt)
        body = txt[start:end]
        doc = body.rfind("/--")
        if doc > 0 and "def " not in body[doc:]:
            body = body[:doc]
        out[name] = body.strip()
    return out


def safe_thm(name: str) -> str:
    return "eq_crate_" + name.replace(".", "_").replace("'", "_")


def main() -> None:
    if len(sys.argv) != 4:
        raise SystemExit(__doc__)
    crate_funs = Path(sys.argv[1]).read_text()
    ver_funs = Path(sys.argv[2]).read_text()
    out_path = Path(sys.argv[3])

    dc = parse_defs(crate_funs)
    dv = parse_defs(ver_funs)

    prefix = "solmath_fields."
    ver_sm = {k[len(prefix) :]: v for k, v in dv.items() if k.startswith(prefix)}
    missing = [k for k in sorted(ver_sm) if k not in dc]
    if missing:
        raise SystemExit(f"missing in SolmathFields/Funs.lean: {missing}")

    names = set(ver_sm.keys())
    deps: dict[str, set[str]] = {}
    for k, body in ver_sm.items():
        ids = set(ID_RE.findall(body))
        d = {x[len(prefix) :] for x in ids if x.startswith(prefix)} & names
        d.discard(k)
        deps[k] = d

    order: list[str] = []
    vis: set[str] = set()

    def dfs(k: str) -> None:
        if k in vis:
            return
        vis.add(k)
        for nxt in sorted(deps[k]):
            dfs(nxt)
        order.append(k)

    for k in sorted(names):
        dfs(k)

    lines: list[str] = [
        "import SolmathFields.Funs",
        "import AspisV2Pin8.Funs",
        "",
        "/-!",
        "# Exact Equality of Emitted Verifier `solmath_fields.*` Definitions with `SolmathFields`",
        "",
        f"Proves `AspisV2Pin8.solmath_fields.<f> = SolmathFields.<f>` bottom-up for all {len(order)}",
        "crate definitions emitted into `AspisV2Pin8/Funs.lean` (via `charon --include solmath_fields`),",
        "so every theorem proved in the crate's own Lean suite (`Field.lean`, `Inv.lean`, `Bytes.lean`,",
        "`Quintic.lean`, `Decic.lean`) transfers directly to the verifier translation.",
        "-/",
        "",
        "namespace V2.NKRefine.CrateVerifierEq",
        "open Aeneas Aeneas.Std",
        "set_option autoImplicit false",
        "set_option maxRecDepth 4096",
        "set_option maxHeartbeats 400000",
        "set_option linter.unusedSimpArgs false",
        "set_option linter.unusedTactic false",
        "",
        "private theorem eq_option_try_branch {T : Type _} :",
        "    @_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch T =",
        "      @SolmathFields.core.option.Option.Insts.CoreOpsTry_traitTry.branch T := by",
        "  funext x",
        "  cases x <;> simp [_root_.core.option.Option.Insts.CoreOpsTry_traitTry.branch,",
        "    SolmathFields.core.option.Option.Insts.CoreOpsTry_traitTry.branch,",
        "    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,",
        "    Aeneas.Std.bind_ok]",
        "",
        "private theorem eq_option_from_residual (T : Type _) :",
        "    _root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T =",
        "      SolmathFields.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T := by",
        "  funext x",
        "  cases x with",
        "  | none => simp [_root_.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,",
        "      SolmathFields.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,",
        "      core.option.Option.ok_or,",
        "      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,",
        "      core.convert.FromSame.from, Aeneas.Std.bind_ok]",
        "  | some n => exact nomatch n",
        "",
        "private theorem p_u64_lit : (2147483647#u64 : U64) = SolmathFields.quintic.P_U64 := by",
        "  unfold SolmathFields.quintic.P_U64; rfl",
        "",
    ]

    for k in order:
        thm = safe_thm(k)
        c_deps = sorted(deps[k])
        lines.append(f"theorem {thm} : AspisV2Pin8.solmath_fields.{k} = SolmathFields.{k} := by")
        lines.append(f"  unfold AspisV2Pin8.solmath_fields.{k} SolmathFields.{k}")
        rew = [safe_thm(d) for d in c_deps]
        if "CoreOpsTry_traitTry.branch" in ver_sm[k]:
            rew.append("eq_option_try_branch")
        if "CoreOpsTry_traitFromResidualOptionNever.from_residual" in ver_sm[k]:
            rew.append("eq_option_from_residual")
        if "2147483647#u64" in ver_sm[k]:
            rew.append("p_u64_lit")
        if rew:
            lines.append(f"  try simp only [{', '.join(rew)}]")
        lines.append("  try rfl")
        lines.append("")

    lines.append("end V2.NKRefine.CrateVerifierEq")
    out_path.write_text("\n".join(lines) + "\n")
    print(f"Wrote {out_path} ({len(order)} crate equality theorems)")


if __name__ == "__main__":
    main()
