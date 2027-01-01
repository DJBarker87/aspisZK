#!/usr/bin/env python3
"""Generate VERCRATE-FULL VerifierLeafNK.lean: bottom-up equality theorems proving that all
unchanged and unconditionally-equivalent functions in AspisV2Pin8/Funs.lean reachable
from `verify_unobserved_with_slices` and `r1_pool_adapter_w24.binding_24` are provably
equal to their PIN-7 counterparts in AspisV2/Funs.lean.

Each proof unfolds only the single definition under consideration and rewrites using
its already-proved immediate callees (`simp only [...]`), avoiding kernel reduction.
"""

from pathlib import Path
import re
import sys

DEF_RE = re.compile(
    r"(?m)^(?:(?:partial |private |noncomputable )?def|abbrev|impl_def)\s+([A-Za-z0-9_.']+)"
)
ID_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*")

# Functions whose VERCRATE-FULL = PIN-7 unconditional equality is already proved in
# CrateFieldBridge, Pin9VerifierArith, or Pin9VerifierLoops.
PREPROVED: dict[str, str] = {
    "aspis_core.field.M31.reduce_u64": "eq_vercrate_M31_reduce_u64",
    "aspis_core.field.M31.mul": "eq_vercrate_M31_mul",
    "aspis_core.field.quintic.Quintic.ZERO": "eq_vercrate_Quintic_ZERO",
    "aspis_core.field.quintic.Quintic.ONE": "eq_vercrate_Quintic_ONE",
    "aspis_core.field.quintic.Quintic.from_le_bytes": "eq_vercrate_Quintic_from_le_bytes",
    "aspis_core.field.quintic.Quintic.to_le_bytes": "eq_vercrate_Quintic_to_le_bytes",
    "aspis_core.field.quintic.ordinary_sample_f": "eq_vercrate_ordinary_sample_f",
    "aspis_core.field.quintic.gamma_sample_f": "eq_vercrate_gamma_sample_f",
    "aspis_core.field.decic.Decic.ZERO": "eq_vercrate_Decic_ZERO",
    "aspis_core.field.decic.Decic.ONE": "eq_vercrate_Decic_ONE",
    "aspis_core.field.decic.Decic.new": "eq_vercrate_Decic_new",
    "aspis_core.field.decic.Decic.from_le_bytes": "eq_vercrate_Decic_from_le_bytes",
    "aspis_core.field.decic.Decic.to_le_bytes": "eq_vercrate_Decic_to_le_bytes",
    "aspis_core.field.decic.ordinary_sample_g": "eq_vercrate_ordinary_sample_g",
    "aspis_core.field.decic.gamma_sample_g": "eq_vercrate_gamma_sample_g",
    "aspis_statement.pool_v1.f5w24_poseidon.external_linear_lazy_24_f": "eq_pin9_external_linear_lazy_24_f",
}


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


def norm(s: str) -> str:
    s = re.sub(r"/--.*?-/|/-!.*?-/", "", s, flags=re.S)
    s = re.sub(r"@\[[^\]]*\]", "", s)
    return " ".join(s.split())


def safe_thm_name(name: str) -> str:
    return "eq_" + name.replace(".", "_").replace("'", "_")


def main() -> None:
    if len(sys.argv) != 4:
        raise SystemExit(
            "usage: gen_verifier_leaf_vercrate.py <AspisV2/Funs.lean> <AspisV2Pin8/Funs.lean> <out.lean>"
        )
    f7 = Path(sys.argv[1]).read_text()
    f8 = Path(sys.argv[2]).read_text()
    out_path = Path(sys.argv[3])

    d7 = parse_defs(f7)
    d8 = parse_defs(f8)

    changed = {k for k, v in d8.items() if k not in d7 or norm(v) != norm(d7[k])}
    names = set(d8.keys())
    deps = {k: (set(ID_RE.findall(v)) & names) - {k} for k, v in d8.items()}

    roots = [
        "aspis_r1_cost_probe.f5w24_one_tx.verify_unobserved_with_slices",
        "r1_pool_adapter_w24.binding_24",
    ]
    reach: set[str] = set()
    stack = list(roots)
    while stack:
        cur = stack.pop()
        if cur in reach:
            continue
        reach.add(cur)
        for nxt in deps.get(cur, ()):
            if nxt not in reach:
                stack.append(nxt)

    rev: dict[str, set[str]] = {k: set() for k in reach}
    for k in reach:
        for nxt in deps.get(k, ()):
            if nxt in reach:
                rev[nxt].add(k)

    # Propagate affectedness from changed defs EXCEPT preproved unconditional ones.
    seeds = (reach & changed) - set(PREPROVED.keys())
    affected = set(seeds)
    stack = list(seeds)
    while stack:
        cur = stack.pop()
        for parent in rev.get(cur, ()):
            if parent not in affected and parent not in PREPROVED:
                affected.add(parent)
                stack.append(parent)

    unchanged = reach - affected

    order: list[str] = []
    vis: set[str] = set()

    def dfs(k: str) -> None:
        if k in vis:
            return
        vis.add(k)
        if k not in PREPROVED:
            for nxt in sorted(deps.get(k, ())):
                if nxt in unchanged:
                    dfs(nxt)
        order.append(k)

    for k in sorted(unchanged):
        dfs(k)

    lines: list[str] = [
        "import AspisV2.Funs",
        "import AspisV2Pin8.Funs",
        "import nkrefine.CrateFieldBridge",
        "import nkrefine.Pin9VerifierArith",
        "import nkrefine.Pin9VerifierLoops",
        "",
        "/-!",
        "# Unchanged and Unconditionally-Equal VERCRATE-FULL Verifier Leaf Equalities (`VerifierLeafNK`)",
        "",
        f"Proves `AspisV2Pin8.<f> = AspisV2.<f>` bottom-up for all {len(order)} unchanged",
        "or unconditionally equivalent VERCRATE-FULL verifier functions reachable from",
        "`verify_unobserved_with_slices` and `r1_pool_adapter_w24.binding_24`.",
        "-/",
        "",
        "namespace V2.NKRefine.VerifierLeaf",
        "open Aeneas Aeneas.Std",
        "open V2.NKRefine.CrateFieldBridge V2.NKRefine.Pin9VerifierArith V2.NKRefine.Pin9VerifierLoops",
        "set_option autoImplicit false",
        "set_option maxRecDepth 4096",
        "set_option maxHeartbeats 400000",
        "set_option linter.unusedSimpArgs false",
        "set_option linter.unusedTactic false",
        "",
    ]

    for k in order:
        thm = safe_thm_name(k)
        if k in PREPROVED:
            lines.append(f"theorem {thm} : AspisV2Pin8.{k} = AspisV2.{k} :=")
            lines.append(f"  {PREPROVED[k]}")
            lines.append("")
            continue

        body = d8[k]
        sig = body.split(":=")[0]
        sig_after = re.sub(
            r"^(?:(?:partial |private |noncomputable )?def|abbrev|impl_def)\s+[A-Za-z0-9_.']+\s*",
            "",
            sig,
        )
        iparams: list[tuple[str, str]] = []
        pos = 0
        while True:
            m_ws = re.match(r"\s*", sig_after[pos:])
            pos += m_ws.end()
            if pos < len(sig_after) and sig_after[pos] == "{":
                end_b = sig_after.find("}", pos)
                if end_b == -1:
                    break
                inner = sig_after[pos + 1 : end_b]
                if ":" in inner:
                    vname, vty = inner.split(":", 1)
                    iparams.append((vname.strip(), vty.strip()))
                pos = end_b + 1
            else:
                break
        c_deps = sorted(d for d in deps.get(k, ()) if d in unchanged)
        if iparams:
            binders = " ".join(f"{{{n} : {t}}}" for n, t in iparams)
            app = " ".join(n for n, _ in iparams)
            stmt = f"theorem {thm} {binders} : @AspisV2Pin8.{k} {app} = @AspisV2.{k} {app} := by"
        else:
            stmt = f"theorem {thm} : AspisV2Pin8.{k} = AspisV2.{k} := by"
        lines.append(stmt)
        if c_deps:
            rew = ", ".join(safe_thm_name(d) for d in c_deps)
            lines.append(f"  unfold AspisV2Pin8.{k} AspisV2.{k}")
            lines.append(f"  try simp only [{rew}]")
            lines.append("  try rfl")
        else:
            lines.append(f"  unfold AspisV2Pin8.{k} AspisV2.{k}")
            lines.append("  rfl")
        lines.append("")

    lines.append("end V2.NKRefine.VerifierLeaf")
    out_path.write_text("\n".join(lines) + "\n")
    print(f"Wrote {out_path} ({len(order)} theorems)")


if __name__ == "__main__":
    main()
