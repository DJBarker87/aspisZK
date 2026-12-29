#!/usr/bin/env python3
"""Generate ProverLeafNK.lean: bottom-up equality theorems proving that every
unchanged function in AspisV2ProverPin8/Funs.lean reachable from the V2-PIN-8
prover entry points is provably equal to its PIN-7 counterpart in
AspisV2Prover/Funs.lean.

Each proof unfolds only the target definition and rewrites using its direct
unchanged callees (`simp only [...]`), avoiding kernel reduction of large terms.
"""

from pathlib import Path
import re
import sys


DEF_RE = re.compile(
    r"(?m)^(?:@\[[^\]]*\]\s+)*(?:(?:partial |private |noncomputable )?def|abbrev|impl_def)\s+([A-Za-z0-9_.']+)"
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


def norm(s: str) -> str:
    s = re.sub(r"/--.*?-/|/-!.*?-/", "", s, flags=re.S)
    s = re.sub(r"@\[[^\]]*\]", "", s)
    return " ".join(s.split())


def safe_thm_name(name: str) -> str:
    return "eq_" + name.replace(".", "_").replace("'", "_")


def parse_binders(sig_after: str) -> tuple[list[tuple[str, str]], list[tuple[str, list[str]]]]:
    """Parse leading `{...}` implicit binders and `(...)` explicit binder groups."""
    iparams: list[tuple[str, str]] = []
    eparams: list[tuple[str, list[str]]] = []
    pos = 0
    n = len(sig_after)
    while pos < n:
        while pos < n and sig_after[pos].isspace():
            pos += 1
        if pos >= n:
            break
        ch = sig_after[pos]
        if ch == "{":
            depth = 1
            j = pos + 1
            while j < n and depth > 0:
                if sig_after[j] == "{":
                    depth += 1
                elif sig_after[j] == "}":
                    depth -= 1
                j += 1
            inner = " ".join(sig_after[pos + 1 : j - 1].split())
            if ":" in inner:
                vname, vty = inner.split(":", 1)
                iparams.append((vname.strip(), vty.strip()))
            pos = j
        elif ch == "(":
            depth = 1
            j = pos + 1
            while j < n and depth > 0:
                if sig_after[j] == "(":
                    depth += 1
                elif sig_after[j] == ")":
                    depth -= 1
                j += 1
            raw = " ".join(sig_after[pos:j].split())
            inner = raw[1:-1]
            if ":" in inner:
                lhs, rhs = inner.split(":", 1)
                vnames = lhs.strip().split()
                fixed_names = []
                for idx_v, vn in enumerate(vnames):
                    if vn == "_":
                        fixed_names.append(f"_arg_{len(eparams)}_{idx_v}")
                    else:
                        fixed_names.append(vn)
                fixed_raw = f"({' '.join(fixed_names)} : {rhs.strip()})"
                eparams.append((fixed_raw, fixed_names))
            pos = j
        else:
            break
    return iparams, eparams


def main() -> None:
    if len(sys.argv) != 4:
        raise SystemExit(
            "usage: gen_prover_leaf.py <AspisV2Prover/Funs.lean> <AspisV2ProverPin8/Funs.lean> <out.lean>"
        )
    f7 = Path(sys.argv[1]).read_text()
    f8 = Path(sys.argv[2]).read_text()
    out_path = Path(sys.argv[3])

    d7 = parse_defs(f7)
    d8 = parse_defs(f8)

    changed = {
        k
        for k, v in d8.items()
        if k not in d7 or norm(v) != norm(d7[k]) or "partial_fixpoint" in v
    }
    names = set(d8.keys())
    deps = {k: (set(ID_RE.findall(v)) & names) - {k} for k, v in d8.items()}

    roots = [
        "f5w24_prover.prove_f5w24_with_master_seed",
        "f5w24_prover.prove_f5w24_with_ranks",
        "f5w24_prover.prove_f5w24_attempt",
        "f5w24_prover.SharedLoPoints.new",
        "f5w24_prover.derive_balanced_d",
        "f5w24_prover.derive_balanced_h_padding",
        "f5w24_prover.inactive_sum_f",
        "f5w24_prover.sample_f_uniform_row",
        "f5w24_one_tx.build_certificate_and_hints_f5",
        "f5w24_verify.PreparedF5W24.from_proof_with_slices",
        "f5w24_verify.PreparedF5W24.from_proof",
        "f5w24_verify.read_state_f5_with_slices",
        "aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes",
        "aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24",
        "aspis_statement.pool_v1.f5w24_copy.build_copy_helper_f5w24",
        "aspis_statement.pool_v1.f5w24_copy.evaluate_pair_with_selectors_24",
        "aspis_statement.pool_v1.f5w24_terminal.terminal_f5w24",
        "f5w24_rank.ranks_joint_g",
        "f5w24_rank.trace_guard_w24",
    ]
    missing = [r for r in roots if r not in d8]
    if missing:
        raise SystemExit(f"Missing roots in AspisV2ProverPin8/Funs.lean: {missing}")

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

    affected = set(reach & changed)
    stack = list(affected)
    while stack:
        cur = stack.pop()
        for parent in rev.get(cur, ()):
            if parent not in affected:
                affected.add(parent)
                stack.append(parent)

    unchanged = reach - affected

    order: list[str] = []
    vis: set[str] = set()

    def dfs(k: str) -> None:
        if k in vis:
            return
        vis.add(k)
        for nxt in sorted(deps.get(k, ())):
            if nxt in unchanged:
                dfs(nxt)
        order.append(k)

    for k in sorted(unchanged):
        dfs(k)

    binder_info: dict[str, tuple[list[tuple[str, str]], list[tuple[str, list[str]]]]] = {}
    for k in order:
        body = d8[k]
        sig = body.split(":=")[0]
        sig_after = re.sub(
            r"^(?:@\[[^\]]*\]\s+)*(?:(?:partial |private |noncomputable )?def|abbrev|impl_def)\s+[A-Za-z0-9_.']+\s*",
            "",
            sig,
        )
        binder_info[k] = parse_binders(sig_after)

    lines: list[str] = [
        "import AspisV2Prover.Funs",
        "import AspisV2ProverPin8.Funs",
        "",
        "/-!",
        "# Unchanged V2-PIN-8 Prover Leaf Equalities (`ProverLeafNK`)",
        "",
        f"Proves `AspisV2ProverPin8.<f> = AspisV2Prover.<f>` bottom-up for all {len(order)} unchanged",
        f"functions reachable from the V2-PIN-8 prover entry points ({len(affected)} affected defs excluded).",
        "Each proof unfolds only the target definition and rewrites using its direct callees.",
        "-/",
        "",
        "namespace V2.NKWallet.Arith.ProverLeaf",
        "open Aeneas Aeneas.Std AspisV2Prover",
        "set_option autoImplicit false",
        "set_option maxRecDepth 4096",
        "set_option maxHeartbeats 1200000",
        "set_option linter.unusedSimpArgs false",
        "set_option linter.unusedTactic false",
        "",
    ]

    for k in order:
        iparams, eparams = binder_info[k]
        thm = safe_thm_name(k)
        c_deps = sorted(d for d in deps.get(k, ()) if d in unchanged)
        if iparams:
            binders = " ".join(f"{{{n} : {t}}}" for n, t in iparams)
            app_names = []
            for n, _ in iparams:
                app_names.extend(n.split())
            app = " ".join(app_names)
            stmt = f"theorem {thm} {binders} : @AspisV2ProverPin8.{k} {app} = @AspisV2Prover.{k} {app} := by"
        else:
            stmt = f"theorem {thm} : AspisV2ProverPin8.{k} = AspisV2Prover.{k} := by"
        lines.append(stmt)
        if c_deps:
            rew_items = []
            for d in c_deps:
                d_ip, d_ep = binder_info[d]
                if d_ip and d_ep:
                    rew_items.append(safe_thm_name(d) + "_app")
                    d_en = sum(len(vns) for _, vns in d_ep)
                    if d_en > 1:
                        rew_items.append(safe_thm_name(d) + "_app1")
                else:
                    rew_items.append(safe_thm_name(d))
            rew = ", ".join(rew_items)
            lines.append(f"  unfold AspisV2ProverPin8.{k} AspisV2Prover.{k}")
            lines.append(f"  try simp only [{rew}]")
            lines.append("  try rfl")
        else:
            lines.append(f"  unfold AspisV2ProverPin8.{k} AspisV2Prover.{k}")
            lines.append("  rfl")
        if iparams and eparams:
            binders = " ".join(f"{{{n} : {t}}}" for n, t in iparams)
            ebinders = " ".join(raw for raw, _ in eparams)
            app_names = []
            for n, _ in iparams:
                app_names.extend(n.split())
            app = " ".join(app_names)
            e_names = []
            for _, vns in eparams:
                e_names.extend(vns)
            eapp = " ".join(e_names)
            expr = f"(@{thm} {app})"
            for x in e_names:
                expr = f"congrFun ({expr}) {x}"
            lines.append(
                f"private theorem {thm}_app {binders} {ebinders} : "
                f"@AspisV2ProverPin8.{k} {app} {eapp} = @AspisV2Prover.{k} {app} {eapp} := {expr}"
            )
            if len(e_names) > 1:
                raw0, vns0 = eparams[0]
                if len(vns0) == 1:
                    x0 = vns0[0]
                    lines.append(
                        f"private theorem {thm}_app1 {binders} {raw0} : "
                        f"@AspisV2ProverPin8.{k} {app} {x0} = @AspisV2Prover.{k} {app} {x0} := congrFun (@{thm} {app}) {x0}"
                    )
                else:
                    # Multi-name first binder group
                    eapp0 = " ".join(vns0)
                    expr0 = f"(@{thm} {app})"
                    for x in vns0:
                        expr0 = f"congrFun ({expr0}) {x}"
                    lines.append(
                        f"private theorem {thm}_app1 {binders} {raw0} : "
                        f"@AspisV2ProverPin8.{k} {app} {eapp0} = @AspisV2Prover.{k} {app} {eapp0} := {expr0}"
                    )
        lines.append("")

    for k in [
        "f5w24_prover.derive_balanced_d",
        "f5w24_prover.derive_balanced_h_padding",
        "f5w24_prover.inactive_sum_f",
        "f5w24_prover.SharedLoPoints.new",
        "f5w24_prover.sample_f_uniform_row",
        "aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24.encode_public_bytes",
    ]:
        if k in unchanged:
            lines.append(f"#print axioms {safe_thm_name(k)}")

    lines.append("")
    lines.append("end V2.NKWallet.Arith.ProverLeaf")
    out_path.write_text("\n".join(lines) + "\n")
    print(f"Wrote {out_path} ({len(order)} unchanged theorems, {len(affected)} affected defs)")


if __name__ == "__main__":
    main()
