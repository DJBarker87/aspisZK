#!/usr/bin/env python3
"""Generate SELECTION-PQ-CHANGES.tsv and POOL-CONE-PQ-REBUILD.tsv and verify
that NO module of the prover, privacy, redirect, or completeness lanes appears
in the Pool v2-notes rebuild cone.

Does NOT modify build/proofs/selection/SELECTION.tsv.
"""
import collections
import hashlib
import pathlib
import re
import sys

EXT_PREFIXES = {
    "Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq",
    "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Aeneas",
    "Lake",
}

PRIVACY_FROMS = {
    "privacy_many_payments",
    "privacy_one_spend",
    "privacy_quick_model",
    "privacy_companion",
    "v2carry",
}
REDIRECT_FROMS = {
    "redirect_resistance",
    "redirect_assembly",
    "redirect_joint",
    "redirect_joint2",
    "redirect_averaged",
}
COMPLETENESS_FROMS = {
    "sat-s7",
    "sat-store",
    "guard-s7",
    "rust_accepting_example",
    "v1-s7",
    "quick_example",
}


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_imports(path: pathlib.Path) -> list[str]:
    out, depth = [], 0
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        t = line.strip()
        if depth or t.startswith("/-"):
            depth = max(0, depth + t.count("/-") - t.count("-/"))
            continue
        if not t or t.startswith("--") or t in ("module", "prelude"):
            continue
        m = re.match(r"(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(\S+)", t)
        if not m:
            break
        if m.group(1).split(".")[0] not in EXT_PREFIXES:
            out.append(m.group(1))
    return out


def main() -> int:
    repo = pathlib.Path(__file__).resolve().parents[2]
    sel_path = repo / "build/proofs/selection/SELECTION.tsv"
    sel_lines = sel_path.read_text(encoding="utf-8").splitlines()
    sel_rows: dict[str, list[str]] = {}
    for line in sel_lines[1:]:
        if not line.strip():
            continue
        cols = line.split("\t")
        sel_rows[cols[0]] = cols

    ax2_dir = repo / "proofs/extracted/pool-v2-notes/src"
    v2_dir = repo / "proofs/custody/pool-v2-notes/lean"

    overrides: dict[str, tuple[str, pathlib.Path, str]] = {}
    for kind, base in [("pool-emission", ax2_dir), ("carrier-or-audit", v2_dir)]:
        for p in sorted(base.rglob("*.lean")):
            mod = ".".join(p.relative_to(base).with_suffix("").parts)
            overrides[mod] = (kind, p, sha256_file(p))

    # 1. Write build/proofs/selection/SELECTION-PQ-CHANGES.tsv
    changes_out = repo / "build/proofs/selection/SELECTION-PQ-CHANGES.tsv"
    change_rows = []
    for mod in sorted(overrides):
        kind, p, new_sha = overrides[mod]
        new_rel = p.relative_to(repo).as_posix()
        if mod in sel_rows:
            r = sel_rows[mod]
            old_sha = r[4]
            old_rel = r[6]
            rule = r[1]
            status = "path_only_unchanged_bytes" if old_sha == new_sha else "modified"
            change_rows.append(
                [mod, status, kind, rule, old_sha, new_sha, old_rel, new_rel]
            )
        else:
            change_rows.append(
                [mod, "added", kind, "fund-v3", "-", new_sha, "-", new_rel]
            )

    with changes_out.open("w", encoding="utf-8", newline="\n") as f:
        f.write(
            "module\tchange_status\tcategory\trule\told_sha256\tnew_sha256\told_tip_path\tnew_tip_path\n"
        )
        for row in change_rows:
            f.write("\t".join(row) + "\n")

    # 2. Compute exact Pool cone + Lean 4 nested-namespace completion (matching stage_cone.py)
    eff: dict[str, pathlib.Path] = {m: repo / cols[6] for m, cols in sel_rows.items()}
    for m, (_, p, _) in overrides.items():
        eff[m] = p

    deps = {m: parse_imports(p) for m, p in eff.items()}
    rdeps: dict[str, list[str]] = collections.defaultdict(list)
    for m, ds in deps.items():
        for d in ds:
            rdeps[d].append(m)

    pure_cone = {m for m in eff if m.startswith("AspisX2.")} | {
        m for m, (k, _, _) in overrides.items() if k == "carrier-or-audit"
    }
    q = collections.deque(pure_cone)
    while q:
        u = q.popleft()
        for v in rdeps.get(u, ()):
            if v not in pure_cone:
                pure_cone.add(v)
                q.append(v)

    # Verify closure: nothing outside pure_cone imports anything inside pure_cone
    leaks = [
        (m, d)
        for m in eff
        if m not in pure_cone
        for d in deps[m]
        if d in pure_cone
    ]
    assert not leaks, f"Non-cone modules import Pool cone: {leaks[:5]}"

    nested_prefixes = {m.split(".")[0] for m in pure_cone if "." in m}
    pkg_completion = {
        m
        for m in eff
        if "." in m and m.split(".")[0] in nested_prefixes and m not in pure_cone
    }
    staged_cone = pure_cone | pkg_completion

    # Write build/proofs/selection/POOL-CONE-PQ-REBUILD.tsv
    cone_out = repo / "build/proofs/selection/POOL-CONE-PQ-REBUILD.tsv"
    with cone_out.open("w", encoding="utf-8", newline="\n") as f:
        f.write("module\tmembership\trule\tfrom\tsha256\tsource_path\n")
        for m in sorted(staged_cone):
            membership = "pool_cone" if m in pure_cone else "namespace_completion"
            rule = sel_rows[m][1] if m in sel_rows else "fund-v3(new)"
            frm = sel_rows[m][5] if m in sel_rows else "pool-v2-notes"
            p = eff[m]
            f.write(
                "\t".join([m, membership, rule, frm, sha256_file(p), p.relative_to(repo).as_posix()])
                + "\n"
            )

    # 3. Disjointness checks against prover, privacy, redirect, and completeness lanes
    prover_roots = {m for m in eff if m.startswith("ProverAspis.")}
    prover_cone = set(prover_roots)
    q = collections.deque(prover_cone)
    while q:
        u = q.popleft()
        for v in rdeps.get(u, ()):
            if v not in prover_cone:
                prover_cone.add(v)
                q.append(v)

    pinstep_changes = set()
    ps_path = repo / "build/proofs/selection/SELECTION-PINSTEP-CHANGES.tsv"
    if ps_path.exists():
        for line in ps_path.read_text(encoding="utf-8").splitlines()[1:]:
            if line.strip():
                pinstep_changes.add(line.split("\t")[0])

    # Load all sets (i)-(v) from docs/privacy/AFFECTED-MODULES.tsv
    aff_by_set: dict[str, set[str]] = collections.defaultdict(set)
    aff_path = repo / "docs/privacy/AFFECTED-MODULES.tsv"
    if aff_path.exists():
        for line in aff_path.read_text(encoding="utf-8").splitlines()[1:]:
            if line.strip():
                cols = line.split("\t")
                aff_by_set[cols[2]].add(cols[0])

    privacy_sel = {
        m for m, cols in sel_rows.items()
        if cols[1] == "privacy-only" or cols[5] in PRIVACY_FROMS
    }
    redirect_sel = {
        m for m, cols in sel_rows.items() if cols[5] in REDIRECT_FROMS
    }
    completeness_sel = {
        m for m, cols in sel_rows.items() if cols[5] in COMPLETENESS_FROMS
    }

    checks = [
        ("prover (ProverAspis.* reverse cone)", prover_cone),
        ("prover (SELECTION-PINSTEP-CHANGES)", pinstep_changes),
        ("privacy (SELECTION privacy-only + privacy_* + v2carry)", privacy_sel),
        ("redirect (SELECTION redirect_*)", redirect_sel),
        ("completeness (SELECTION sat-s7/guard-s7/rust_accepting_example/v1-s7)", completeness_sel),
    ]
    for set_name, mods in sorted(aff_by_set.items()):
        checks.append((f"pinstep AFFECTED-MODULES {set_name}", mods))

    failed = False
    print(f"SELECTION-PQ-CHANGES rows: {len(change_rows)} "
          f"(modified={sum(1 for r in change_rows if r[1]=='modified')}, "
          f"added={sum(1 for r in change_rows if r[1]=='added')}, "
          f"path_only_unchanged_bytes={sum(1 for r in change_rows if r[1]=='path_only_unchanged_bytes')})")
    print(f"Pool pure transitive cone: {len(pure_cone)} modules")
    print(f"Namespace-completion siblings (contracts.*): {len(pkg_completion)} modules")
    print(f"Total staged/sealed cone (OFFLOADS/codex-pq-pool-v2-20261207-c): {len(staged_cone)} modules")
    print("Disjointness verification (against BOTH pure_cone and staged_cone):")
    for label, mods in checks:
        ov_pure = sorted(pure_cone & mods)
        ov_staged = sorted(staged_cone & mods)
        print(f"  {label:72s} | set={len(mods):5d} | pure∩={len(ov_pure)} | staged∩={len(ov_staged)}")
        if ov_pure or ov_staged:
            failed = True
            print(f"    OVERLAP: pure={ov_pure[:5]} staged={ov_staged[:5]}", file=sys.stderr)

    if failed:
        return 1
    print("VERDICT: DISJOINT_OK (0 overlap with prover, privacy, redirect, or completeness lanes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
