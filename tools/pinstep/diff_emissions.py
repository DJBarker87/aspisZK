#!/usr/bin/env python3
"""Compare BEFORE (pinned 2f3cf56c78a) and AFTER (pin-step) ProverAspis emissions
for both client-default and client-quick, producing:
  - CHANGED-DECLS.tsv
  - EXTERNALS-BEFORE-AFTER.tsv

Usage:
  python3 tools/pinstep/diff_emissions.py \
    --before-default <dir> --after-default <dir> \
    --before-quick <dir> --after-quick <dir> \
    --out-dir <out_dir>
"""
from pathlib import Path
import argparse, csv, re, sys

DECL_START_RE = re.compile(
    r"^(?:(?:partial|noncomputable|private|protected)\s+)*"
    r"(def|impl_def|axiom|structure|inductive|abbrev)\s+([^\s:(]+)"
)
ATTR_OR_DOC_RE = re.compile(r"^(?:/--|@\[|\s*Source:|\s*Name pattern:|\s*Visibility:|\s*-\/)")

# Map changed/removed/added declaration names to the pin-step row(s) that caused them.
ROW_CAUSE_RULES = [
    (r"pair_forest_copy_builder\.node_kind$", "B-2"),
    (r"pair_forest_copy_builder\.zero_kind$", "B-2"),
    (r"pair_forest_copy_builder\.late_row$", "E-3"),
    (r"pair_forest_trace\.validate_forest_poseidon_rows", "E-3"),
    (r"pair_forest_copy_builder\.digest$", "A-1 (host-only)"),
    (r"pair_forest_trace\.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1$", "A-6, A-5"),
    (r"pair_forest_trace\.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1\.closure", "A-6"),
    (r"pair_forest_trace\.compile_pool_v1_pair_forest_withdrawal_merged_c1_v1$", "A-7, A-5"),
    (r"pair_forest_trace\.compile_pool_v1_pair_forest_withdrawal_merged_c1_v1\.closure", "A-7"),
    (r"host_semantic\.as_rows$", "A-14"),
    (r"host_semantic\.column_extras_loop", "A-14"),
    (r"host_semantic\.endpoint_values_loop", "A-14"),
    (r"host_semantic\.build_with_helper_mode$", "A-14, B-10"),
    (r"prover\.prove_masked_with_attempt$", "B-8"),
    (r"prover\.prove_masked_with_attempt\.closure_2", "B-8"),
    (r"prover\.publish_compact$", "B-11"),
    (r"pair_forest_hiding\.build_pool_v1_pair_forest_copy_row_schedule_v1$", "Alloc-1"),
    (r"pair_forest_hiding\.build_pool_v1_pair_forest_copy_row_schedule_v1\.closure", "Alloc-1"),
    # Removed externals
    (r"^core\.ops\.range\.RangeInclusive\.contains$", "B-2"),
    (r"^core\.ops\.range\.Range\.contains$", "E-3"),
    (r"^core\.option\.Option\.and_then$", "A-6, A-7"),
    (r"^alloc\.vec\.Vec\.as_slice$", "A-14"),
    (r"^Array\.Insts\.CoreConvertTryFromVecVec\.try_from$", "B-8"),
    (r"^core\.option\.Option\.as_ref$", "B-11"),
    (r"^alloc\.vec\.Vec\.reserve$", "Alloc-1 (A-2)"),
]


def classify_row_cause(decl_name: str) -> str:
    for pat, cause in ROW_CAUSE_RULES:
        if re.search(pat, decl_name):
            return cause
    return "UNMAPPED"


def parse_lean_decls(path: Path) -> dict[str, dict]:
    """Parse top-level declarations in an Aeneas-generated Lean file.
    Returns {decl_name: {'kind': str, 'sig': str, 'body': str, 'full': str}}.
    """
    lines = path.read_text().splitlines()
    # Collect declaration start indices (ignoring doc comments and attributes above them).
    # In Aeneas output, each top-level declaration is preceded by a `/-- ... -/` block
    # (or starts directly with `def`/`axiom`/`structure`/`inductive`/`abbrev`/`mutual`).
    starts = []
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        m = DECL_START_RE.match(line)
        if m:
            starts.append((i, m.group(1), m.group(2)))
        elif line.startswith("def\n") or line.strip() == "def" or line.strip() == "axiom":
            # Multi-line `def\n  name` emitted by Aeneas!
            kw = line.strip()
            if i + 1 < n:
                name_tok = lines[i + 1].strip().split()[0]
                starts.append((i, kw, name_tok))
        elif re.match(r"^(?:private|protected|noncomputable|partial)\s+(?:def|axiom)\s*$", line.strip()):
            kw = line.strip().split()[-1]
            if i + 1 < n:
                name_tok = lines[i + 1].strip().split()[0]
                starts.append((i, kw, name_tok))
        i += 1

    decls = {}
    for idx, (start_line, kw, name) in enumerate(starts):
        end_line = starts[idx + 1][0] if idx + 1 < len(starts) else n
        # Trim trailing comments, attributes, `end ...`, `mutual`, `end`, blank lines belonging to next decl
        chunk = lines[start_line:end_line]
        # Cut at the first `/--` or `@[` that starts the next declaration block
        cut = len(chunk)
        for j in range(1, len(chunk)):
            lj = chunk[j]
            if lj.startswith("/--") or lj.startswith("@[") or lj.startswith("mutual") or lj.startswith("end ProverAspis"):
                cut = j
                break
        body_lines = chunk[:cut]
        # Strip trailing blank lines and `end` (from mutual block)
        while body_lines and (not body_lines[-1].strip() or body_lines[-1].strip() == "end"):
            body_lines.pop()
        # Strip inline Source: lines if any
        clean_lines = [l for l in body_lines if not re.match(r"^\s*Source:", l)]
        text = "\n".join(clean_lines)
        # Split signature vs body on `:=` (for def/abbrev) or `where` (for structure/inductive)
        if kw in ("def", "abbrev"):
            parts = text.split(":=", 1)
            sig = parts[0].strip()
            body = parts[1].strip() if len(parts) > 1 else ""
        elif kw in ("structure", "inductive"):
            parts = re.split(r"\bwhere\b", text, maxsplit=1)
            sig = parts[0].strip()
            body = parts[1].strip() if len(parts) > 1 else ""
        else:
            sig = text.strip()
            body = ""
        # Normalize whitespace slightly? No, exact Aeneas formatting is deterministic; compare exact strings.
        if name in decls:
            raise ValueError(f"Duplicate declaration {name} in {path}")
        decls[name] = {"kind": kw, "sig": sig, "body": body, "full": text}
    return decls


def diff_module(before_file: Path, after_file: Path, package: str, env: str):
    b = parse_lean_decls(before_file)
    a = parse_lean_decls(after_file)
    rows = []
    for name in sorted(set(b) | set(a)):
        if name not in a:
            rows.append((package, env, name, "removed", classify_row_cause(name)))
        elif name not in b:
            rows.append((package, env, name, "added", classify_row_cause(name)))
        else:
            if b[name]["full"] != a[name]["full"]:
                if b[name]["sig"] != a[name]["sig"]:
                    kind = "signature changed"
                else:
                    kind = "body changed"
                rows.append((package, env, name, kind, classify_row_cause(name)))
    return b, a, rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--before-default", required=True)
    ap.add_argument("--after-default", required=True)
    ap.add_argument("--before-quick", required=True)
    ap.add_argument("--after-quick", required=True)
    ap.add_argument("--out-dir", required=True)
    args = ap.parse_args()

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    changed_rows = []
    external_rows = []

    envs = [
        ("client-default", Path(args.before_default), Path(args.after_default)),
        ("client-quick", Path(args.before_quick), Path(args.after_quick)),
    ]

    for env, bdir, adir in envs:
        for mod in ("Types", "Funs", "TypesExternal", "FunsExternal"):
            bf = bdir / f"{mod}.lean"
            af = adir / f"{mod}.lean"
            b_decls, a_decls, rows = diff_module(bf, af, f"ProverAspis.{mod}", env)
            changed_rows.extend(rows)
            if mod in ("FunsExternal", "TypesExternal"):
                for name in sorted(set(b_decls) | set(a_decls)):
                    in_b = "yes" if name in b_decls else "no"
                    in_a = "yes" if name in a_decls else "no"
                    if in_b == "yes" and in_a == "no":
                        status = "removed"
                        cause = classify_row_cause(name)
                    elif in_b == "no" and in_a == "yes":
                        status = "added"
                        cause = classify_row_cause(name)
                    elif b_decls[name]["full"] != a_decls[name]["full"]:
                        status = "changed"
                        cause = classify_row_cause(name)
                    else:
                        status = "kept"
                        cause = "-"
                    external_rows.append((f"ProverAspis.{mod}", env, name, in_b, in_a, status, cause))

    cd_path = out_dir / "CHANGED-DECLS.tsv"
    with cd_path.open("w", newline="") as f:
        w = csv.writer(f, delimiter="\t")
        w.writerow(["package", "environment", "declaration", "kind", "row_cause"])
        for r in changed_rows:
            w.writerow(r)

    ext_path = out_dir / "EXTERNALS-BEFORE-AFTER.tsv"
    with ext_path.open("w", newline="") as f:
        w = csv.writer(f, delimiter="\t")
        w.writerow(["package", "environment", "declaration", "before", "after", "status", "row_cause"])
        for r in external_rows:
            w.writerow(r)

    # Print summary
    for env, _, _ in envs:
        er = [r for r in changed_rows if r[1] == env]
        by_kind = {}
        for r in er:
            by_kind[r[3]] = by_kind.get(r[3], 0) + 1
        unmapped = [r for r in er if r[4] == "UNMAPPED"]
        ext_removed = [r for r in external_rows if r[1] == env and r[5] == "removed"]
        ext_added = [r for r in external_rows if r[1] == env and r[5] == "added"]
        ext_changed = [r for r in external_rows if r[1] == env and r[5] == "changed"]
        print(f"[{env}] changed_decls={len(er)} by_kind={by_kind} unmapped={len(unmapped)}")
        if unmapped:
            for u in unmapped:
                print("  UNMAPPED:", u)
        print(f"[{env}] externals removed={len(ext_removed)} added={len(ext_added)} changed={len(ext_changed)}")
        for r in ext_removed:
            print(f"  EXT REMOVED: {r[0]} :: {r[2]} ({r[6]})")


if __name__ == "__main__":
    main()
