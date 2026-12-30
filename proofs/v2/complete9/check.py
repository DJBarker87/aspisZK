#!/usr/bin/env python3
"""Verify complete9 receipts: file hashes, runs.tsv hashes, and axiom subset check."""
import hashlib
import pathlib
import sys


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    c9 = pathlib.Path(__file__).resolve().parent
    v2 = c9.parent
    baseline_path = v2 / "auditfix" / "axioms-pin6.tsv"

    # 1. Verify manifest.sha256
    manifest = c9 / "manifest.sha256"
    for line in manifest.read_text().splitlines():
        if not line.strip():
            continue
        expected, rel = line.split("  ", 1)
        target = c9 / rel
        if not target.is_file():
            print(f"MISSING: {rel}", file=sys.stderr)
            return 1
        actual = sha256_file(target)
        if actual != expected:
            print(f"HASH MISMATCH {rel}: expected {expected}, got {actual}", file=sys.stderr)
            return 1

    # 2. Verify every complete9/* row in runs.tsv matches committed .lean file and exit == 0, swaps == 0
    runs = (c9 / "runs.tsv").read_text().splitlines()
    assert runs[0] == "target\texit\twall_s\tpeak_rss_kib\tswaps\tsha256"
    c9_modules = 0
    for line in runs[1:]:
        target, rc, wall, rss, swaps, sha = line.split("\t")
        assert rc == "0", f"non-zero exit for {target}: {rc}"
        assert swaps == "0", f"non-zero swap for {target}: {swaps}"
        assert int(rss) < 8 * 1024 * 1024, f"peak RSS exceeded 8 GiB cap for {target}: {rss}"
        if target.startswith("complete9/"):
            mod = target.split("/", 1)[1] + ".lean"
            actual = sha256_file(c9 / mod)
            assert actual == sha, f"runs.tsv hash mismatch for {target}: {sha} != {actual}"
            c9_modules += 1
    assert c9_modules == 33, f"expected 33 complete9 modules, got {c9_modules}"

    # 3. Verify every axiom in axioms.tsv is within the 86-name baseline
    baseline = set()
    for line in baseline_path.read_text().splitlines()[1:]:
        if not line.strip():
            continue
        _, axs = line.split("\t", 1)
        for a in axs.split(","):
            if a.strip():
                baseline.add(a.strip())

    axioms_lines = (c9 / "axioms.tsv").read_text().splitlines()
    assert axioms_lines[0] == "theorem\taxiom_count\taxioms"
    seen = set()
    for line in axioms_lines[1:]:
        thm, cnt, axs = line.split("\t")
        items = [a.strip() for a in axs.split(",") if a.strip()]
        assert len(items) == int(cnt), f"count mismatch for {thm}"
        for a in items:
            assert a not in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"), f"forbidden axiom {a} in {thm}"
            assert a in baseline, f"axiom outside 86-name baseline in {thm}: {a}"
            seen.add(a)

    print(
        f"OK: {c9_modules} complete9 Lean modules verified; "
        f"{len(axioms_lines) - 1} theorem axiom rows audited; "
        f"{len(seen)}/{len(baseline)} distinct axioms (0 outside baseline, 0 sorryAx)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
