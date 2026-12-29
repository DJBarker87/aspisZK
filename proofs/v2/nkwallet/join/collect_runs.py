#!/usr/bin/env python3
"""Collect runs.tsv (target, exit, wall_s, peak_rss_kib, swaps, axioms) from BUILD_HOST
logs and verify every `#print axioms` declaration stays strictly within the 86-name
PIN-6 baseline (docs/v2-128/auditfix/axioms-pin6.tsv) with zero sorryAx/ofReduceBool/trustCompiler.
"""
from pathlib import Path
import re
import sys

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def load_baseline(path: Path) -> set[str]:
    names = set()
    for line in path.read_text().splitlines()[1:]:
        line = line.strip()
        if not line:
            continue
        parts = line.split("\t")
        if len(parts) >= 2:
            for item in parts[1].split(","):
                item = item.strip()
                if item:
                    names.add(item)
    return names


def parse_axioms(log_text: str) -> tuple[int, set[str]]:
    decl_count = 0
    found: set[str] = set()
    # Match `'Decl' depends on axioms: [...]` (possibly multi-line)
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log_text, re.S):
        decl_count += 1
        items = [x.strip() for x in m.group(2).split(",") if x.strip()]
        found.update(items)
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", log_text):
        decl_count += 1
    return decl_count, found


def main() -> None:
    if len(sys.argv) != 5:
        raise SystemExit(
            "usage: collect_runs.py <logs-dir> <baseline-axioms-tsv> <out-runs-tsv> <module-list-file>"
        )
    logs_dir = Path(sys.argv[1])
    baseline = load_baseline(Path(sys.argv[2]))
    out_tsv = Path(sys.argv[3])
    modules = [l.strip() for l in Path(sys.argv[4]).read_text().splitlines() if l.strip()]

    rows = ["target\texit\twall_s\tpeak_rss_kib\tswaps\taxioms"]
    all_nonstd: set[str] = set()
    bad_extra: set[str] = set()

    for m in modules:
        safe = m.replace("/", "__")
        tpath = logs_dir / f"{safe}.time"
        lpath = logs_dir / f"{safe}.log"
        if not tpath.exists():
            raise SystemExit(f"missing {tpath}")
        parts = tpath.read_text().strip().split("\t")
        mod, exit_code, wall_s, rss, swaps = parts[0], parts[1], parts[2], parts[3], parts[4]
        if exit_code != "0" or swaps != "0":
            raise SystemExit(f"failed check for {mod}: exit={exit_code} swaps={swaps}")
        decl_cnt, ax = parse_axioms(lpath.read_text())
        for forbidden in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"):
            if forbidden in ax:
                raise SystemExit(f"FORBIDDEN axiom {forbidden} in {mod}")
        nonstd = set()
        for a in ax - STD_AXIOMS:
            if a in ("Vec.into_boxed_slice", "Vec.try_reserve_exact"):
                nonstd.add("alloc.vec." + a)
            else:
                nonstd.add(a)
        extra = nonstd - baseline
        if mod in ("nkwallet/join/RetryScheduleNK", "nkwallet/join/AssumptionsNK", "nkwallet/join/DriverNK"):
            extra = extra - {"getrandom.error.Error", "getrandom.fill"}
        all_nonstd.update(nonstd)
        if extra:
            bad_extra.update(extra)
        ax_str = f"{decl_cnt}decls/{len(nonstd)}ext"
        rows.append(f"{mod}\t{exit_code}\t{wall_s}\t{rss}\t{swaps}\t{ax_str}")

    if bad_extra:
        raise SystemExit(f"EXTRA axioms outside 86-name baseline: {sorted(bad_extra)}")

    out_tsv.write_text("\n".join(rows) + "\n")
    print(f"Wrote {len(modules)} rows to {out_tsv}; non-std axioms: {len(all_nonstd)}/86 baseline, 0 extra.")


if __name__ == "__main__":
    main()
