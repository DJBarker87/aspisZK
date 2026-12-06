#!/usr/bin/env python3
"""Phase 2 of the clean pin3 replay: move a finished phase 1 directory to the final selection.

usage: extend_replay_pin3.py --build-dir D --new N [--apply] [--allow-invalidated K]

N is a directory staged from the FINAL selection by stage_replay_pin3.py. A module compiled in D is kept only if the
final selection has the same source hash and the same compile flags for it, its object still has the recorded hash,
and all its imports are kept as well. Everything else is compiled again from source by replay_walk_pin3.py.
Without --apply nothing is changed. Stops if more than K compiled modules would be thrown away (default 0).
"""
import argparse, hashlib, json, os, pathlib, shutil, sys, time

sys.setrecursionlimit(100000)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--build-dir", required=True)
    ap.add_argument("--new", required=True)
    ap.add_argument("--apply", action="store_true")
    ap.add_argument("--allow-invalidated", type=int, default=0)
    a = ap.parse_args()
    D, N = pathlib.Path(a.build_dir), pathlib.Path(a.new)
    old, new = (json.loads((x / "plan.json").read_text()) for x in (D, N))
    walk = json.loads((D / "walk.json").read_text())
    if walk["status"] == "running":
        sys.exit("ERROR: phase 1 is still running")
    if new.get("provisional"):
        sys.exit("ERROR: the new plan is PROVISIONAL")
    if not (old["format"] == new["format"] == "pin3"):
        sys.exit("ERROR: format is not pin3")
    om, nm, rec, done = old["modules"], new["modules"], walk["records"], set(walk["done"])

    def obj(m):
        return D / "objects" / (m.replace(".", "/") + ".olean")

    memo = {}

    def keep(m):
        if m not in memo:
            memo[m] = False  # also breaks an (impossible) cycle
            memo[m] = (
                m in done and m in om and m in nm
                and om[m]["sha256"] == nm[m]["sha256"]
                and om[m].get("extra", []) == nm[m].get("extra", [])
                and sorted(om[m]["deps"]) == sorted(nm[m]["deps"])
                and obj(m).is_file() and not obj(m).is_symlink()
                and sha(obj(m)) == rec[m]["olean_sha256"]
                and all(keep(d) for d in nm[m]["deps"])
            )
        return memo[m]

    kept = {m for m in nm if keep(m)}
    gone = sorted(done - kept)
    print(f"final selection {len(nm)} | compiled in phase 1 {len(done)} | kept {len(kept)} | to compile {len(nm) - len(kept)}")
    print(f"compiled but not usable: {len(gone)} {gone[:20]}")
    if len(gone) > a.allow_invalidated:
        sys.exit("ERROR: more compiled modules would be thrown away than --allow-invalidated permits")
    for m in nm:
        p = N / "src" / (m.replace(".", "/") + ".lean")
        if sha(p) != nm[m]["sha256"]:
            sys.exit(f"ERROR: staged source of {m} does not match the plan")
    if not a.apply:
        print("DRY RUN: nothing changed")
        return
    stamp = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())
    arch = D / f"phase1-{stamp}"
    arch.mkdir()
    for f in ("plan.json", "walk.json", "DONE", "OBJECTS.sha256", "SUMMARY.txt", "MODULES.tsv", "RECEIPTS.tsv",
              "BREAKAGE.tsv", "STAGED.sha256"):
        if (D / f).exists():
            shutil.copy2(D / f, arch / f)
    for f in D.glob("EXIT-*"):
        f.rename(arch / f.name)
    (D / "DONE").unlink(missing_ok=True)
    (D / "OBJECTS.sha256").unlink(missing_ok=True)
    (D / "src").rename(arch / "src")
    shutil.copytree(N / "src", D / "src")
    keep_files = set()
    for m in kept:
        stem = obj(m).with_suffix("")
        keep_files |= {stem.parent / (stem.name + e) for e in
                       (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig", ".ilean")}
    removed = 0
    for root, _, files in os.walk(D / "objects"):
        for f in files:
            p = pathlib.Path(root) / f
            if p not in keep_files:
                p.unlink(); removed += 1
    shutil.copy2(N / "STAGED.sha256", D / "STAGED.sha256")
    shutil.copy2(N / "plan.json", D / "plan.json")
    walk.update(status="running", done=sorted(kept), failed=[], blocked={},
                records={m: r for m, r in rec.items() if m in kept})
    walk["extended_utc"] = walk.get("extended_utc", []) + [stamp]
    (D / "walk.json").write_text(json.dumps(walk))
    print(f"APPLIED: phase 1 state archived in {arch.name}; {removed} object files outside the kept set removed")


main()
