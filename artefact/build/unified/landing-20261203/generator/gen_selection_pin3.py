#!/usr/bin/env python3
"""Generate and validate the single-source Lean module selection for frozen pin 141b8f6681f (pin3).

Starts from the published selection (artefact/selection/SELECTION.tsv at origin/artefact/aspis-20261124),
applies frozen pin3 emissions and each configured lane manifest, and emits:
  - SELECTION[.provisional].tsv          (module, lane, branch, commit, path, sha256)
  - DEPENDENCY-ORDER[.provisional].txt   (topological build order)
  - CHANGES[.provisional].tsv            (added, changed, removed vs published selection, with reason)
  - HYGIENE-REPORT[.provisional].tsv     (sorry, new axiom, raised maxHeartbeats/maxRecDepth by module)
  - CHECKS[.provisional].json            (conflicts, missing imports, old-format hits, pin checks, open items)

Refuses to emit a final selection while any required lane slot in the config is empty.
Pass --provisional to run with empty slots falling back to the published versions (outputs marked PROVISIONAL).
"""
import argparse
import collections
import csv
import hashlib
import heapq
import io
import json
import pathlib
import re
import subprocess
import sys

LIB_ROOTS = {
    "Aeneas", "AeneasMeta", "Lake", "Mathlib", "Batteries", "Aesop", "Qq",
    "Lean", "Std", "Init", "ProofWidgets", "Plausible", "ImportGraph",
    "LeanSearchClient", "Cli",
}

IMPORT_RE = re.compile(
    r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)",
    re.M,
)
AXIOM_DECL_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\s+([A-Za-z0-9_.']+)",
    re.M,
)
SORRY_RE = re.compile(r"\bsorry\b")
HEARTBEAT_RE = re.compile(r"\bset_option\s+maxHeartbeats\s+(\d+)")
RECDEPTH_RE = re.compile(r"\bset_option\s+maxRecDepth\s+(\d+)")
PRIVACY_DUP_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def)\s+([A-Za-z0-9_.']*privacy_one_spend_final_eps)\b",
    re.M,
)

OLD_EMISSION_PATH_PREFIXES = (
    "evidence/relayer-20261127/emissions/",
    "evidence/pool-emission-r3a-20261117/",
    "evidence/aspis-extraction-20261112/x20-",
)


def git_run(repo: str, *args: str, inp: bytes | None = None) -> bytes:
    return subprocess.run(
        ["git", "-C", repo, *args],
        input=inp,
        capture_output=True,
        check=True,
    ).stdout


def git_cat_batch(repo: str, specs: list[str]) -> dict[str, bytes]:
    """Fetch many commit:path blobs in one git cat-file --batch call."""
    if not specs:
        return {}
    unique_specs = list(dict.fromkeys(specs))
    inp = "".join(f"{s}\n" for s in unique_specs).encode("utf-8")
    out = git_run(repo, "cat-file", "--batch", inp=inp)
    res: dict[str, bytes] = {}
    i = 0
    for spec in unique_specs:
        j = out.index(b"\n", i)
        head = out[i:j].split()
        if head[-1] == b"missing":
            raise FileNotFoundError(f"Missing git object: {spec}")
        size = int(head[2])
        blob = out[j + 1 : j + 1 + size]
        i = j + 2 + size
        res[spec] = blob
    return res


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip nested /- ... -/ block comments, -- line comments, and string literals while preserving newlines."""
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        pair = text[i : i + 2]
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif depth > 0:
            if pair == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if pair == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif pair == "--":
                j = text.find("\n", i)
                if j < 0:
                    j = n
                out.append(" " * (j - i))
                i = j
            elif ch == '"':
                in_str = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def sha256_hex(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def load_published(repo: str, cfg_base: dict) -> tuple[dict[str, dict], int]:
    commit = cfg_base["commit"]
    branch = cfg_base["branch"]
    sel_path = cfg_base["selection_tsv"]
    raw = git_run(repo, "show", f"{commit}:{sel_path}").decode("utf-8")
    rows = list(csv.DictReader(io.StringIO(raw), delimiter="\t"))
    published = {}
    lib_count = 0
    for r in rows:
        if r["rule"] == "library":
            lib_count += 1
            continue
        mod = r["module"]
        assert mod not in published, f"Duplicate module in published selection: {mod}"
        published[mod] = {
            "module": mod,
            "lane": f"published:{r['rule']}/{r['from']}",
            "rule": r["rule"],
            "from": r["from"],
            "branch": branch,
            "commit": commit,
            "path": r["tip_path"],
            "sha256": r["sha256"],
        }
    return published, lib_count


def load_pin_emissions(repo: str, cfg_pin: dict, host_pkg_dir: str | None) -> tuple[dict[str, dict], dict]:
    commit = cfg_pin["commit"]
    branch = cfg_pin["branch"]
    root = cfg_pin["emissions_root"]
    expected_sums = cfg_pin["expected_package_sha256sums"]
    packages = cfg_pin["packages"]

    emitted: dict[str, dict] = {}
    pin_report = {"packages": {}, "host_byte_check": "not_requested"}

    for role, pkg_name in packages.items():
        sums_path = f"{root}/{pkg_name}/SHA256SUMS"
        sums_bytes = git_run(repo, "show", f"{commit}:{sums_path}")
        sums_sha = sha256_hex(sums_bytes)
        exp_sha = expected_sums.get(pkg_name)
        if exp_sha and sums_sha != exp_sha:
            raise ValueError(
                f"Pin package {pkg_name} SHA256SUMS mismatch: got {sums_sha}, expected {exp_sha}"
            )
        pkg_files = []
        for line in sums_bytes.decode("utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            h, rel = line.split()
            assert rel.startswith("src/") and rel.endswith(".lean"), (pkg_name, rel)
            mod = rel[len("src/") : -len(".lean")].replace("/", ".")
            full_path = f"{root}/{pkg_name}/{rel}"
            blob = git_run(repo, "show", f"{commit}:{full_path}")
            actual = sha256_hex(blob)
            if actual != h:
                raise ValueError(f"Pin blob hash mismatch for {full_path}: {actual} != {h}")
            if host_pkg_dir:
                host_file = pathlib.Path(host_pkg_dir) / pkg_name / rel
                if not host_file.is_file():
                    raise FileNotFoundError(f"Host pin package file missing: {host_file}")
                host_sha = sha256_hex(host_file.read_bytes())
                if host_sha != actual:
                    raise ValueError(
                        f"Host pin package byte mismatch for {mod}: host {host_sha} != git {actual}"
                    )
            if mod in emitted:
                if emitted[mod]["sha256"] != actual:
                    raise ValueError(
                        f"Pin emission internal conflict on {mod}: {emitted[mod]['sha256']} vs {actual}"
                    )
            else:
                emitted[mod] = {
                    "module": mod,
                    "lane": "pin_emissions",
                    "branch": branch,
                    "commit": commit,
                    "path": full_path,
                    "sha256": actual,
                    "bytes": blob,
                }
            pkg_files.append({"module": mod, "path": full_path, "sha256": actual})
        pin_report["packages"][pkg_name] = {
            "role": role,
            "sha256sums_sha256": sums_sha,
            "file_count": len(pkg_files),
            "files": pkg_files,
        }
    if host_pkg_dir:
        pin_report["host_byte_check"] = f"PASS ({len(emitted)} emitted modules verified against {host_pkg_dir})"
    return emitted, pin_report


def load_lane_tsv(repo: str, lane_name: str, lane_cfg: dict) -> dict[str, dict]:
    commit = lane_cfg["commit"]
    branch = lane_cfg["branch"]
    manifest_path = lane_cfg["manifest"]
    if lane_cfg.get("manifest_in") == "selection":  # manifest kept beside this script; sources still come from commit
        raw = (pathlib.Path(__file__).parent / manifest_path).read_text(encoding="utf-8")
    else:
        raw = git_run(repo, "show", f"{commit}:{manifest_path}").decode("utf-8")
    rows = list(csv.DictReader(io.StringIO(raw), delimiter="\t"))
    specs = []
    parsed = []
    for r in rows:
        mod = r["module"].strip()
        path = (r.get("tip_path") or r.get("source_path") or r.get("path") or "").strip()
        expected_sha = (r.get("sha256") or "").strip()
        if not mod or not path:
            continue
        specs.append(f"{commit}:{path}")
        parsed.append((mod, path, expected_sha))
    blobs = git_cat_batch(repo, specs)
    out: dict[str, dict] = {}
    for mod, path, expected_sha in parsed:
        blob = blobs[f"{commit}:{path}"]
        actual = sha256_hex(blob)
        if expected_sha and actual != expected_sha:
            raise ValueError(
                f"Manifest hash mismatch in lane {lane_name} for {mod} ({commit}:{path}): "
                f"actual {actual} != manifest {expected_sha}"
            )
        if mod in out and out[mod]["sha256"] != actual:
            raise ValueError(
                f"Duplicate module with different bytes inside lane {lane_name}: {mod}"
            )
        out[mod] = {
            "module": mod,
            "lane": lane_name,
            "branch": branch,
            "commit": commit,
            "path": path,
            "sha256": actual,
            "bytes": blob,
        }
    return out


def load_lane_rust_landing(repo: str, lane_name: str, lane_cfg: dict) -> dict[str, dict]:
    commit = lane_cfg["commit"]
    branch = lane_cfg["branch"]
    manifest_path = lane_cfg["manifest"]
    meta = json.loads(git_run(repo, "show", f"{commit}:{manifest_path}").decode("utf-8"))
    src_root = meta["source_root"].rstrip("/")
    files = git_run(repo, "ls-tree", "-r", "--name-only", commit, src_root).decode("utf-8").splitlines()
    lean_files = sorted(p for p in files if p.endswith(".lean"))
    specs = [f"{commit}:{p}" for p in lean_files]
    blobs = git_cat_batch(repo, specs)
    out: dict[str, dict] = {}
    prefix = src_root + "/"
    for p in lean_files:
        assert p.startswith(prefix), (p, prefix)
        mod = p[len(prefix) : -len(".lean")].replace("/", ".")
        blob = blobs[f"{commit}:{p}"]
        actual = sha256_hex(blob)
        out[mod] = {
            "module": mod,
            "lane": lane_name,
            "branch": branch,
            "commit": commit,
            "path": p,
            "sha256": actual,
            "bytes": blob,
        }
    return out


def load_lane_ledger(repo: str, lane_name: str, lane_cfg: dict) -> dict[str, dict]:
    """Manifest is a lane_run.py LEDGER.tsv: take exactly the sources that were compiled (exit 0), with their hashes.

    lane_cfg["search"] lists the source folders; the module name is the path below one of them."""
    commit = lane_cfg["commit"]
    text = git_run(repo, "show", f"{commit}:{lane_cfg['manifest']}").decode("utf-8")
    rows = list(csv.DictReader(text.splitlines(), delimiter="\t"))
    # "path_map": the ledger's folder in the worker's job -> the folder in the commit; the source hash is checked below.
    for r in rows:
        for old, new in lane_cfg.get("path_map", {}).items():
            if r["target"].startswith(old.rstrip("/") + "/"):
                r["target"] = new.rstrip("/") + "/" + r["target"][len(old.rstrip("/")) + 1 :]
                break
    # A working ledger may hold reruns and earlier failures: use the last passing row of each target, and refuse a target
    # that never passed. Tool files outside the source folders are skipped only if "ignore" names their folder.
    ignore = tuple(x.rstrip("/") + "/" for x in lane_cfg.get("ignore", []))
    rows = [r for r in rows if not (ignore and r["target"].startswith(ignore))]
    passed = {r["target"]: r for r in rows if r["exit"] == "0"}
    never = sorted({r["target"] for r in rows} - set(passed))
    if not passed or never:
        raise ValueError(f"{lane_name}: ledger is empty or has targets that never passed: {never[:10]}")
    rows = list(passed.values())
    blobs = git_cat_batch(repo, [f"{commit}:{r['target']}" for r in rows])
    out: dict[str, dict] = {}
    for r in rows:
        path = r["target"]
        roots = [x.rstrip("/") + "/" for x in lane_cfg["search"] if path.startswith(x.rstrip("/") + "/")]
        if len(roots) != 1:
            raise ValueError(f"{lane_name}: {path} is under {len(roots)} of the search folders")
        mod = path[len(roots[0]) : -len(".lean")].replace("/", ".")
        blob = blobs[f"{commit}:{path}"]
        actual = sha256_hex(blob)
        if actual != r["source_sha256"]:
            raise ValueError(f"{lane_name}: {mod} in the commit differs from the compiled source")
        if mod in out:
            raise ValueError(f"{lane_name}: {mod} appears twice in the ledger")
        out[mod] = {"module": mod, "lane": lane_name, "branch": lane_cfg["branch"], "commit": commit,
                    "path": path, "sha256": actual, "bytes": blob}
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate and check the frozen pin3 module selection.")
    ap.add_argument("--config", required=True, help="Path to selection-pin3-config.json")
    ap.add_argument("--repo", default=".", help="Path to git repository")
    ap.add_argument("--out-dir", required=True, help="Output directory for generated files")
    ap.add_argument(
        "--provisional",
        action="store_true",
        help="Allow empty lane slots to fall back to published versions; marks all outputs PROVISIONAL.",
    )
    ap.add_argument(
        "--pin-packages-dir",
        default=None,
        help="Optional path to host OFFLOADS/pin-20261202-v2/packages for live byte-for-byte verification.",
    )
    args = ap.parse_args()

    cfg = json.loads(pathlib.Path(args.config).read_text(encoding="utf-8"))
    out_dir = pathlib.Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    # 1. Check required lane slots
    empty_slots = []
    filled_lanes = []
    missing_lanes = []  # optional lanes left empty: accepted, but named in every output
    for lane_name, lcfg in cfg["lanes"].items():
        parts = [lcfg.get(k, "").strip() for k in ("branch", "commit", "manifest")]
        if any(parts) and not all(parts):
            print(f"ERROR: lane slot {lane_name} is only partly filled.", file=sys.stderr)
            return 2
        if all(parts):
            filled_lanes.append(lane_name)
        elif lcfg.get("required", True):
            empty_slots.append(lane_name)
        else:
            missing_lanes.append(lane_name)

    if empty_slots and not args.provisional:
        print(
            f"ERROR: Refusing to produce a final selection while required lane slots are empty: {', '.join(empty_slots)}",
            file=sys.stderr,
        )
        print(
            "Fill branch, commit, and manifest for every required lane in the config, or pass --provisional for a conflict-finding dry run.",
            file=sys.stderr,
        )
        return 2

    provisional = bool(args.provisional or empty_slots)
    suffix = ".provisional" if provisional else ""

    # 2. Load published base
    published, lib_count = load_published(args.repo, cfg["base_published"])
    pub_specs = [f"{r['commit']}:{r['path']}" for r in published.values()]
    pub_blobs = git_cat_batch(args.repo, pub_specs)
    for r in published.values():
        b = pub_blobs[f"{r['commit']}:{r['path']}"]
        assert sha256_hex(b) == r["sha256"], f"Published blob sha mismatch: {r['module']}"
        r["bytes"] = b

    # Extract published axiom baseline per module
    pub_axioms: dict[str, set[str]] = {}
    for mod, r in published.items():
        clean = strip_lean_comments_and_strings(r["bytes"].decode("utf-8", errors="replace"))
        pub_axioms[mod] = set(AXIOM_DECL_RE.findall(clean))

    # 3. Load pin emissions
    pin_mods, pin_report = load_pin_emissions(args.repo, cfg["pin"], args.pin_packages_dir)

    # 4. Load filled lanes
    lane_mods: dict[str, dict[str, dict]] = {"pin_emissions": pin_mods}
    for lane_name in filled_lanes:
        lcfg = cfg["lanes"][lane_name]
        mtype = lcfg["manifest_type"]
        if mtype == "tsv":
            lane_mods[lane_name] = load_lane_tsv(args.repo, lane_name, lcfg)
        elif mtype == "ledger":
            lane_mods[lane_name] = load_lane_ledger(args.repo, lane_name, lcfg)
        elif mtype == "rust_landing_json":
            lane_mods[lane_name] = load_lane_rust_landing(args.repo, lane_name, lcfg)
        else:
            raise ValueError(f"Unsupported manifest_type {mtype} for lane {lane_name}")

    # 4b. A lane with "closure_only" contributes only the modules that the other lanes import, directly or not.
    only = [l for l in filled_lanes if cfg["lanes"][l].get("closure_only")]
    if only:
        pool = {m: (l, e) for l in only for m, e in lane_mods[l].items()}
        todo = [e for l in filled_lanes if l not in only for e in lane_mods[l].values()]
        need: set[str] = set()
        while todo:
            e = todo.pop()
            for d in IMPORT_RE.findall(strip_lean_comments_and_strings(e["bytes"].decode("utf-8", errors="replace"))):
                if d in pool and d not in need:
                    need.add(d)
                    todo.append(pool[d][1])
        for l in only:
            before = len(lane_mods[l])
            lane_mods[l] = {m: e for m, e in lane_mods[l].items() if m in need}
            print(f"closure_only: {l} keeps {len(lane_mods[l])} of {before} modules")

    # 5. Check one source per module name across all active lanes
    contributions: dict[str, list[dict]] = collections.defaultdict(list)
    for lane_name, mods in lane_mods.items():
        for mod, entry in mods.items():
            contributions[mod].append(entry)

    conflicts = []
    same_bytes_overlaps = []
    for mod, entries in sorted(contributions.items()):
        if len(entries) <= 1:
            continue
        unique_hashes = {e["sha256"] for e in entries}
        if len(unique_hashes) > 1:
            conflicts.append({
                "module": mod,
                "sources": [
                    {
                        "lane": e["lane"],
                        "branch": e["branch"],
                        "commit": e["commit"],
                        "path": e["path"],
                        "sha256": e["sha256"],
                    }
                    for e in entries
                ],
            })
        else:
            same_bytes_overlaps.append({
                "module": mod,
                "sha256": entries[0]["sha256"],
                "lanes": [e["lane"] for e in entries],
            })

    # 6. Merge into selection: start from published, apply pin_emissions + filled lanes, then drops
    selected: dict[str, dict] = {}
    for mod, r in published.items():
        selected[mod] = dict(r)

    # Apply filled lanes (pin_emissions takes precedence for label when byte-identical)
    apply_order = [l for l in lane_mods if l != "pin_emissions"] + ["pin_emissions"]
    for lane_name in apply_order:
        for mod, entry in lane_mods[lane_name].items():
            selected[mod] = dict(entry)

    drop_reasons = {d["module"]: d["reason"] for d in cfg["policy"].get("drop_modules", [])}
    dropped_applied = []
    for mod, reason in drop_reasons.items():
        if mod in selected:
            del selected[mod]
            dropped_applied.append((mod, reason))

    # 7. Compute change list against published selection
    changes = []
    all_mods = sorted(set(published) | set(selected))
    for mod in all_mods:
        in_pub = mod in published
        in_sel = mod in selected
        if in_pub and not in_sel:
            reason = drop_reasons.get(mod, "removed")
            changes.append({
                "module": mod,
                "action": "removed",
                "old_lane": published[mod]["lane"],
                "new_lane": "",
                "old_sha256": published[mod]["sha256"],
                "new_sha256": "",
                "reason": reason,
            })
        elif not in_pub and in_sel:
            changes.append({
                "module": mod,
                "action": "added",
                "old_lane": "",
                "new_lane": selected[mod]["lane"],
                "old_sha256": "",
                "new_sha256": selected[mod]["sha256"],
                "reason": f"added by lane {selected[mod]['lane']} ({selected[mod]['branch']}@{selected[mod]['commit'][:11]})",
            })
        else:
            if published[mod]["sha256"] != selected[mod]["sha256"]:
                changes.append({
                    "module": mod,
                    "action": "changed",
                    "old_lane": published[mod]["lane"],
                    "new_lane": selected[mod]["lane"],
                    "old_sha256": published[mod]["sha256"],
                    "new_sha256": selected[mod]["sha256"],
                    "reason": f"updated by lane {selected[mod]['lane']} ({selected[mod]['branch']}@{selected[mod]['commit'][:11]})",
                })

    # 8. Check pin emissions byte-for-byte equality in final selection
    pin_equality_errors = []
    for mod, pentry in sorted(pin_mods.items()):
        if mod not in selected:
            pin_equality_errors.append({"module": mod, "error": "missing from selection"})
        elif selected[mod]["sha256"] != pentry["sha256"]:
            pin_equality_errors.append({
                "module": mod,
                "error": f"sha256 mismatch: selected {selected[mod]['sha256']} != pin {pentry['sha256']}",
            })

    # 9. Import closure, topological sort, old-format scan, forbidden check, hygiene scan, open items
    deps: dict[str, list[str]] = {}
    rev_deps: dict[str, list[str]] = collections.defaultdict(list)
    missing_imports = []
    old_format_hits = []
    forbidden_hits = []
    hygiene_rows = []
    privacy_eps_decl_modules = []

    forbidden_mods = set(cfg["policy"].get("forbidden_modules", []))
    forbidden_axioms = set(cfg["policy"].get("forbidden_axioms", []))
    old_format_idents = list(cfg["policy"].get("old_format_identifiers", []))

    for mod in sorted(selected):
        entry = selected[mod]
        text = entry["bytes"].decode("utf-8", errors="replace")
        clean = strip_lean_comments_and_strings(text)

        # Forbidden module name
        if mod in forbidden_mods:
            forbidden_hits.append({"module": mod, "kind": "forbidden_module", "detail": mod})

        # Old-format path check
        for pref in OLD_EMISSION_PATH_PREFIXES:
            if entry["path"].startswith(pref):
                old_format_hits.append({
                    "module": mod,
                    "lane": entry["lane"],
                    "kind": "old_emission_path",
                    "detail": entry["path"],
                })

        # Old-format removed identifier check
        for ident in old_format_idents:
            # whole name only: prove_sumcheck must not match prove_sumcheck_folded; a longer dotted name under it does match
            if re.search(re.escape(ident) + r"(?![A-Za-z0-9_'])", clean):
                old_format_hits.append({
                    "module": mod,
                    "lane": entry["lane"],
                    "kind": "removed_pin3_identifier",
                    "detail": ident,
                })

        # Imports
        raw_imps = sorted(set(IMPORT_RE.findall(clean)))
        mod_deps = []
        for d in raw_imps:
            if d in selected:
                mod_deps.append(d)
                rev_deps[d].append(mod)
            elif d.split(".")[0] in LIB_ROOTS:
                continue
            else:
                missing_imports.append({"module": mod, "lane": entry["lane"], "missing_import": d})
        deps[mod] = mod_deps

        # Hygiene: sorry
        for lineno, line in enumerate(clean.splitlines(), 1):
            if SORRY_RE.search(line):
                hygiene_rows.append((mod, entry["lane"], "sorry", f"line {lineno}"))
            m_hb = HEARTBEAT_RE.search(line)
            if m_hb:
                hygiene_rows.append((mod, entry["lane"], "maxHeartbeats", f"line {lineno}: {m_hb.group(1)}"))
            m_rd = RECDEPTH_RE.search(line)
            if m_rd:
                hygiene_rows.append((mod, entry["lane"], "maxRecDepth", f"line {lineno}: {m_rd.group(1)}"))

        # Hygiene: new axioms vs published baseline + forbidden axioms
        cur_axioms = set(AXIOM_DECL_RE.findall(clean))
        for ax in sorted(cur_axioms):
            if any(fa in ax for fa in forbidden_axioms):
                forbidden_hits.append({"module": mod, "kind": "forbidden_axiom", "detail": ax})
        base_axioms = pub_axioms.get(mod, set())
        new_axioms = sorted(cur_axioms - base_axioms)
        for ax in new_axioms:
            hygiene_rows.append((mod, entry["lane"], "new_axiom", ax))

        # Open item: duplicate privacy_one_spend_final_eps
        for decl in sorted(set(PRIVACY_DUP_RE.findall(clean))):
            privacy_eps_decl_modules.append({
                "module": mod,
                "lane": entry["lane"],
                "path": entry["path"],
                "sha256": entry["sha256"],
                "declaration": decl,
            })

    # Topological sort (Kahn's algorithm, lexicographic heap)
    indeg = {m: len(deps[m]) for m in selected}
    heap = [m for m, k in indeg.items() if k == 0]
    heapq.heapify(heap)
    topo_order = []
    while heap:
        u = heapq.heappop(heap)
        topo_order.append(u)
        for v in rev_deps.get(u, ()):
            indeg[v] -= 1
            if indeg[v] == 0:
                heapq.heappush(heap, v)
    cycle_modules = sorted(m for m, k in indeg.items() if k > 0)

    # Open item: AspisLib_Tag reachability
    tag_direct = sorted(rev_deps.get("AspisLib_Tag", []))
    tag_trans = set()
    q = collections.deque(tag_direct)
    while q:
        x = q.popleft()
        if x in tag_trans:
            continue
        tag_trans.add(x)
        for y in rev_deps.get(x, ()):
            if y not in tag_trans:
                q.append(y)

    # 10. Emit outputs
    sel_file = out_dir / f"SELECTION{suffix}.tsv"
    with sel_file.open("w", encoding="utf-8", newline="") as f:
        if provisional:
            f.write(
                f"# PROVISIONAL SELECTION — empty lane slots on published fallback: {', '.join(empty_slots)}\n"
            )
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["module", "lane", "branch", "commit", "path", "sha256"])
        for mod in sorted(selected):
            r = selected[mod]
            w.writerow([r["module"], r["lane"], r["branch"], r["commit"], r["path"], r["sha256"]])

    order_file = out_dir / f"DEPENDENCY-ORDER{suffix}.txt"
    with order_file.open("w", encoding="utf-8") as f:
        if provisional:
            f.write(f"# PROVISIONAL DEPENDENCY ORDER — empty slots: {', '.join(empty_slots)}\n")
        for mod in topo_order:
            f.write(mod + "\n")

    changes_file = out_dir / f"CHANGES{suffix}.tsv"
    with changes_file.open("w", encoding="utf-8", newline="") as f:
        if provisional:
            f.write(f"# PROVISIONAL CHANGES vs {cfg['base_published']['commit'][:11]}\n")
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["module", "action", "old_lane", "new_lane", "old_sha256", "new_sha256", "reason"])
        for c in changes:
            w.writerow([c["module"], c["action"], c["old_lane"], c["new_lane"], c["old_sha256"], c["new_sha256"], c["reason"]])

    hygiene_file = out_dir / f"HYGIENE-REPORT{suffix}.tsv"
    with hygiene_file.open("w", encoding="utf-8", newline="") as f:
        if provisional:
            f.write("# PROVISIONAL HYGIENE REPORT\n")
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(["module", "lane", "kind", "detail"])
        for row in hygiene_rows:
            w.writerow(row)

    hygiene_counts = dict(collections.Counter(r[2] for r in hygiene_rows))
    change_counts = dict(collections.Counter(c["action"] for c in changes))
    lane_counts = dict(collections.Counter(r["lane"] for r in selected.values()))

    checks = {
        "provisional": provisional,
        "format": cfg["format"],
        "pin_source_commit": cfg["pin"]["source_commit"],
        "empty_slots": empty_slots,
        "filled_lanes": filled_lanes,
        "missing_lanes": missing_lanes,
        "counts": {
            "published_project_modules": len(published),
            "published_library_modules": lib_count,
            "selected_project_modules": len(selected),
            "ordered_modules": len(topo_order),
            "cycle_modules": len(cycle_modules),
            "changes": change_counts,
            "by_lane": lane_counts,
            "hygiene": hygiene_counts,
        },
        "pin_packages": pin_report,
        "pin_equality_errors": pin_equality_errors,
        "conflicts": conflicts,
        "same_bytes_overlaps": same_bytes_overlaps,
        "missing_imports": missing_imports,
        "cycle_modules": cycle_modules,
        "forbidden_hits": forbidden_hits,
        "old_format_hits": old_format_hits,
        "open_items": {
            "SpecToy_present": "SpecToy" in selected,
            "AspisLib_Tag_present": "AspisLib_Tag" in selected,
            "AspisLib_Tag_direct_importers": tag_direct,
            "AspisLib_Tag_transitive_dependants_count": len(tag_trans),
            "AspisLib_Tag_headline_dependants": sorted(
                m for m in tag_trans if any(k in m for k in ("Final", "Audit", "Axiom"))
            ),
            "privacy_one_spend_final_eps_declarations": privacy_eps_decl_modules,
            "stale_top_level_objects_sha256": {
                "stale_file": "artefact/build/unified/OBJECTS.sha256",
                "stale_lines": 6396,
                "authoritative_published_file": "artefact/build/unified/landing-20261201/f2/OBJECTS.f2.sha256",
                "authoritative_published_lines": 7816,
                "action": "Clean pin3 replay generates a single authoritative OBJECTS.sha256 from scratch covering all compiled targets.",
            },
        },
    }
    checks_file = out_dir / f"CHECKS{suffix}.json"
    checks_file.write_text(json.dumps(checks, indent=2) + "\n", encoding="utf-8")
    (out_dir / f"MISSING-LANES{suffix}.txt").write_text(
        "".join(f"MISSING: {m} (nothing from this lane is in the selection beyond the published modules)\n" for m in missing_lanes)
        or "none\n",
        encoding="utf-8",
    )

    print(f"Mode: {'PROVISIONAL' if provisional else 'FINAL'}")
    print(f"Selected: {len(selected)} project modules (ordered: {len(topo_order)}, cycles: {len(cycle_modules)})")
    print(f"Changes vs published ({len(published)}): {change_counts}")
    print(f"Conflicts: {len(conflicts)} | Same-bytes overlaps: {len(same_bytes_overlaps)}")
    print(f"Missing imports: {len(missing_imports)} | Pin equality errors: {len(pin_equality_errors)}")
    print(f"Forbidden hits: {len(forbidden_hits)} | Old-format hits: {len(old_format_hits)}")
    print(f"Hygiene counts: {hygiene_counts}")
    print(f"MISSING LANES: {', '.join(missing_lanes) or 'none'}")
    print(f"Outputs written to: {out_dir}")

    hard_errors = (
        len(conflicts)
        + len(missing_imports)
        + len(pin_equality_errors)
        + len(cycle_modules)
        + len(forbidden_hits)
    )
    if not provisional and (hard_errors > 0 or len(old_format_hits) > 0):
        print("ERROR: Validation checks failed in final mode.", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
