#!/usr/bin/env python3
"""Preflight check for a staged pin3 clean replay directory on the build host.

Checks:
  1. Build directory is a real directory (not symlink), .format == pin3, objects/ is empty.
  2. Free disk space >= disk_floor_gib + estimated_need_gib (default floor 80 GiB, need 5 GiB).
  3. ~/streamb-slots/turn.sh exists and is readable.
  4. Lean toolchain binary and base library paths exist.
  5. Every module in plan.json exists in src/ with matching SHA-256.
  6. All 14 pin3 emitted/shared modules in src/ match OFFLOADS/pin-20261202-v2/packages byte-for-byte.
  7. Import closure in plan.json is complete and acyclic.
  8. systemd --user is reachable (when --check-systemd is enabled).
"""
import argparse
import collections
import hashlib
import heapq
import json
import os
import pathlib
import shutil
import subprocess
import sys

PIN_PACKAGES = ("verifier", "pool", "client-default")


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser(description="Preflight checks for a staged pin3 clean replay.")
    ap.add_argument("--build-dir", required=True, help="Staged replay directory")
    ap.add_argument(
        "--offloads",
        default=str(pathlib.Path.home() / "project-offloads"),
        help="Host OFFLOADS base directory",
    )
    ap.add_argument("--disk-floor-gib", type=float, default=80.0)
    ap.add_argument("--estimated-need-gib", type=float, default=5.0)
    ap.add_argument("--check-systemd", action="store_true", help="Verify systemd-run --user is available")
    ap.add_argument("--extended", action="store_true", help="Continued replay: check the existing objects against walk.json")
    ap.add_argument("--allow-provisional", action="store_true", help="Allow preflight on a PROVISIONAL plan")
    args = ap.parse_args()

    errors = []
    warnings = []
    build_dir = pathlib.Path(args.build_dir)
    offloads = pathlib.Path(args.offloads)
    base_dir = offloads / "base-20261125/work2"
    pkg_dir = offloads / "pin-20261202-v2/packages"
    turn_sh = pathlib.Path.home() / "streamb-slots/turn.sh"
    lean_bin = base_dir / "toolchain/bin/lean"

    # 1. Directory, format, empty objects/
    if build_dir.is_symlink() or not build_dir.is_dir():
        errors.append(f"build_dir is not a real directory: {build_dir}")
    fmt_file = build_dir / ".format"
    if not fmt_file.is_file() or fmt_file.read_text(encoding="utf-8").strip() != "pin3":
        errors.append(f"Missing or non-pin3 .format file in {build_dir}")
    obj_dir = build_dir / "objects"
    if not obj_dir.is_dir():
        errors.append(f"Missing objects/ directory in {build_dir}")
    else:
        existing_oleans = list(obj_dir.rglob("*.olean"))
        if args.extended:
            # continued replay: objects/ must hold exactly what this replay compiled, with the recorded hashes
            walk = json.loads((build_dir / "walk.json").read_text(encoding="utf-8"))
            want = {build_dir / "objects" / (m.replace(".", "/") + ".olean"): walk["records"][m]["olean_sha256"] for m in walk["done"]}
            have = {x for x in (build_dir / "objects").rglob("*.olean")}
            bad = [str(x) for x in have & set(want) if x.is_symlink() or hashlib.sha256(x.read_bytes()).hexdigest() != want[x]]
            if have != set(want) or bad:
                errors.append(f"objects/ does not match walk.json: {len(have - set(want))} extra, {len(set(want) - have)} missing, {len(bad)} changed")
        elif existing_oleans:
            errors.append(f"objects/ is not empty: found {len(existing_oleans)} pre-existing .olean files")

    # 2. Disk space
    free_gib = shutil.disk_usage(build_dir if build_dir.exists() else offloads).free / (1024 ** 3)
    min_req = args.disk_floor_gib + args.estimated_need_gib
    if free_gib < min_req:
        errors.append(
            f"Insufficient free disk: {free_gib:.2f} GiB < floor {args.disk_floor_gib:.1f} + need {args.estimated_need_gib:.1f} = {min_req:.1f} GiB"
        )

    # 3. Admission script
    if not turn_sh.is_file():
        errors.append(f"Missing shared admission script: {turn_sh}")

    # 4. Lean toolchain and base library
    lean_ver = "unknown"
    if not lean_bin.is_file():
        errors.append(f"Missing Lean binary: {lean_bin}")
    else:
        r = subprocess.run([str(lean_bin), "--version"], capture_output=True, text=True)
        if r.returncode != 0:
            errors.append(f"Lean --version failed: {r.stderr.strip()}")
        else:
            lean_ver = r.stdout.strip()
    if not (base_dir / "aeneas-direct").is_dir():
        errors.append(f"Missing base aeneas-direct: {base_dir / 'aeneas-direct'}")

    # 5. plan.json and staged source hashes
    plan_file = build_dir / "plan.json"
    if not plan_file.is_file():
        errors.append(f"Missing plan.json in {build_dir}")
        mods = {}
    else:
        plan = json.loads(plan_file.read_text(encoding="utf-8"))
        if plan.get("format") != "pin3":
            errors.append(f"plan.json format is {plan.get('format')}, expected pin3")
        if plan.get("provisional") and not args.allow_provisional:
            errors.append("plan.json is marked PROVISIONAL; refusing final preflight")
        mods = plan.get("modules", {})
        src_dir = build_dir / "src"
        bad_hashes = []
        missing_src = []
        for mod, info in mods.items():
            f = src_dir / (mod.replace(".", "/") + ".lean")
            if not f.is_file():
                missing_src.append(mod)
            elif sha256_file(f) != info["sha256"]:
                bad_hashes.append(mod)
        if missing_src:
            errors.append(f"Missing staged source files: {len(missing_src)} (first: {missing_src[:5]})")
        if bad_hashes:
            errors.append(f"Staged source hash mismatches: {len(bad_hashes)} (first: {bad_hashes[:5]})")

        # 6. Pin package byte-for-byte equality
        if not pkg_dir.is_dir():
            errors.append(f"Missing host pin packages directory: {pkg_dir}")
        else:
            for pkg in PIN_PACKAGES:
                sums_file = pkg_dir / pkg / "SHA256SUMS"
                if not sums_file.is_file():
                    errors.append(f"Missing {sums_file}")
                    continue
                for line in sums_file.read_text(encoding="utf-8").splitlines():
                    line = line.strip()
                    if not line:
                        continue
                    h, rel = line.split()
                    mod = rel[len("src/") : -len(".lean")].replace("/", ".")
                    pkg_file = pkg_dir / pkg / rel
                    staged_file = src_dir / (mod.replace(".", "/") + ".lean")
                    if not pkg_file.is_file():
                        errors.append(f"Missing pin package file: {pkg_file}")
                    elif not staged_file.is_file():
                        errors.append(f"Pin emitted module not staged: {mod}")
                    else:
                        if pkg_file.read_bytes() != staged_file.read_bytes():
                            errors.append(f"Pin byte mismatch for {mod} against {pkg}/{rel}")
                        elif sha256_file(staged_file) != h:
                            errors.append(f"Pin SHA256SUMS mismatch for {mod}")

        # 7. Import closure and cycle check
        indeg = {}
        rev = collections.defaultdict(list)
        for mod, info in mods.items():
            deps = info.get("deps", [])
            for d in deps:
                if d not in mods:
                    errors.append(f"Missing dependency in plan.json: {mod} -> {d}")
                else:
                    rev[d].append(mod)
            indeg[mod] = len(deps)
        heap = [m for m, k in indeg.items() if k == 0]
        heapq.heapify(heap)
        seen = 0
        while heap:
            u = heapq.heappop(heap)
            seen += 1
            for v in rev[u]:
                indeg[v] -= 1
                if indeg[v] == 0:
                    heapq.heappush(heap, v)
        if seen != len(mods):
            errors.append(f"Import cycle in plan.json: ordered {seen} of {len(mods)}")

    # 8. systemd --user check
    if args.check_systemd:
        r = subprocess.run(["systemd-run", "--user", "--version"], capture_output=True, text=True)
        if r.returncode != 0:
            errors.append(f"systemd-run --user unavailable: {r.stderr.strip()}")

    print(f"Preflight summary for {build_dir}:")
    print(f"  lean: {lean_ver}")
    print(f"  free_disk_gib: {free_gib:.2f} (floor {args.disk_floor_gib:.1f}, estimated need {args.estimated_need_gib:.1f})")
    print(f"  modules: {len(mods)}")
    print(f"  errors: {len(errors)} | warnings: {len(warnings)}")
    for e in errors:
        print(f"  ERROR: {e}")
    for w in warnings:
        print(f"  WARN: {w}")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
