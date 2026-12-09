#!/usr/bin/env python3
"""Sync Lean source files from the worktree to OFFLOADS/pn-joint-20261208/src/."""
import argparse
import io
import json
import os
import pathlib
import subprocess
import sys
import tarfile


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--closure-json", default="tools/pnjoint/pnjoint_closure.json")
    ap.add_argument("--host-file", default=os.environ.get("PNJOINT_HOST_FILE", ""))
    ap.add_argument("modules", nargs="*", help="Specific modules to sync (default: all in-scope uncompiled)")
    args = ap.parse_args()
    if not args.host_file:
        sys.exit("ERROR: provide --host-file or PNJOINT_HOST_FILE")

    cl = json.load(open(args.closure_json, encoding="utf-8"))
    tip_paths = cl["tip_paths"]
    if args.modules:
        mods = args.modules
    else:
        mods = cl["order"]

    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as tf:
        for m in mods:
            tp = pathlib.Path(tip_paths[m])
            arcname = "/".join(m.split(".")) + ".lean"
            tf.add(tp, arcname=arcname)

    dest = pathlib.Path(args.host_file).read_text(encoding="utf-8").strip()
    p = subprocess.run(
        ["ssh", dest, "mkdir -p ~/project-offloads/pn-joint-20261208/src && tar -xf - -C ~/project-offloads/pn-joint-20261208/src"],
        input=buf.getvalue(),
        capture_output=True,
    )
    if p.returncode != 0:
        sys.stderr.write(p.stderr.decode("utf-8", "replace"))
        sys.exit(p.returncode)
    print(f"Synced {len(mods)} source file(s) to OFFLOADS/pn-joint-20261208/src/")


if __name__ == "__main__":
    sys.exit(main())
