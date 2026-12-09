#!/usr/bin/env python3
"""Seed or extend OFFLOADS/pn-joint-20261208/objects via hard links with strict duplicate check."""
import argparse
import os
import pathlib
import sys

SKIP_NAMES = {".format", "SHA256SUMS", ".sealed"}


def collect_object_files(root: pathlib.Path):
    files = []
    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(root)
        if rel.name in SKIP_NAMES:
            continue
        files.append((rel, p))
    return files


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dest", required=True, help="Destination objects directory")
    ap.add_argument("--source", action="append", required=True, help="Source objects directory (repeatable)")
    ap.add_argument("--format-str", default="pin3")
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()

    dest = pathlib.Path(args.dest).resolve()
    sources = [pathlib.Path(s).resolve() for s in args.source]

    seen = {}
    duplicates = []

    # Check existing files in dest first
    if dest.exists():
        for rel, p in collect_object_files(dest):
            seen[rel] = ("EXISTING_DEST", p)

    source_lists = []
    for s in sources:
        if not s.is_dir():
            sys.exit(f"ERROR: source directory not found: {s.name}")
        items = collect_object_files(s)
        source_lists.append((s, items))
        for rel, p in items:
            if rel in seen:
                duplicates.append((str(rel), str(seen[rel][0]), str(s.parent.name + "/" + s.name)))
            else:
                seen[rel] = (s.parent.name + "/" + s.name, p)

    if duplicates:
        print(f"DUPLICATES_FOUND={len(duplicates)}")
        for rel, src1, src2 in duplicates[:50]:
            print(f"  DUP: {rel} in {src1} AND {src2}")
        print("SEED_VERDICT=FAILED_DUPLICATES")
        return 1

    if args.dry_run:
        for s, items in source_lists:
            olean_cnt = sum(1 for rel, _ in items if rel.suffix == ".olean")
            print(f"DRY_RUN SOURCE {s.parent.name}/{s.name}: total_files={len(items)} olean={olean_cnt}")
        print("SEED_VERDICT=DRY_RUN_OK")
        return 0

    dest.mkdir(parents=True, exist_ok=True)
    linked_total = 0
    for s, items in source_lists:
        olean_cnt = 0
        for rel, src_p in items:
            dst_p = dest / rel
            dst_p.parent.mkdir(parents=True, exist_ok=True)
            os.link(src_p, dst_p)
            linked_total += 1
            if rel.suffix == ".olean":
                olean_cnt += 1
        print(f"LINKED {s.parent.name}/{s.name}: total_files={len(items)} olean={olean_cnt}")

    fmt_file = dest / ".format"
    if not fmt_file.exists():
        fmt_file.write_text(args.format_str + "\n", encoding="utf-8")

    all_dest = collect_object_files(dest)
    all_olean = sum(1 for rel, _ in all_dest if rel.suffix == ".olean")
    print(f"DEST_TOTAL_FILES={len(all_dest)} DEST_OLEAN={all_olean} NEWLY_LINKED={linked_total}")
    print("SEED_VERDICT=OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
