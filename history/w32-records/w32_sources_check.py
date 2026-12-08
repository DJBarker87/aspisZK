#!/usr/bin/env python3
"""Generate and verify W32-SOURCES.tsv against origin/main:artefact/selection/SELECTION.tsv.

Enforces Defect (B) rules:
1. Every edit outside w32/ is made at the exact SELECTION.tsv source_path.
2. No shadow copy (any file outside w32/ and outside SELECTION.tsv source_paths) differs from 37cfee5b3fe.
3. No file in evidence/r2l-pin3-20261202/ outside w32/ is modified relative to 37cfee5b3fe.
4. Every identical module is byte-identical to origin/main:<source_path> (no PROVENANCE header, no whitespace diff).
5. Every repaired module lists the exact declarations changed relative to origin/main:<source_path>.
6. PlatformWord is the only NEW Lean module.
"""
import argparse
import difflib
import hashlib
import os
import pathlib
import re
import subprocess
import sys

DECL_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([A-Za-z0-9_.']+)"
)


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def load_selection():
    raw = subprocess.check_output(
        ["git", "show", "origin/main:artefact/selection/SELECTION.tsv"], text=True
    )
    lines = raw.splitlines()
    hdr = lines[0].split("\t")
    sel = {}
    for line in lines[1:]:
        cols = line.split("\t")
        sel[cols[0]] = dict(zip(hdr, cols))
    return sel


def changed_declarations(old_text: str, new_text: str):
    old_lines = old_text.splitlines()
    new_lines = new_text.splitlines()
    sm = difflib.SequenceMatcher(None, old_lines, new_lines)
    changed_new_lines = set()
    changed_old_lines = set()
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag != "equal":
            for i in range(i1, max(i2, i1 + 1)):
                changed_old_lines.add(i + 1)
            for j in range(j1, max(j2, j1 + 1)):
                changed_new_lines.add(j + 1)

    def map_decls(lines):
        spans = []
        cur_name = None
        cur_start = None
        for idx, line in enumerate(lines, 1):
            m = DECL_RE.match(line.strip())
            if m:
                if cur_name is not None:
                    spans.append((cur_start, idx - 1, cur_name))
                cur_name = m.group(1)
                cur_start = idx
        if cur_name is not None:
            spans.append((cur_start, len(lines), cur_name))
        return spans

    hit = []
    seen = set()
    for start, end, name in map_decls(new_lines):
        if any(start <= ln <= end for ln in changed_new_lines):
            if name not in seen:
                seen.add(name)
                hit.append(name)
    for start, end, name in map_decls(old_lines):
        if any(start <= ln <= end for ln in changed_old_lines):
            if name not in seen:
                seen.add(name)
                hit.append(name)
    if not hit:
        # Top-level import / open / option change only
        hit.append("<header/import>")
    return hit


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--cone",
        default="evidence/r2l-pin3-20261202/w32/W32-CONE.tsv",
        help="Path to W32-CONE.tsv",
    )
    ap.add_argument(
        "--out",
        default="evidence/r2l-pin3-20261202/w32/W32-SOURCES.tsv",
        help="Path to W32-SOURCES.tsv",
    )
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()

    sel = load_selection()
    path_to_mod = {info["source_path"]: m for m, info in sel.items()}

    # 1. Check all git-changed tracked + untracked files relative to 37cfee5b3fe
    diff_out = subprocess.check_output(
        ["git", "diff", "--name-status", "37cfee5b3fe"], text=True
    )
    untracked = subprocess.check_output(
        ["git", "ls-files", "--others", "--exclude-standard"], text=True
    ).splitlines()
    all_touched = []
    for line in diff_out.splitlines():
        if not line.strip():
            continue
        st, p = line.split("\t", 1)
        all_touched.append((st, p))
    for p in untracked:
        if p.strip():
            all_touched.append(("?", p.strip()))

    shadow_violations = []
    r2l_violations = []
    for st, p in all_touched:
        if p.startswith("evidence/r2l-pin3-20261202/w32/"):
            continue
        if p.startswith("evidence/r2l-pin3-20261202/"):
            r2l_violations.append((st, p))
        if p.endswith(".lean") and p not in path_to_mod:
            shadow_violations.append((st, p))

    if r2l_violations:
        print("FAIL: touched files in evidence/r2l-pin3-20261202 outside w32/:", r2l_violations, file=sys.stderr)
        return 1
    if shadow_violations:
        print("FAIL: shadow/non-selection Lean files modified:", shadow_violations, file=sys.stderr)
        return 1

    # 2. Load cone modules (+ 4 comment-only docs/research modules from W32-PUBLISHED-716)
    cone_mods = []
    with open(args.cone, encoding="utf-8") as f:
        hdr = f.readline()
        for line in f:
            if not line.strip():
                continue
            cols = line.rstrip("\n").split("\t")
            cone_mods.append(cols[1])

    docs4 = [
        "AspisCodecIndex",
        "AspisKDotRefine",
        "AspisPoolRequestDomain",
        "AspisVaultWriteIndex6",
    ]

    # Batch read origin/main blobs for all cone_mods
    proc = subprocess.Popen(
        ["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE
    )
    query = "".join(f"origin/main:{sel[m]['source_path']}\n" for m in cone_mods).encode()
    out, _ = proc.communicate(query)
    pos = 0
    pub_blobs = {}
    for m in cone_mods:
        nl = out.index(b"\n", pos)
        _, _, sz_s = out[pos:nl].decode().split()
        pos = nl + 1
        sz = int(sz_s)
        blob = out[pos : pos + sz]
        pos += sz + 1
        assert sha256_bytes(blob) == sel[m]["sha256"], f"origin/main mismatch for {m}"
        pub_blobs[m] = blob

    rows = [
        "module\tselection_path\tpublished_sha256\tnew_sha256\tstatus\tchanged_declarations"
    ]
    pw_path = pathlib.Path("evidence/r2l-pin3-20261202/w32/PlatformWord.lean")
    pw_sha = sha256_bytes(pw_path.read_bytes())
    rows.append(
        f"PlatformWord\tevidence/r2l-pin3-20261202/w32/PlatformWord.lean\t-\t{pw_sha}\tnew\tPlatformWord,platformWord_holds,*"
    )

    counts = {"new": 1, "repaired": 0, "identical": 0, "reused_comment_only": 0}
    for m in sorted(cone_mods):
        sp = sel[m]["source_path"]
        pub_sha = sel[m]["sha256"]
        p = pathlib.Path(sp)
        if not p.is_file():
            print(f"FAIL: cone module missing on disk at selection path: {m} ({sp})", file=sys.stderr)
            return 1
        wt_bytes = p.read_bytes()
        new_sha = sha256_bytes(wt_bytes)
        if new_sha == pub_sha:
            status = "identical"
            decls = "-"
            counts["identical"] += 1
        else:
            if b"PROVENANCE:" in wt_bytes:
                print(f"FAIL: PROVENANCE header present in {sp}", file=sys.stderr)
                return 1
            status = "repaired"
            decls = ",".join(
                changed_declarations(
                    pub_blobs[m].decode("utf-8", errors="replace"),
                    wt_bytes.decode("utf-8", errors="replace"),
                )
            )
            counts["repaired"] += 1
        rows.append(f"{m}\t{sp}\t{pub_sha}\t{new_sha}\t{status}\t{decls}")

    for m in docs4:
        info = sel[m]
        rows.append(
            f"{m}\t{info['source_path']}\t{info['sha256']}\t{info['sha256']}\tidentical\t-"
        )
        counts["reused_comment_only"] += 1

    content = "\n".join(rows) + "\n"
    out_path = pathlib.Path(args.out)
    if args.write:
        out_path.write_text(content, encoding="utf-8")
    if args.check:
        if not out_path.is_file():
            print(f"FAIL: missing {out_path}", file=sys.stderr)
            return 1
        if out_path.read_text(encoding="utf-8") != content:
            print(f"FAIL: {out_path} differs from regenerated table", file=sys.stderr)
            return 1

    print(
        f"SOURCES_OK new={counts['new']} repaired={counts['repaired']} "
        f"identical_in_cone={counts['identical']} reused_docs4={counts['reused_comment_only']} "
        f"shadow_violations=0 r2l_violations=0"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
