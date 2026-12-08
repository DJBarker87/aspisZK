#!/usr/bin/env python3
"""Verify or mechanically re-extract every quoted ```lean block in OWNER-APPROVAL-LIST.md.

Every ```lean fenced code block in OWNER-APPROVAL-LIST.md must be immediately preceded
(within 2 non-empty lines) by a backticked citation of the form:
  `path/to/File.lean:START-END`
or (for historical git records):
  `<commit>:path/to/File.lean:START-END`

Usage:
  python3 check_owner_approval_quotes.py [--check] [path/to/OWNER-APPROVAL-LIST.md]
  python3 check_owner_approval_quotes.py --update  [path/to/OWNER-APPROVAL-LIST.md]

Exits 0 iff every quoted Lean block matches its cited source lines character-for-character.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys

CITATION_RE = re.compile(r"`(?:([0-9a-f]{7,40}):)?([^`:\s]+\.lean):(\d+)-(\d+)`")
CROSS_MD_CITATION_RE = re.compile(r"`([0-9a-f]{7,40}):([^`:\s]+\.md):(\d+)-(\d+)`")
ROW_TAG_RE = re.compile(r"\b(B-\d+)\b")


def find_repo_root(start: pathlib.Path) -> pathlib.Path:
    cur = start.resolve()
    for parent in [cur, *cur.parents]:
        if (parent / ".git").exists():
            return parent
    raise RuntimeError(f"Could not find .git root above {start}")


def read_cited_lines(
    repo_root: pathlib.Path, commit: str | None, rel_path: str, start: int, end: int
) -> list[str]:
    if start < 1 or end < start:
        raise ValueError(f"Invalid line range {start}-{end} for {rel_path}")
    if commit is None:
        full_path = repo_root / rel_path
        if not full_path.is_file():
            raise FileNotFoundError(f"Cited file not found: {rel_path}")
        all_lines = full_path.read_text(encoding="utf-8").splitlines(keepends=True)
    else:
        proc = subprocess.run(
            ["git", "-C", str(repo_root), "show", f"{commit}:{rel_path}"],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode != 0:
            raise FileNotFoundError(
                f"git show {commit}:{rel_path} failed: {proc.stderr.strip()}"
            )
        all_lines = proc.stdout.splitlines(keepends=True)
    if end > len(all_lines):
        raise ValueError(
            f"Line range {start}-{end} exceeds length {len(all_lines)} of {rel_path}"
        )
    sliced = all_lines[start - 1 : end]
    if sliced and not sliced[-1].endswith("\n"):
        sliced[-1] += "\n"
    return sliced


def find_citation(lines: list[str], fence_idx: int) -> tuple[str | None, str, int, int] | None:
    checked = 0
    idx = fence_idx - 1
    while idx >= 0 and checked < 2:
        text = lines[idx].strip()
        if text:
            checked += 1
            matches = list(CITATION_RE.finditer(text))
            if matches:
                m = matches[-1]
                return m.group(1), m.group(2), int(m.group(3)), int(m.group(4))
        idx -= 1
    return None


def read_git_file(repo_root: pathlib.Path, commit: str, rel_path: str) -> list[str]:
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "show", f"{commit}:{rel_path}"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise FileNotFoundError(
            f"git show {commit}:{rel_path} failed: {proc.stderr.strip()}"
        )
    return proc.stdout.splitlines(keepends=True)


def verify_cross_version_citations(
    lines: list[str], repo_root: pathlib.Path
) -> tuple[int, int, list[str]]:
    """Verify every `<commit>:<path>.md:<start>-<end>` citation contains the row heading and Lean block."""
    cache: dict[tuple[str, str], list[str]] = {}
    errors: list[str] = []
    total = 0
    matched = 0
    current_heading = ""

    for idx, line in enumerate(lines):
        if line.startswith("### "):
            current_heading = line
        for m in CROSS_MD_CITATION_RE.finditer(line):
            total += 1
            commit, rel_path, start_s, end_s = m.groups()
            start, end = int(start_s), int(end_s)
            label = f"{commit}:{rel_path}:{start}-{end}"
            key = (commit, rel_path)
            try:
                if key not in cache:
                    cache[key] = read_git_file(repo_root, commit, rel_path)
                all_lines = cache[key]
            except Exception as exc:
                errors.append(f"Line {idx + 1} ({label}): {exc}")
                continue

            if start < 1 or end < start or end > len(all_lines):
                errors.append(
                    f"Line {idx + 1} ({label}): invalid range (file has {len(all_lines)} lines)"
                )
                continue

            sliced = all_lines[start - 1 : end]
            if not any(s.strip() for s in sliced):
                errors.append(f"Line {idx + 1} ({label}): cited range is blank")
                continue

            if rel_path.endswith("OWNER-APPROVAL-LIST.md"):
                first_line = sliced[0].strip()
                if not first_line.startswith("### "):
                    errors.append(
                        f"Line {idx + 1} ({label}): range does not start at a row heading (got {first_line!r})"
                    )
                    continue

                row_tags = ROW_TAG_RE.findall(line) or ROW_TAG_RE.findall(current_heading)
                if row_tags:
                    expected_prefix = f"### {row_tags[0]}."
                    if not first_line.startswith(expected_prefix):
                        errors.append(
                            f"Line {idx + 1} ({label}): expected heading {expected_prefix!r}, got {first_line!r}"
                        )
                        continue

                # Find end of this row's section in the historical file (before next ### or ## heading).
                sec_end = len(all_lines)
                for k in range(start, len(all_lines)):
                    if all_lines[k].startswith("### ") or all_lines[k].startswith("## "):
                        sec_end = k
                        break
                if end > sec_end:
                    errors.append(
                        f"Line {idx + 1} ({label}): range extends past row section end (line {sec_end})"
                    )
                    continue

                # If the row section in the historical file has a ```lean block, verify the cited range contains it.
                sec_lines = all_lines[start - 1 : sec_end]
                lean_open = next(
                    (i for i, s in enumerate(sec_lines) if s.strip() == "```lean"), None
                )
                if lean_open is not None:
                    lean_close = next(
                        (
                            i
                            for i in range(lean_open + 1, len(sec_lines))
                            if sec_lines[i].strip() == "```"
                        ),
                        None,
                    )
                    if lean_close is None or (start - 1 + lean_close + 1) > end:
                        errors.append(
                            f"Line {idx + 1} ({label}): range omits part of the row's ```lean block"
                        )
                        continue

            matched += 1

    return matched, total, errors


def process_document(doc_path: pathlib.Path, repo_root: pathlib.Path, update: bool) -> int:
    lines = doc_path.read_text(encoding="utf-8").splitlines(keepends=True)
    out: list[str] = []
    i = 0
    total = 0
    matched = 0
    errors: list[str] = []

    while i < len(lines):
        line = lines[i]
        stripped = line.lstrip(" ")
        if stripped.startswith("```lean") and stripped.strip() == "```lean":
            total += 1
            indent = " " * (len(line) - len(stripped))
            j = i + 1
            while j < len(lines) and lines[j].strip() != "```":
                j += 1
            if j >= len(lines):
                errors.append(f"Line {i + 1}: unclosed ```lean fence")
                out.extend(lines[i:])
                break

            cit = find_citation(lines, i)
            if cit is None:
                errors.append(f"Line {i + 1}: missing `file.lean:start-end` citation above ```lean block")
                out.extend(lines[i : j + 1])
                i = j + 1
                continue

            commit, rel_path, start, end = cit
            label = f"{commit}:{rel_path}:{start}-{end}" if commit else f"{rel_path}:{start}-{end}"
            try:
                expected_raw = read_cited_lines(repo_root, commit, rel_path, start, end)
            except Exception as exc:
                errors.append(f"Line {i + 1} ({label}): {exc}")
                out.extend(lines[i : j + 1])
                i = j + 1
                continue

            expected_indented = [
                (indent + s if s.strip() else "\n") for s in expected_raw
            ]
            actual = lines[i + 1 : j]

            if actual == expected_indented:
                matched += 1
                out.extend(lines[i : j + 1])
            elif update:
                matched += 1
                out.append(line)
                out.extend(expected_indented)
                out.append(lines[j])
            else:
                errors.append(
                    f"Line {i + 1} ({label}): quoted Lean text does not match source "
                    f"(expected {len(expected_indented)} lines, found {len(actual)} lines)"
                )
                out.extend(lines[i : j + 1])
            i = j + 1
        else:
            out.append(line)
            i += 1

    cv_matched, cv_total, cv_errors = verify_cross_version_citations(lines, repo_root)
    errors.extend(cv_errors)

    if errors:
        for err in errors:
            print(f"ERROR: {err}", file=sys.stderr)
        print(
            f"FAIL: {matched}/{total} Lean blocks, {cv_matched}/{cv_total} cross-version citations matched.",
            file=sys.stderr,
        )
        return 1

    if update:
        doc_path.write_text("".join(out), encoding="utf-8")
        print(
            f"UPDATED: {matched}/{total} Lean blocks re-extracted; "
            f"{cv_matched}/{cv_total} cross-version citations verified."
        )
    else:
        print(
            f"OK: {matched}/{total} Lean blocks and "
            f"{cv_matched}/{cv_total} cross-version citations match their cited sources and line ranges."
        )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--update",
        action="store_true",
        help="Re-extract all quoted Lean blocks from their cited source files and rewrite the markdown.",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Check all quoted Lean blocks against their cited source files (default).",
    )
    parser.add_argument(
        "doc",
        nargs="?",
        default=str(pathlib.Path(__file__).resolve().parent / "OWNER-APPROVAL-LIST.md"),
        help="Path to OWNER-APPROVAL-LIST.md",
    )
    args = parser.parse_args()
    doc_path = pathlib.Path(args.doc).resolve()
    repo_root = find_repo_root(doc_path.parent)
    return process_document(doc_path, repo_root, update=args.update)


if __name__ == "__main__":
    raise SystemExit(main())
