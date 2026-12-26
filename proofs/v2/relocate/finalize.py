#!/usr/bin/env python3
"""Final steps of the main tree, called by relocate.py after the layout has been built.

1. Remove the entries of proofs/v2 listed in proofs-pruned.txt and the first-version documents listed in docs-removed.txt.
2. Install the top-level documents from main-docs/ (README.md, REVIEWERS.md, TRUST.md, docs/COVERAGE.md, docs/V1.md) and
   the index proofs/v2/README.md.
3. Repair relative links.  A link inside proofs/v2 that was written for the development layout (docs/v2-128/...) is
   re-resolved there and rewritten when the target exists in the main layout.  A link whose target does not exist in
   the tree is replaced by its text.  A fragment that matches no heading, or a line range beyond the end of the file, is
   dropped from the link.  Every change is recorded in proofs/v2/relocate/link-repairs.tsv.
"""
from __future__ import annotations

import os
import re
import shutil
from pathlib import Path

import linkcheck

HERE = Path(__file__).resolve().parent
MOVES = (("docs/v2-128/cli-wallet", "cli-wallet"), ("docs/v2-128/wallet/litesvm-rpc", "tools/litesvm-rpc"),
         ("docs/v2-128/hardening", "crates/aspis-v2-hardening"), ("docs/v2-128/indexer", "indexer"))
INSTALL = (("README.md", "README.md"), ("REVIEWERS.md", "REVIEWERS.md"), ("TRUST.md", "TRUST.md"),
           ("docs/COVERAGE.md", "docs/COVERAGE.md"), ("V1.md", "docs/V1.md"), ("proofs-v2-README.md", "proofs/v2/README.md"))


def names(path: Path) -> list[str]:
    return [ln.strip() for ln in path.read_text().splitlines() if ln.strip() and not ln.startswith("#")]


def remove(p: Path) -> None:
    if not (p.exists() or p.is_symlink()):
        raise SystemExit(f"finalize: {p} does not exist")
    shutil.rmtree(p) if p.is_dir() and not p.is_symlink() else p.unlink()


def dev_to_main(dev: str) -> str:
    """Map a path of the development layout to the main layout."""
    for a, b in MOVES:
        if dev == a or dev.startswith(a + "/"):
            return b + dev[len(a):]
    if dev == "docs/v2-128" or dev.startswith("docs/v2-128/"):
        return "proofs/v2" + dev[len("docs/v2-128"):]
    return dev


def candidate(out: Path, md: Path, path: str) -> Path | None:
    """A main-layout target for a link that was written for the development layout, if one exists."""
    rel = md.relative_to(out).as_posix()
    if not rel.startswith("proofs/v2/"):
        return None
    dev_file = "docs/v2-128/" + rel[len("proofs/v2/"):]
    dev_target = os.path.normpath(os.path.join(os.path.dirname(dev_file), path))
    t = out / dev_to_main(dev_target)
    return t if t.exists() else None


def run(out: Path) -> dict:
    stats = {}
    v2 = out / "proofs/v2"
    pruned = names(HERE / "proofs-pruned.txt")
    for n in pruned:
        remove(v2 / n)
    stats["pruned"] = len(pruned)
    gone = names(HERE / "docs-removed.txt")
    for n in gone:
        remove(out / "docs" / n)
    for src, dst in INSTALL:
        d = out / dst
        d.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(HERE / "main-docs" / src, d)
    # the sources of the installed documents are not part of the tree: their links are written for the installed locations
    shutil.rmtree(v2 / "relocate/main-docs", ignore_errors=True)

    repairs: list[tuple[str, str, str, str]] = []
    for _ in range(3):
        chk = linkcheck.Checker(out)
        bad = chk.run()[2]
        if not bad:
            break
        by_file: dict[str, list[dict]] = {}
        for b in bad:
            by_file.setdefault(b["file"], []).append(b)
        for rel, items in by_file.items():
            md = out / rel
            text = md.read_text()
            for b in items:
                t = b["target"]
                path, _, frag = t.partition("#")
                new_markup, how = None, ""
                if b["problem"] == "missing":
                    c = candidate(out, md, path) if path else None
                    if c is not None:
                        newpath = os.path.relpath(c, md.parent)
                        if c.is_dir():
                            newpath += "/"
                        new_t = newpath + ("#" + frag if frag else "")
                        how = "retargeted"
                        new_markup = ("target", new_t)
                    else:
                        how = "unlinked"
                        new_markup = ("unlink", None)
                else:
                    how = "fragment dropped"
                    new_markup = ("target", path)
                # replace every occurrence of this exact link target
                if new_markup[0] == "target":
                    new_text = text.replace("](" + t + ")", "](" + new_markup[1] + ")")
                    new_text = re.sub(r"(?m)^(\[[^\]]+\]:[ \t]*)" + re.escape(t) + r"(\s*)$", lambda m: m.group(1) + new_markup[1] + m.group(2), new_text)
                else:
                    new_text = re.sub(r"\[([^\]]*)\]\(" + re.escape(t) + r"(?:\s+\"[^\"]*\")?\)", r"\1", text)
                    new_text = re.sub(r"(?m)^\[[^\]]+\]:[ \t]*" + re.escape(t) + r"[ \t]*\n", "", new_text)
                if new_text != text:
                    text = new_text
                    repairs.append((rel, t, how, new_markup[1] or ""))
            md.write_text(text)
    rest = linkcheck.Checker(out).run()[2]
    if rest:
        raise SystemExit("finalize: links still broken: " + repr(rest[:5]))
    stats["repairs"] = len(repairs)
    (v2 / "relocate/link-repairs.tsv").write_text(
        "# file\ttarget as written\trepair\tnew target\n" + "".join("\t".join(r) + "\n" for r in sorted(repairs)))
    return stats
