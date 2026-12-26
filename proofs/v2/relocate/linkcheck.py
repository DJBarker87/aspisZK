#!/usr/bin/env python3
"""Relative-link checker for the Markdown files of a tree.

  linkcheck.py TREE [--json FILE]

Checks every inline `[text](target)`, image `![alt](target)` and reference definition `[id]: target` outside fenced
code blocks and inline code.  URLs with a scheme are not checked.  A target must exist (file or directory) relative to the
file that contains it.  A fragment on a Markdown target must be a heading anchor in the GitHub style (or an `<a name>`
or `<a id>`), and a fragment `#L12` or `#L12-L30` on any file must lie within the file's line count.  Symbolic links
are not followed while collecting files, so `docs/v2-128 -> ../proofs/v2` is checked once, under `proofs/v2`.
Exit status 1 if any link is broken.
"""
from __future__ import annotations

import json
import os
import re
import sys
from pathlib import Path
from urllib.parse import unquote

SKIP_DIRS = {".git", "node_modules", "target"}
LINK = re.compile(r"(?<!\!)\[[^\]]*\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)|^\[[^\]]+\]:[ \t]*(\S+)", re.M)
IMG = re.compile(r"!\[[^\]]*\]\(([^)\s]+)\)")


def slug(h: str) -> str:
    h = re.sub(r"`", "", h)
    h = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", h)
    h = re.sub(r"[^\w\- ]", "", h.strip().lower(), flags=re.U)
    return h.replace(" ", "-")


class Checker:
    def __init__(self, root: Path):
        self.root = root.resolve()
        self._anchors: dict[Path, set[str]] = {}
        self._lines: dict[Path, int] = {}

    def markdown_files(self) -> list[Path]:
        out = []
        for dp, dn, fn in os.walk(self.root, followlinks=False):
            dn[:] = [d for d in dn if d not in SKIP_DIRS]
            out += [Path(dp) / f for f in fn if f.endswith(".md")]
        return sorted(out)

    def anchors(self, p: Path) -> set[str]:
        if p not in self._anchors:
            a: set[str] = set()
            seen: dict[str, int] = {}
            fence = False
            for line in p.read_text(errors="ignore").splitlines():
                if line.lstrip().startswith("```"):
                    fence = not fence
                    continue
                if fence:
                    continue
                m = re.match(r"#{1,6}\s+(.*?)\s*#*\s*$", line)
                if m:
                    s = slug(m.group(1))
                    n = seen.get(s, 0)
                    seen[s] = n + 1
                    a.add(s if n == 0 else f"{s}-{n}")
                a.update(re.findall(r'<a\s+(?:name|id)="([^"]+)"', line))
            self._anchors[p] = a
        return self._anchors[p]

    def lines(self, p: Path) -> int:
        if p not in self._lines:
            b = p.read_bytes()
            self._lines[p] = len(b.split(b"\n")) - (1 if b.endswith(b"\n") else 0)
        return self._lines[p]

    @staticmethod
    def body(text: str) -> str:
        out, fence = [], False
        for line in text.splitlines():
            if line.lstrip().startswith("```"):
                fence = not fence
                out.append("")
            else:
                out.append("" if fence else re.sub(r"`[^`]*`", "", line))
        return "\n".join(out)

    def resolve(self, md: Path, path: str) -> Path:
        if path.startswith("/"):
            return Path(os.path.normpath(self.root / path.lstrip("/")))
        return Path(os.path.normpath(md.parent / path))

    def check_file(self, md: Path) -> list[dict]:
        bad = []
        body = self.body(md.read_text(errors="ignore"))
        rel = md.relative_to(self.root).as_posix()
        for m in list(LINK.finditer(body)) + list(IMG.finditer(body)):
            t = next((g for g in m.groups() if g), None)
            if not t or re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*:", t):
                continue
            path, _, frag = t.partition("#")
            path = unquote(path)
            tgt = md if path == "" else self.resolve(md, path)
            if not tgt.exists():
                bad.append({"file": rel, "target": t, "problem": "missing"})
                continue
            if not frag:
                continue
            if re.fullmatch(r"L\d+(-L\d+)?", frag):
                if tgt.is_file() and int(re.findall(r"\d+", frag)[-1]) > self.lines(tgt):
                    bad.append({"file": rel, "target": t, "problem": f"line beyond {self.lines(tgt)}"})
            elif tgt.is_file() and tgt.suffix == ".md" and unquote(frag).lower() not in self.anchors(tgt):
                bad.append({"file": rel, "target": t, "problem": "anchor"})
        return bad

    def run(self) -> tuple[int, int, list[dict]]:
        files = self.markdown_files()
        bad = []
        total = 0
        for md in files:
            body = self.body(md.read_text(errors="ignore"))
            total += sum(1 for m in list(LINK.finditer(body)) + list(IMG.finditer(body))
                         if (next((g for g in m.groups() if g), "") and
                             not re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*:", next(g for g in m.groups() if g))))
            bad += self.check_file(md)
        return len(files), total, bad


def main() -> int:
    root = Path(sys.argv[1])
    c = Checker(root)
    nfiles, total, bad = c.run()
    for b in bad:
        print(f"{b['file']}: {b['target']} ({b['problem']})")
    print(f"{nfiles} Markdown files, {total} relative links, {len(bad)} broken")
    if "--json" in sys.argv:
        Path(sys.argv[sys.argv.index("--json") + 1]).write_text(json.dumps(bad, indent=1))
    return 1 if bad else 0


if __name__ == "__main__":
    raise SystemExit(main())
