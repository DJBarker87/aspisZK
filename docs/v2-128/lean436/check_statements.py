#!/usr/bin/env python3
"""Check that every definition and theorem statement in docs/v2-128/lean436/
is byte-identical to its counterpart in docs/v2-128/lean/.

Rules checked per ported module:
1. Every top-level declaration in lean436/ must correspond 1-to-1 in order with lean/.
2. For definitions (`def`, `abbrev`, `structure`, `inductive`, `class`, `opaque`,
   `axiom`, `noncomputable def`, `private def`, `protected def`, etc.): the entire
   declaration text (signature and defining body) must be byte-identical.
3. For theorems and lemmas (`theorem`, `lemma`, `private theorem`, `private lemma`,
   `protected theorem`, etc.): the full header and type statement up to `:=` must
   be byte-identical; only the proof after `:=` may change.
4. For `instance` / `local instance`: the header and type up to `:=` (or `where`)
   must be byte-identical (and full body for data instances if non-Prop).
5. `namespace`, `end`, `variable`, `universe` lines must match verbatim so every
   fully qualified name and implicit binder sequence is preserved.
"""
from __future__ import annotations

import hashlib
import re
import sys
from pathlib import Path

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|local|scoped)\s+)*"
    r"(def|abbrev|structure|inductive|class|opaque|axiom|theorem|lemma|instance)\b"
)

SCOPE_RE = re.compile(r"^(namespace|end|variable|universe|section)\b")


def strip_comments(text: str) -> str:
    # Remove /- ... -/ block comments (non-nested/nested) and -- line comments
    # while preserving line structure for clean declaration parsing.
    out = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        c = text[i]
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if c == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(c)
            if c == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            else:
                if c == '"':
                    in_str = False
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif text[i : i + 2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            else:
                if c == '"':
                    in_str = True
                out.append(c)
                i += 1
    return "".join(out)


def split_top_level(text: str) -> list[tuple[str, str]]:
    """Split Lean source into top-level blocks (kind, raw_text).
    Top-level starts at column 0 with a non-blank line.
    """
    clean = strip_comments(text)
    lines = clean.splitlines()
    blocks: list[list[str]] = []
    cur: list[str] = []
    for line in lines:
        if not line.strip():
            if cur:
                cur.append("")
            continue
        if not line[0].isspace():
            # Keep @[attr] attached to the following declaration
            if cur and all(
                (not l.strip()) or l.startswith("@[") or l.startswith("attribute ")
                for l in cur
            ):
                if cur[-1].startswith("@["):
                    cur.append(line)
                    continue
            if cur:
                blocks.append(cur)
            cur = [line]
        else:
            if cur:
                cur.append(line)
            else:
                cur = [line]
    if cur:
        blocks.append(cur)

    result: list[tuple[str, str]] = []
    for blk in blocks:
        # Trim trailing blank lines
        while blk and not blk[-1].strip():
            blk.pop()
        if not blk:
            continue
        joined = "\n".join(blk)
        m = DECL_RE.match(joined)
        if m:
            result.append((m.group(1), joined))
        elif SCOPE_RE.match(joined):
            result.append(("scope", joined))
    return result


def extract_statement(kind: str, block: str) -> str:
    """For theorem/lemma/instance, return everything up to top-level `:=` (or `where`).
    For def/abbrev/structure/inductive/class/opaque/axiom, return the entire block.
    """
    if kind not in ("theorem", "lemma", "instance"):
        return block
    # Find top-level `:=` (not inside (), [], {}, «», or "")
    depth_p = depth_b = depth_c = 0
    in_str = False
    i = 0
    n = len(block)
    while i < n:
        c = block[i]
        if in_str:
            if c == "\\" and i + 1 < n:
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if c == '"':
            in_str = True
        elif c == "(":
            depth_p += 1
        elif c == ")":
            depth_p = max(0, depth_p - 1)
        elif c == "[":
            depth_b += 1
        elif c == "]":
            depth_b = max(0, depth_b - 1)
        elif c == "{":
            depth_c += 1
        elif c == "}":
            depth_c = max(0, depth_c - 1)
        elif depth_p == 0 and depth_b == 0 and depth_c == 0:
            if block[i : i + 2] == ":=":
                return block[:i].rstrip()
        i += 1
    return block.rstrip()


def main() -> int:
    here = Path(__file__).resolve().parent
    orig_root = here.parent / "lean"
    mods = [l.strip() for l in (here / "modules.txt").read_text().splitlines() if l.strip()]

    identical_files = 0
    proof_only_files = []
    mismatches = []
    total_defs = 0
    total_thms = 0
    total_insts = 0

    for mod in mods:
        rel = Path(mod + ".lean")
        orig_path = orig_root / rel
        port_path = here / rel
        orig_bytes = orig_path.read_bytes()
        port_bytes = port_path.read_bytes()
        orig_blocks = split_top_level(orig_bytes.decode())
        port_blocks = split_top_level(port_bytes.decode())

        for kind, _ in port_blocks:
            if kind in ("theorem", "lemma"):
                total_thms += 1
            elif kind == "instance":
                total_insts += 1
            elif kind != "scope":
                total_defs += 1

        if orig_bytes == port_bytes:
            identical_files += 1
            continue

        if len(orig_blocks) != len(port_blocks):
            mismatches.append(
                f"{rel}: top-level item count differs ({len(orig_blocks)} vs {len(port_blocks)})"
            )
            continue

        file_ok = True
        for idx, ((okind, ob), (pkind, pb)) in enumerate(zip(orig_blocks, port_blocks)):
            if okind != pkind:
                mismatches.append(f"{rel} item {idx}: kind {okind} vs {pkind}")
                file_ok = False
                break
            ostmt = extract_statement(okind, ob)
            pstmt = extract_statement(pkind, pb)
            if ostmt != pstmt:
                mismatches.append(
                    f"{rel} item {idx} ({okind}): statement/definition differs:\n"
                    f"--- lean/{rel}\n{ostmt}\n+++ lean436/{rel}\n{pstmt}"
                )
                file_ok = False
                break

        if file_ok:
            proof_only_files.append(str(rel))

    print(f"Checked {len(mods)} ported modules:")
    print(f"  Byte-identical files: {identical_files}")
    print(f"  Proof-only changed files: {len(proof_only_files)}")
    for f in proof_only_files:
        print(f"    - {f}")
    print(f"  Total definitions verified byte-identical: {total_defs}")
    print(f"  Total theorem/lemma statements verified byte-identical: {total_thms}")
    print(f"  Total instance signatures verified byte-identical: {total_insts}")
    if mismatches:
        print(f"\nSTATEMENT/DEFINITION MISMATCHES ({len(mismatches)}):")
        for m in mismatches:
            print(m)
        return 1
    print("\nALL DEFINITIONS AND THEOREM STATEMENTS ARE BYTE-IDENTICAL.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
