#!/usr/bin/env python3
"""List declarations in Lean lane directories that directly consume the platform
word-width hypothesis (versus pass-through forwarders that compile unchanged).

Usage:
  python3 evidence/r2l-pin3-20261202/w32/w32_direct_uses.py [--all] [--tsv] <dir_or_file>...

Categories:
  DEFINE         Defines a 64-bit platform alias (`System.Platform.numBits = 64`)
  TIGHTEN_STMT   Declaration statement itself asserts a 64-bit-only fact (e.g. `< 2^64` on Usize, `numBits = 64`)
  DIRECT         Proof body directly consumes the platform parameter (`simp [..., platform]`, `rw`, `:= platform`, `2^64`, etc.)
  FORWARD        Only forwards the platform parameter to callees (compiles unchanged)
"""
import argparse, pathlib, re, sys

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|instance)\s+([^\s:({\[=]+)"
)
PLAT_TYPE_RE = re.compile(
    r"\b(?:I1\.PlatformWord64|PVSim\.SourceGuard\.PlatformWord64|PVGuard\.Word64|"
    r"PlatformWord64|Platform64|Word64)\b|System\.Platform\.numBits\s*=\s*64"
)
PARAM_RE = re.compile(
    r"\(\s*([A-Za-z_][A-Za-z0-9_']*)\s*:\s*"
    r"(?:I1\.PlatformWord64|PVSim\.SourceGuard\.PlatformWord64|PVGuard\.Word64|"
    r"PlatformWord64|Platform64|Word64|System\.Platform\.numBits\s*=\s*64)\s*\)"
)


def strip_line_comment(s: str) -> str:
    idx = s.find("--")
    return s[:idx] if idx >= 0 else s


def split_declarations(lines):
    decls = []
    cur = None
    in_block = 0
    for lineno, raw in enumerate(lines, 1):
        s = raw.strip()
        if in_block:
            in_block = max(0, in_block + s.count("/-") - s.count("-/"))
            if cur is not None:
                cur["lines"].append((lineno, raw))
            continue
        if s.startswith("/-"):
            in_block = max(0, s.count("/-") - s.count("-/"))
            if cur is not None:
                cur["lines"].append((lineno, raw))
            continue
        m = DECL_RE.match(raw)
        if m:
            if cur is not None:
                decls.append(cur)
            cur = {"kind": m.group(1), "name": m.group(2), "line": lineno, "lines": [(lineno, raw)]}
        elif cur is not None:
            cur["lines"].append((lineno, raw))
    if cur is not None:
        decls.append(cur)
    return decls


def split_header_body(decl_lines):
    header, body = [], []
    in_body = False
    for ln, raw in decl_lines:
        clean = strip_line_comment(raw)
        if not in_body and ":=" in clean:
            idx = clean.index(":=")
            header.append((ln, clean[:idx]))
            body.append((ln, clean[idx + 2:]))
            in_body = True
        elif not in_body:
            header.append((ln, clean))
        else:
            body.append((ln, clean))
    return header, body


def classify_decl(decl):
    header, body = split_header_body(decl["lines"])
    hdr_txt = "\n".join(s for _, s in header)
    body_txt = "\n".join(s for _, s in body)
    full_txt = hdr_txt + "\n" + body_txt

    if decl["kind"] in ("abbrev", "def") and re.search(r"System\.Platform\.numBits\s*=\s*64", body_txt):
        if "System.Platform.numBits = 32 ∨ System.Platform.numBits = 64" in body_txt:
            return None, ""
        return "DEFINE", "defines System.Platform.numBits = 64"

    has_plat_hdr = bool(PLAT_TYPE_RE.search(hdr_txt))
    has_plat_body = bool(re.search(r"System\.Platform\.numBits\s*=\s*64", body_txt))
    if not has_plat_hdr and not has_plat_body:
        return None, ""

    params = PARAM_RE.findall(hdr_txt)
    # Check statement for 64-bit-only bounds on Usize / numBits = 64
    if re.search(r"System\.Platform\.numBits\s*=\s*64", hdr_txt) and not params:
        return "TIGHTEN_STMT", "conclusion/stmt mentions numBits = 64"
    # Check if conclusion (after last param) asserts numBits = 64 or Usize.size = 2^64 or < 2^64
    if re.search(r"(?:Usize\.size|UScalar\.size\s+\.Usize|Usize\.numBits|UScalarTy\.Usize\.numBits|System\.Platform\.numBits)\s*=\s*(?:64|2\s*\^\s*64|18446744073709551616)", hdr_txt):
        return "TIGHTEN_STMT", "statement equates Usize width/size to 64/2^64"
    if re.search(r"\bUsize\b", hdr_txt) and re.search(r"2\s*\^\s*64|18446744073709551616|%\s*2\s*\^\s*64", hdr_txt):
        return "TIGHTEN_STMT", "statement uses 2^64 bound on Usize"
    if re.search(r"wrapping_sh[lr]|<<<|>>>", hdr_txt) and re.search(r"<\s*64\b", hdr_txt):
        return "TIGHTEN_STMT", "statement allows shift < 64 on Usize"

    # Check direct body uses
    reasons = []
    if re.search(r"System\.Platform\.numBits\s*=\s*64", hdr_txt):
        reasons.append("inline `System.Platform.numBits = 64` param")
    if re.search(r"System\.Platform\.numBits\s*=\s*64", body_txt):
        reasons.append("body uses `System.Platform.numBits = 64`")
    if re.search(r"2\s*\^\s*64|18446744073709551616", body_txt) and re.search(r"Usize|usize|numBits", body_txt):
        reasons.append("body uses 2^64 with Usize")
    for p in params:
        ep = re.escape(p)
        if re.search(rf"(?:\[|,|←\s*)\s*{ep}\s*(?:,|\])", body_txt):
            reasons.append(f"bare `{p}` in simp/rw list")
        elif re.search(rf"(?::=|at|using)\s+{ep}\b", body_txt):
            reasons.append(f"direct term/tactic on `{p}`")
        elif re.search(rf"\b(?:cases|rcases)\s+{ep}\b", body_txt) and not re.search(rf"\brcases\s+{ep}\s+with\s+\w+\s*\|\s*\w+", body_txt):
            reasons.append(f"direct case-split on `{p}`")
    if reasons:
        return "DIRECT", "; ".join(dict.fromkeys(reasons))
    return "FORWARD", "pass-through"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("paths", nargs="+", help="Lane directories or .lean files")
    ap.add_argument("--all", action="store_true", help="Include FORWARD declarations in output")
    ap.add_argument("--tsv", action="store_true", help="Emit tab-separated rows")
    args = ap.parse_args()

    files = []
    for raw in args.paths:
        p = pathlib.Path(raw)
        if p.is_file():
            files.append(p)
        elif p.is_dir():
            files.extend(sorted(p.rglob("*.lean")))
        else:
            print(f"WARN: not found: {raw}", file=sys.stderr)

    counts = {"DEFINE": 0, "TIGHTEN_STMT": 0, "DIRECT": 0, "FORWARD": 0}
    direct_files = set()
    if args.tsv:
        print("category\tfile\tline\tdecl\treason")
    for f in files:
        lines = f.read_text(encoding="utf-8", errors="replace").splitlines()
        for d in split_declarations(lines):
            cat, reason = classify_decl(d)
            if cat is None:
                continue
            counts[cat] += 1
            if cat != "FORWARD":
                direct_files.add(str(f))
            if args.all or cat != "FORWARD":
                if args.tsv:
                    print(f"{cat}\t{f}\t{d['line']}\t{d['name']}\t{reason}")
                else:
                    print(f"[{cat:12s}] {f}:{d['line']} {d['name']}  -- {reason}")

    print(
        f"# Summary: files_scanned={len(files)} direct_files={len(direct_files)} "
        f"DEFINE={counts['DEFINE']} TIGHTEN_STMT={counts['TIGHTEN_STMT']} "
        f"DIRECT={counts['DIRECT']} FORWARD={counts['FORWARD']}",
        file=sys.stderr,
    )


if __name__ == "__main__":
    main()
