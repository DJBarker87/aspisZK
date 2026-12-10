#!/usr/bin/env bash
# tools/dsinv/check_log_completeness.sh
#
# Condition 2 gate (gm-dsinv8, adoption of AspisContracts.RuntimeFaithfulPool33):
# Fails (exit 1) if `write_account_data_v1`, `transfer_lamports_v1`, any
# `process_pair_forest_*` handler, or any raw `write_*_v1` writer helper is
# called from a computational definition (`def`/`abbrev`/`instance`/`opaque`) in
# any Pool logged-trace file other than through the audited logged writers/emit
# layer (or the explicitly unlogged `Result`-returning mirror `dispatchAt7`).
#
# Usage:
#   tools/dsinv/check_log_completeness.sh            # check repository trace files
#   tools/dsinv/check_log_completeness.sh --self-test # also run negative tests

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"

SELF_TEST=0
EXTRA_FILES=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --self-test)
      SELF_TEST=1
      shift
      ;;
    --file)
      if [[ $# -lt 2 ]]; then
        echo "ERROR: --file requires a path argument" >&2
        exit 2
      fi
      EXTRA_FILES+=("$2")
      shift 2
      ;;
    -h|--help)
      sed -n '2,14p' "$0"
      exit 0
      ;;
    *)
      echo "ERROR: unknown argument: $1" >&2
      exit 2
      ;;
  esac
done

python3 - "$REPO_ROOT" "$SELF_TEST" ${EXTRA_FILES[@]+"${EXTRA_FILES[@]}"} <<'PYEOF'
import os
import re
import sys
import tempfile
from pathlib import Path

repo_root = Path(sys.argv[1])
self_test = sys.argv[2] == "1"
extra_files = [Path(p) for p in sys.argv[3:]]

# Canonical list of Pool logged-trace files across refine/ and sequence-invariants/.
CANONICAL_TRACE_FILES = [
    "proofs/soundness/verifier-and-pool/refine/AspisCombinedRuntime30.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisCombinedWrites30.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisCombinedHost30.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisCombinedTerminal30.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisCombinedOrder30.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisPoolLoggedRuntime28.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisPoolLoggedSimulation28.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisPoolLoggedCalls28.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisPoolTerminalLog28.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisStateRuntimeLogs5.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisStateWriteLogs5.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisStateHandlerLogs5.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisStateDispatcherLogs5.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisStateInitializeLog11.lean",
    "proofs/soundness/verifier-and-pool/refine/AspisStateTokenLogs9.lean",
    "proofs/sequence-invariants/PoolCombinedNative32.lean",
    "proofs/sequence-invariants/PoolDispatchAndInit6.lean",
    "proofs/sequence-invariants/PoolInvocationEnv7.lean",
]

# Forbidden raw symbols inside logged-trace computational definitions.
FORBIDDEN_PATTERNS = [
    ("write_account_data_v1", re.compile(r"\bwrite_account_data_v1\b")),
    ("transfer_lamports_v1", re.compile(r"\btransfer_lamports_v1\b")),
    ("process_pair_forest_*", re.compile(r"\bprocess_pair_forest_[A-Za-z0-9_]*\b")),
    ("raw_write_helper", re.compile(
        r"\b(?:write_initialize_accounts_v1|write_checkpoint_accounts_v1|"
        r"write_deposit_accounts_v1|write_root_page_v1|write_terminal_accounts_v1)\b"
    )),
]

# Top-level declaration starter in Lean 4 (column 0, optional visibility/attributes).
DECL_START_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|partial|unsafe|local|scoped)\s+)*"
    r"(def|abbrev|instance|opaque|theorem|lemma|inductive|structure|class|macro|notation|axiom|example)\b"
    r"(?:\s+([A-Za-z0-9_.'«»]+))?"
)

COMP_KINDS = {"def", "abbrev", "instance", "opaque"}


def strip_lean_comments_keep_lines(text: str) -> str:
    """Replace Lean comments (-- and nested /- ... -/) with spaces while preserving newlines."""
    out = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                i += 1
        else:
            if ch == '"':
                in_string = True
                out.append(ch)
                i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def parse_declarations(text: str):
    """Split stripped Lean source into (kind, name, start_line, lines_with_nums)."""
    stripped = strip_lean_comments_keep_lines(text)
    lines = stripped.splitlines()
    decls = []
    cur = None
    for idx, line in enumerate(lines, start=1):
        m = DECL_START_RE.match(line)
        if m:
            if cur is not None:
                decls.append(cur)
            kind = m.group(1)
            name = m.group(2) or "<anonymous>"
            cur = {
                "kind": kind,
                "name": name,
                "start_line": idx,
                "lines": [(idx, line)],
            }
        else:
            if cur is not None:
                # Stop declaration at top-level namespace/end/#command boundary.
                if re.match(r"^(?:end\b|namespace\b|section\b|#)", line):
                    decls.append(cur)
                    cur = None
                else:
                    cur["lines"].append((idx, line))
    if cur is not None:
        decls.append(cur)
    return decls


def check_file(path: Path, rel_label: str):
    """Return (violations, allowlisted_notes) for one Lean trace file."""
    violations = []
    allowed = []
    text = path.read_text(encoding="utf-8")
    decls = parse_declarations(text)

    for d in decls:
        if d["kind"] not in COMP_KINDS:
            continue
        body_text = "\n".join(line for _, line in d["lines"])
        decl_name = d["name"]
        decl_kind = d["kind"]

        for label, pat in FORBIDDEN_PATTERNS:
            matches = []
            for lineno, line in d["lines"]:
                for m in pat.finditer(line):
                    matches.append((lineno, m.group(0)))
            if not matches:
                continue

            # Explicit, narrowly scoped emit-layer allowlist:
            # 1. AspisCombinedRuntime30.lean :: def write -> emit (account_write.write_account_data_v1 ...)
            if (
                rel_label.endswith("AspisCombinedRuntime30.lean")
                and decl_kind == "def"
                and decl_name == "write"
                and label == "write_account_data_v1"
                and len(matches) == 1
                and re.search(r"\bemit\s*\(\s*account_write\.write_account_data_v1\b", body_text)
            ):
                allowed.append(
                    f"  ALLOW [emit layer]: {rel_label}:{matches[0][0]} "
                    f"({decl_kind} {decl_name} -> emit account_write.write_account_data_v1)"
                )
                continue

            # 2. PoolCombinedNative32.lean :: def transferLamports32 -> emit32 (account_write.transfer_lamports_v1 ...)
            if (
                rel_label.endswith("PoolCombinedNative32.lean")
                and decl_kind == "def"
                and decl_name == "transferLamports32"
                and label == "transfer_lamports_v1"
                and len(matches) == 1
                and re.search(r"\bemit32\s*\(\s*account_write\.transfer_lamports_v1\b", body_text)
            ):
                allowed.append(
                    f"  ALLOW [emit32 layer]: {rel_label}:{matches[0][0]} "
                    f"({decl_kind} {decl_name} -> emit32 account_write.transfer_lamports_v1)"
                )
                continue

            # 3. PoolInvocationEnv7.lean :: def dispatchAt7 -> unlogged Result-returning mirror of
            #    processor.dispatch_pool_instruction_v1 (MUST NOT return Trace/Trace32).
            if (
                rel_label.endswith("PoolInvocationEnv7.lean")
                and decl_kind == "def"
                and decl_name == "dispatchAt7"
                and label == "process_pair_forest_*"
                and not re.search(r"\bTrace32?\b", body_text)
            ):
                allowed.append(
                    f"  ALLOW [unlogged Result mirror]: {rel_label}:{d['start_line']} "
                    f"({decl_kind} {decl_name}, {len(matches)} handler calls, non-Trace)"
                )
                continue

            # 4. Prop-valued specification predicates (cannot be invoked inside Trace/Trace32 do-blocks).
            header_text = re.split(r":=|\n\s*\|", body_text, maxsplit=1)[0].strip()
            if (
                decl_kind in {"def", "abbrev"}
                and re.search(r"(?::|→|->)\s*Prop\s*$", header_text)
                and not re.search(r"\bTrace32?\b", header_text)
            ):
                allowed.append(
                    f"  ALLOW [Prop predicate]: {rel_label}:{d['start_line']} "
                    f"({decl_kind} {decl_name} : ... Prop, {len(matches)} spec ref(s) to {label})"
                )
                continue

            for lineno, sym in matches:
                violations.append(
                    f"  FAIL: {rel_label}:{lineno} in `{decl_kind} {decl_name}`: "
                    f"direct call/reference to `{sym}` ({label}) outside logged writers/emit layer"
                )

    return violations, allowed


def discover_trace_files():
    files = []
    seen = set()
    for rel in CANONICAL_TRACE_FILES:
        p = repo_root / rel
        if not p.exists():
            print(f"ERROR: canonical trace file missing: {rel}", file=sys.stderr)
            sys.exit(1)
        seen.add(p.resolve())
        files.append((p, rel))

    # Also auto-discover any other file in proofs/sequence-invariants/ defining Trace/Trace32 builders.
    seq_dir = repo_root / "proofs/sequence-invariants"
    for p in sorted(seq_dir.glob("*.lean")):
        rp = p.resolve()
        if rp in seen:
            continue
        txt = strip_lean_comments_keep_lines(p.read_text(encoding="utf-8"))
        if re.search(r":\s*(?:Trace|Trace32)\b", txt):
            seen.add(rp)
            files.append((p, str(p.relative_to(repo_root))))

    for ef in extra_files:
        p = ef if ef.is_absolute() else (repo_root / ef)
        if not p.exists():
            print(f"ERROR: extra file missing: {ef}", file=sys.stderr)
            sys.exit(1)
        rel = str(p.relative_to(repo_root)) if str(p.resolve()).startswith(str(repo_root.resolve())) else str(p)
        files.append((p, rel))

    return files


def run_self_tests():
    print("Running negative self-tests (verifying gate catches unlogged bypasses)...")
    cases = [
        (
            "unlogged_write_account_data_v1",
            "AspisStateWriteLogs5.lean",
            "def badWriteTrace : Trace R Unit := do\n  let _ ← account_write.write_account_data_v1 a 0#usize 1#usize b\n  ok ()\n",
        ),
        (
            "unlogged_transfer_lamports_v1",
            "PoolCombinedNative32.lean",
            "def badLamportTrace : Trace32 R Unit := do\n  let _ ← account_write.transfer_lamports_v1 a b 1#u64\n  ok ()\n",
        ),
        (
            "unlogged_process_pair_forest_handler",
            "PoolInvocationEnv7.lean",
            "def badDispatchTrace : Trace32 R Unit := do\n  let _ ← pair_forest.process_pair_forest_terminal_v1 solana p accs data slot rent ()\n  ok ()\n",
        ),
        (
            "unlogged_write_helper",
            "AspisStateHandlerLogs5.lean",
            "def badHandlerTrace : Trace R Unit := do\n  let _ ← pair_forest.write_deposit_accounts_v1 accs idx len mode inputs\n  ok ()\n",
        ),
    ]
    with tempfile.TemporaryDirectory() as td:
        for name, fname, src in cases:
            tp = Path(td) / fname
            tp.write_text(src, encoding="utf-8")
            v, _ = check_file(tp, fname)
            if not v:
                print(f"SELF-TEST FAILURE: gate missed `{name}`!", file=sys.stderr)
                sys.exit(1)
            print(f"  SELF-TEST OK ({name}): caught -> {v[0].strip()}")


files = discover_trace_files()
all_violations = []
all_allowed = []
for path, rel in files:
    v, a = check_file(path, rel)
    all_violations.extend(v)
    all_allowed.extend(a)

print(f"Log-completeness gate scanned {len(files)} logged-trace files:")
for _, rel in files:
    print(f"  - {rel}")
print(f"Verified allowlisted emit/unlogged-spec sites ({len(all_allowed)}):")
for note in all_allowed:
    print(note)

if self_test:
    run_self_tests()

if all_violations:
    print(f"\nFAIL: found {len(all_violations)} unlogged write/transfer/handler call(s):", file=sys.stderr)
    for v in all_violations:
        print(v, file=sys.stderr)
    sys.exit(1)

print("\nPASS: 0 unlogged write_account_data_v1, transfer_lamports_v1, raw write helper, or process_pair_forest_* calls in logged-trace definitions.")
PYEOF
