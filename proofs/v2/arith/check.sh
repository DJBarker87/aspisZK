#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../../.." && pwd)"
ARITH_DIR="$ROOT/docs/v2-128/arith"

PROVER_FUNS="${PROVER_FUNS:-}"
STRICT=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --prover-funs)
      PROVER_FUNS="$2"
      shift 2
      ;;
    --strict)
      STRICT=1
      shift
      ;;
    *)
      echo "Usage: $0 [--prover-funs PATH_TO_PIN5_AspisV2Prover_Funs.lean] [--strict]" >&2
      exit 2
      ;;
  esac
done

echo "1. Checking V2-PIN-5 gate..."
bash "$ROOT/docs/v2-128/pin_check5.sh" "$ROOT"

echo "2. Checking Python staging scripts..."
python3 -B - "$ARITH_DIR" <<'PY'
import ast, os, sys
arith_dir = sys.argv[1]
for name in (
    "stage.py",
    "stage_geometry.py",
    "stage_terminal.py",
    "stage_replay.py",
    "masks.py",
    "externals_arith.py",
    "cone_arith.py",
):
    p = os.path.join(arith_dir, name)
    ast.parse(open(p).read(), filename=p)
PY

echo "3. Regenerating staged modules and verifying all SHA-256 digests against runs.tsv..."
python3 -B - "$ARITH_DIR" "$PROVER_FUNS" "$STRICT" <<'PY'
import hashlib, os, subprocess, sys, tempfile
from pathlib import Path

PIN5_PROVER_FUNS_SHA = "16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267"

arith_dir = Path(sys.argv[1]).resolve()
v2_dir = arith_dir.parent
prover_funs_arg = sys.argv[2]
strict = sys.argv[3] == "1"

prover_funs = Path(prover_funs_arg).resolve() if prover_funs_arg else None
if prover_funs is not None:
    got_funs = hashlib.sha256(prover_funs.read_bytes()).hexdigest()
    assert got_funs == PIN5_PROVER_FUNS_SHA, (
        f"AspisV2Prover/Funs.lean hash mismatch: got {got_funs}, expected {PIN5_PROVER_FUNS_SHA}"
    )

with tempfile.TemporaryDirectory() as td:
    td_path = Path(td)
    gen_dir = td_path / "gen"
    gen_dir.mkdir()

    # (a) Stage permutation/order modules and copy hand-written modules via stage.py
    subprocess.run([sys.executable, "-B", str(arith_dir / "stage.py"), str(gen_dir)], check=True)

    # (b) Stage ArithTerminal (and full terminal/geometry chains when PROVER_FUNS is provided)
    if prover_funs is not None:
        term_dir = td_path / "term"
        subprocess.run(
            [sys.executable, "-B", str(arith_dir / "stage_terminal.py"), str(term_dir), str(prover_funs)],
            check=True,
            stdout=subprocess.DEVNULL,
        )
        (gen_dir / "ArithTerminal.lean").write_bytes((term_dir / "ArithTerminal.lean").read_bytes())

        geom_dir = td_path / "geom"
        subprocess.run(
            [sys.executable, "-B", str(arith_dir / "stage_geometry.py"), str(geom_dir), str(prover_funs)],
            check=True,
            stdout=subprocess.DEVNULL,
        )
        c7_txt = (geom_dir / "Contracts7.lean").read_text()
        assert "ReserveElemSize T sz" in c7_txt and "reserveByteBound" in c7_txt, (
            "Contracts7.lean missing tightened ReserveElemSize / reserveByteBound"
        )
        assert "2 ^ 25" not in c7_txt, "Contracts7.lean still contains broadened 2 ^ 25 bound"

        subprocess.run(
            [sys.executable, "-B", str(arith_dir / "stage_replay.py"), str(gen_dir), str(prover_funs)],
            check=True,
            stdout=subprocess.DEVNULL,
        )
        subprocess.run(
            [sys.executable, "-B", str(arith_dir / "stage_replay.py"), "--check", str(gen_dir), str(prover_funs)],
            check=True,
            stdout=subprocess.DEVNULL,
        )
    else:
        # Generate ArithTerminal directly from prover9/front.py (Funs.lean-independent)
        import types
        rec_stub = types.ModuleType("recording")
        rec_stub.emit = lambda *a, **kw: None
        rec_stub.prior = lambda *a, **kw: None
        sys.modules["recording"] = rec_stub
        sys.path.insert(0, str(v2_dir / "prover8"))
        sys.path.insert(0, str(v2_dir / "prover9"))
        import front as front9
        st_txt = (arith_dir / "stage_terminal.py").read_text()
        # Execute the exact ArithTerminal block from stage_terminal.py using front9.source()
        f9 = front9.source()
        header = f9[:f9.index("open V2.Prover7 V2.Prover7.Withdrawal")]
        body = f9[f9.index("  let a := extend"):f9.index("    simp only [show stmt.payment")]
        body = body.replace("  have hvar : VariantMatches Variant24.Withdrawal statement := rfl\n", "")
        ns = {"header": header, "body": body}
        # Extract the `univ = ...` assignment from stage_terminal.py so there is a single source of truth
        start_idx = st_txt.index("univ = header.replace")
        end_idx = st_txt.index('(out / "ArithTerminal.lean").write_text(univ)')
        exec(st_txt[start_idx:end_idx], ns)
        (gen_dir / "ArithTerminal.lean").write_text(ns["univ"])

        # Generate the 17 Funs.lean-independent Replay* modules (only ReplayTagRow needs Funs.lean)
        sys.path.insert(0, str(arith_dir))
        import stage_replay
        for name, src in stage_replay.generate(None):
            (gen_dir / f"{name}.lean").write_text(src)

    runs_path = arith_dir / "runs.tsv"
    axioms_path = arith_dir / "axioms.tsv"

    checked_hand = 0
    checked_gen = 0
    skipped_funs = []
    with open(runs_path) as f:
        header = f.readline().strip().split("\t")
        assert header == ["module", "exit", "wall_s", "peak_rss_kib", "swap", "sha256"], header
        for line in f:
            mod, ex, wall, rss, swap, sha = line.strip().split("\t")
            assert ex == "0", f"{mod}: exit={ex}"
            assert swap == "0", f"{mod}: swap={swap}"
            hand_p = arith_dir / f"{mod}.lean"
            gen_p = gen_dir / f"{mod}.lean"
            if hand_p.exists():
                got = hashlib.sha256(hand_p.read_bytes()).hexdigest()
                assert got == sha, f"{mod}: sha mismatch hand={got} recorded={sha}"
                checked_hand += 1
            elif gen_p.exists():
                got = hashlib.sha256(gen_p.read_bytes()).hexdigest()
                assert got == sha, f"{mod}: sha mismatch generated={got} recorded={sha}"
                checked_gen += 1
            else:
                assert prover_funs is None and mod == "ReplayTagRow", (
                    f"Missing generated module {mod} (prover_funs={prover_funs})"
                )
                skipped_funs.append(mod)

    if strict and skipped_funs:
        raise SystemExit(
            f"FAIL (--strict): {skipped_funs} require --prover-funs <AspisV2Prover/Funs.lean>"
        )

    checked_axioms = 0
    with open(axioms_path) as f:
        header = f.readline().strip().split("\t")
        assert header == ["module", "declaration", "axiom_count", "has_sorry", "axioms"], header
        for line in f:
            parts = line.rstrip("\n").split("\t")
            assert len(parts) == 5, parts
            assert parts[3] == "False", f"sorryAx in {parts[0]}:{parts[1]}"
            for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
                assert bad not in parts[4], f"{bad} in {parts[0]}:{parts[1]}"
            checked_axioms += 1

    total = checked_hand + checked_gen + len(skipped_funs)
    if skipped_funs:
        print(
            f"OK: {checked_hand} hand-written + {checked_gen} regenerated = {checked_hand + checked_gen}/{total} "
            f"modules SHA-256 verified against runs.tsv (skipped {skipped_funs}: pass --prover-funs to verify 100%); "
            f"{checked_axioms} declarations verified in axioms.tsv (0 sorryAx/ofReduceBool/trustCompiler)."
        )
    else:
        print(
            f"OK: {checked_hand} hand-written + {checked_gen} regenerated = {total}/{total} "
            f"(100%) modules SHA-256 verified against runs.tsv (all exit=0, swap=0); "
            f"{checked_axioms} declarations verified in axioms.tsv (0 sorryAx/ofReduceBool/trustCompiler)."
        )
PY

echo "4. Checking static proof sources for sorry / admit / axiom / opaque / native_decide..."
if grep -rnE '\b(sorry|admit|native_decide|ofReduceBool)\b|^\s*(private\s+|protected\s+)?(axiom|opaque)\b' "$ARITH_DIR"/*.lean; then
  echo "FAIL: found forbidden token in Lean sources"
  exit 1
fi

echo "PASS: docs/v2-128/arith checks green."
