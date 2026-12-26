#!/usr/bin/env python3
"""Stage the REPLAY7PRE V2-PIN-5 main-lane Lean closure.

Extends stage_pin6.stage_main with the funds11 and funds12 source directories
(headline modules v2_theoremA5_pin5, v2_theoremA5_pin5_call, v2_theoremB6_pin5,
v2_theoremB6_pin5_level).  All other layers (port5b, funds10 with the unified
Pool externals, compose..compose6, prover7..prover14) come from stage_pin6.
"""

from __future__ import annotations

import argparse
import shutil
import sys
from pathlib import Path

REPLAY_DIR = Path(__file__).resolve().parent
V2_DIR = REPLAY_DIR.parent

EXTRA_DIRS = ("funds11", "funds12")


def stage_main7(out_dir: Path, verifier_raw: Path, prover_raw: Path, pool_raw: Path, check: bool = True) -> dict[str, Path]:
    sys.path.insert(0, str(REPLAY_DIR))
    import stage_pin6

    info = stage_pin6.stage_main(out_dir, verifier_raw, prover_raw, pool_raw, check=check)
    src = info["src"]
    for d in EXTRA_DIRS:
        dst = src / d
        dst.mkdir(parents=True, exist_ok=True)
        for p in sorted((V2_DIR / d).glob("*.lean")):
            shutil.copyfile(p, dst / p.name)
    return info


def main() -> int:
    ap = argparse.ArgumentParser(description="Stage REPLAY7PRE main-lane V2-PIN-5 Lean closure.")
    ap.add_argument("out_dir", type=Path)
    ap.add_argument("--verifier-raw", type=Path, required=True)
    ap.add_argument("--prover-raw", type=Path, required=True)
    ap.add_argument("--pool-raw", type=Path, required=True)
    ap.add_argument("--no-check", action="store_true")
    args = ap.parse_args()
    info = stage_main7(args.out_dir, args.verifier_raw, args.prover_raw, args.pool_raw, check=not args.no_check)
    n = sum(1 for _ in info["src"].rglob("*.lean"))
    print(f"Staged REPLAY7PRE main tree: {n} .lean files in {info['src']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
