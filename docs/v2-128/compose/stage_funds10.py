#!/usr/bin/env python3
"""Stage V2-PIN-5 AspisV2Pool and funds10 modules into an isolated f10/ subtree.

Runs docs/v2-128/funds10/prepare.py in a temporary directory against the
verified V2-PIN-5 raw Pool (5b6689ea) and Verifier (323ccaad) emissions, checks
that AspisV2/{Funs,Types,FunsExternal,TypesExternal}.lean match the staged
port5b tree byte-for-byte (so AspisV2.* objects are never duplicated or mixed),
copies AspisV2Pool/, funds2/, and funds5/, and moves the 17 top-level funds10
modules into src/f10/ with rewritten `import f10.<Mod>` lines to eliminate the
single `Dispatch.olean` name collision with port5b's verifier `Dispatch.olean`.
"""

from __future__ import annotations

import hashlib
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2_DIR = HERE.parent

F10_MODULES = [
    "Dispatch",
    "Calls",
    "Adapter",
    "Writes",
    "Readback",
    "Custody",
    "Effects",
    "Genesis",
    "Links",
    "Processor",
    "Sequence",
    "Joint",
    "Occupancy",
    "Canonical",
    "Bytes",
    "Withdrawal",
    "Projection",
]

F10_SET = set(F10_MODULES)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rewrite_imports(text: str) -> str:
    out_lines = []
    for line in text.splitlines(keepends=True):
        m = re.match(r"^import\s+([A-Za-z0-9_]+)(\s*)$", line.rstrip("\n"))
        if m and m.group(1) in F10_SET:
            out_lines.append(f"import f10.{m.group(1)}{m.group(2)}\n")
        else:
            out_lines.append(line)
    return "".join(out_lines)


def main() -> None:
    if len(sys.argv) != 4:
        sys.exit(f"Usage: {sys.argv[0]} OUT_SRC POOL_RAW VERIFIER_RAW")

    out_src = Path(sys.argv[1]).resolve()
    pool_raw = Path(sys.argv[2]).resolve()
    verifier_raw = Path(sys.argv[3]).resolve()

    if not out_src.is_dir():
        sys.exit(f"Expected existing staged src directory: {out_src}")

    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        res = subprocess.run(
            [sys.executable, "-B", str(V2_DIR / "funds10" / "prepare.py"), str(pool_raw), str(verifier_raw)],
            cwd=td_path,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            sys.exit(f"funds10/prepare.py failed:\n{res.stdout}\n{res.stderr}")

        gen_src = td_path / "src"

        # 1. Verify AspisV2/* and funds/DoubleSpend.lean match port5b byte-for-byte.
        for rel in (
            "AspisV2/Funs.lean",
            "AspisV2/Types.lean",
            "AspisV2/FunsExternal.lean",
            "AspisV2/TypesExternal.lean",
            "funds/DoubleSpend.lean",
        ):
            h_gen = sha256(gen_src / rel)
            h_out = sha256(out_src / rel)
            if h_gen != h_out:
                sys.exit(f"Mismatch against port5b on {rel}: funds10={h_gen} vs port5b={h_out}")

        # 2. Copy AspisV2Pool/, funds2/, funds5/.
        for sub in ("AspisV2Pool", "funds2", "funds5"):
            dst = out_src / sub
            if dst.exists():
                shutil.rmtree(dst)
            shutil.copytree(gen_src / sub, dst)

        # 2b. Make AspisV2Pool externals coexist with BOTH AspisV2 (323ccaad) AND
        #     AspisV2Prover (6dd16b61) in one Lean session by construction using
        #     pin5/joint_externals_pin5.py --mode pool-verifier-prover (zero
        #     duplicated SDK/stdlib axioms across all 3 PIN-5 crates; Types.lean
        #     and Funs.lean byte-identical).
        res_joint = subprocess.run(
            [
                sys.executable,
                "-B",
                str(V2_DIR / "pin5" / "joint_externals_pin5.py"),
                "--mode",
                "pool-verifier-prover",
                str(pool_raw),
                str(out_src / "AspisV2Pool"),
            ],
            capture_output=True,
            text=True,
        )
        if res_joint.returncode != 0:
            sys.exit(f"joint_externals_pin5.py failed:\n{res_joint.stdout}\n{res_joint.stderr}")

        # 3. Copy the 17 funds10 top-level modules into src/f10/.
        f10_dst = out_src / "f10"
        f10_dst.mkdir(parents=True, exist_ok=True)
        for mod in F10_MODULES:
            src_f = gen_src / f"{mod}.lean"
            if not src_f.is_file():
                sys.exit(f"Missing funds10 generated module: {src_f}")
            (f10_dst / f"{mod}.lean").write_text(rewrite_imports(src_f.read_text()))

        # 4. Copy compose/*.lean into src/compose/.
        comp_dst = out_src / "compose"
        comp_dst.mkdir(parents=True, exist_ok=True)
        for p in sorted(HERE.glob("*.lean")):
            shutil.copyfile(p, comp_dst / p.name)

    print(
        f"OK: staged AspisV2Pool (5b6689ea), funds2, funds5, and {len(F10_MODULES)} "
        f"f10/* modules into {out_src} (0 collisions with port5b; AspisV2/* byte-identical)."
    )


if __name__ == "__main__":
    main()
