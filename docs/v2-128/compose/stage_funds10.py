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
        #     AspisV2Prover (6dd16b61) in one Lean session without editing any
        #     pinned Funs.lean / Types.lean or AspisV2 / AspisV2Prover file:
        #     - TypesExternal: share `core.mem.maybe_uninit.MaybeUninit` via
        #       `public import AspisV2Prover.TypesExternal` (identical signature).
        #     - FunsExternal: scope the 2 prover-colliding decls (`into_boxed_slice`,
        #       `BoxArray...try_from`) under `namespace AspisV2Pool` so importing
        #       monolithic `AspisV2.FunsExternal` (via `AspisV2Prover.FunsExternal`)
        #       is avoided and `funds2`/`f10` resolution is untouched.
        te_path = out_src / "AspisV2Pool" / "TypesExternal.lean"
        te_text = te_path.read_text()
        if "public import AspisV2.TypesExternal\n" not in te_text:
            sys.exit("Unexpected AspisV2Pool/TypesExternal.lean header")
        te_text = te_text.replace(
            "public import AspisV2.TypesExternal\n",
            "public import AspisV2.TypesExternal\npublic import AspisV2Prover.TypesExternal\n",
            1,
        )
        te_parts = re.split(r"(?=/-- \[)", te_text)
        te_kept = [te_parts[0]]
        dropped_mu = 0
        for blk in te_parts[1:]:
            if "axiom core.mem.maybe_uninit.MaybeUninit " in blk:
                dropped_mu += 1
            else:
                te_kept.append(blk)
        if dropped_mu != 1:
            sys.exit(f"Expected 1 MaybeUninit in AspisV2Pool/TypesExternal.lean, found {dropped_mu}")
        te_path.write_text("".join(te_kept))

        fe_path = out_src / "AspisV2Pool" / "FunsExternal.lean"
        fe_text = fe_path.read_text()
        prover_overlap = {
            "BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from",
            "alloc.vec.Vec.into_boxed_slice",
        }
        marker = "\nnamespace AspisV2Pool\n"
        if marker not in fe_text:
            sys.exit("Expected namespace AspisV2Pool in AspisV2Pool/FunsExternal.lean")
        fe_head, fe_tail = fe_text.split(marker, 1)
        fe_parts = re.split(r"(?=/-- \[)", fe_head)
        fe_kept = [fe_parts[0]]
        moved = []
        for blk in fe_parts[1:]:
            m = re.search(r"^axiom\s+(\S+)", blk, re.M)
            if m and m.group(1) in prover_overlap:
                moved.append(blk)
            else:
                fe_kept.append(blk)
        if len(moved) != 2:
            sys.exit(f"Expected 2 prover-overlapping decls in AspisV2Pool/FunsExternal.lean, found {len(moved)}")
        fe_path.write_text(
            "".join(fe_kept)
            + marker
            + "\n/- Group 4 (2): Shared-signature stdlib axioms scoped to avoid collision\n"
            + "   with AspisV2Prover.FunsExternal when all three PIN-5 crates coexist. -/\n"
            + "".join(moved)
            + fe_tail
        )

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
