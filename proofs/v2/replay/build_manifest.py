#!/usr/bin/env python3
"""Generate and verify docs/v2-128/replay/SELECTION-V2.tsv from HEADLINES.tsv.

Walks the exact transitive import closure of every refereed Lean 4.36.0-rc2 V2
headline in HEADLINES.tsv, resolves every project module against the single
pinned V2-PIN-2 root mapping (checking for duplicate module names, root
shadowing, toolchain mismatches, and single-LEAN_PATH compatibility), produces a
deterministic topological build order with per-file SHA-256 digests, and emits
SELECTION-V2.tsv.

Run with --check to verify that the committed SELECTION-V2.tsv matches the
recomputed manifest byte-for-byte.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import heapq
import pathlib
import re
import subprocess
import sys
import tempfile
from collections import defaultdict


REPLAY_DIR = pathlib.Path(__file__).resolve().parent
V2_DIR = REPLAY_DIR.parent
REPO_ROOT = V2_DIR.parent.parent

# Pinned Lean 4.36.0-rc2 toolchain, Aeneas, and Mathlib library packages
# (matching docs/v2-128/pin2/versions.txt and Aeneas lake-manifest.json).
LIBRARY_PINS = [
    ("Lean", "toolchain", "leanprover/lean4:v4.36.0-rc2", "b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a", "LEAN_BIN_DIR"),
    ("Aeneas", "library", "aeneas/backends/lean", "0d21a9ec7bbbb110110cacc14464a47fd71c8705", "AENEAS_LEAN (Aeneas.olean=1847435c5582d59ef9c0b26977f454e2902e610ed359e6a5bce2361e2c6dd608)"),
    ("Mathlib", "library", ".lake/packages/mathlib", "9d581dfff2e41de989072ea63abf3daf69311520", "AENEAS_LEAN/.lake/packages/mathlib"),
    ("Batteries", "library", ".lake/packages/batteries", "d4c39b228d4a06f3b00748c2c445a7b9f056a6e3", "AENEAS_LEAN/.lake/packages/batteries"),
    ("Aesop", "library", ".lake/packages/aesop", "7d11bfa88558f8d3d90afdf6bd877ed70001498d", "AENEAS_LEAN/.lake/packages/aesop"),
    ("Qq", "library", ".lake/packages/Qq", "b0256621cb88178e9ad932a53633077b3029e621", "AENEAS_LEAN/.lake/packages/Qq"),
    ("Plausible", "library", ".lake/packages/plausible", "129d1ba9a16bc0660f46c79e9fb041ef5d5d80de", "AENEAS_LEAN/.lake/packages/plausible"),
    ("LeanSearchClient", "library", ".lake/packages/LeanSearchClient", "c61286b7b63cbfd563b28e11e81d0a18233a044a", "AENEAS_LEAN/.lake/packages/LeanSearchClient"),
    ("ImportGraph", "library", ".lake/packages/importGraph", "b8cc5dd0a36233b88a6ed5a7dbf1207d09338c60", "AENEAS_LEAN/.lake/packages/importGraph"),
    ("ProofWidgets", "library", ".lake/packages/proofwidgets", "16259c0d07d61ee37d999d05b5cf96338b8daa11", "AENEAS_LEAN/.lake/packages/proofwidgets"),
    ("Cli", "library", ".lake/packages/Cli", "c09cb1e4f1e6e1c231a1175a12b681b075054a1b", "AENEAS_LEAN/.lake/packages/Cli"),
]

# External library root namespaces (satisfied by pinned Lean / Aeneas / Mathlib build).
EXTERNAL_ROOTS = {
    "Init", "Std", "Lean", "Lake", "Mathlib", "Aeneas",
    "Batteries", "Aesop", "Qq", "Plausible", "LeanSearchClient",
    "ImportGraph", "ProofWidgets", "Cli",
}

# Pinned Aeneas-emitted modules (generated from base commit
# 43efee80665356da7e07ca4cbb9617f7f1f01cbc by Charon 0.1.315 + Aeneas 0d21a9ec).
# All three crates target V2-PIN-6 exclusively (Option B3, Faerie Gold D1):
#   - AspisV2/Funs.lean       : 6449e344 (ELF 72256713)
#   - AspisV2Prover/Funs.lean : 16506334 (joint externals via port5b/joint_prover_externals_pin5.py)
#   - AspisV2Pool/Funs.lean   : 3083671b (ELF 48502802; joint externals via compose/stage_funds10.py)
EMITTED_SPECS = {
    "AspisV2.TypesExternal": {
        "rule": "emitted-verifier",
        "source_path": "emit:AspisV2/TypesExternal.lean",
        "sha256": "0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910",
        "deps": ["Aeneas"],
        "origin": "V2-PIN-6 pin18/pin18-raw-lean.sha256 (ELF 72256713)",
    },
    "AspisV2.Types": {
        "rule": "emitted-verifier",
        "source_path": "emit:AspisV2/Types.lean",
        "sha256": "4308ffc55df5470e7faceca4b06cd80f32183d7486fcceba763e6a4ba8ee8bed",
        "deps": ["Aeneas", "AspisV2.TypesExternal"],
        "origin": "V2-PIN-6 pin18/pin18-raw-lean.sha256 (ELF 72256713)",
    },
    "AspisV2.FunsExternal": {
        "rule": "emitted-verifier-lib4",
        "source_path": "emit:AspisV2/FunsExternal.lean",
        "sha256": "ed9cfbf8bed46192b2c244eed4485c3a374e66e80ee46eaea9e51ec4407c01e0",
        "deps": ["Aeneas", "AspisV2.Types"],
        "origin": "V2-PIN-6 raw 55183fd4 + docs/v2-128/refine/library.py + library4.py",
    },
    "AspisV2.Funs": {
        "rule": "emitted-verifier",
        "source_path": "emit:AspisV2/Funs.lean",
        "sha256": "6449e344f37fa40dd838a59e187f14f8378429d3a1eeeb17e64a2ec362a7eaa4",
        "deps": ["Aeneas", "AspisV2.Types", "AspisV2.FunsExternal"],
        "origin": "V2-PIN-6 pin18/pin18-raw-lean.sha256 (ELF 72256713)",
    },
    "AspisV2Prover.TypesExternal": {
        "rule": "emitted-prover-joint",
        "source_path": "emit:AspisV2Prover/TypesExternal.lean",
        "sha256": "be54bc8eba92930072de6c0902c89ea5d76412ff2d6e21973015b0291c8fefbb",
        "deps": ["Aeneas", "AspisV2.TypesExternal"],
        "origin": "V2-PIN-6 raw 42943cc4 + docs/v2-128/port5b/joint_prover_externals_pin5.py",
    },
    "AspisV2Prover.Types": {
        "rule": "emitted-prover",
        "source_path": "emit:AspisV2Prover/Types.lean",
        "sha256": "8ef3838eb09633310b506cd60bec2758561a8380e8b6dae596a93c31fc4ee391",
        "deps": ["Aeneas", "AspisV2Prover.TypesExternal"],
        "origin": "V2-PIN-6 pin18/pin18-raw-lean.sha256",
    },
    "AspisV2Prover.FunsExternal": {
        "rule": "emitted-prover-joint",
        "source_path": "emit:AspisV2Prover/FunsExternal.lean",
        "sha256": "4c6946127afad0d86990607cc45bed8a944e022df91fe159a5979da12cb69327",
        "deps": ["Aeneas", "AspisV2Prover.Types", "AspisV2.FunsExternal"],
        "origin": "V2-PIN-6 raw 1a966f92 + docs/v2-128/port5b/joint_prover_externals_pin5.py",
    },
    "AspisV2Prover.Funs": {
        "rule": "emitted-prover",
        "source_path": "emit:AspisV2Prover/Funs.lean",
        "sha256": "16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267",
        "deps": ["Aeneas", "AspisV2Prover.Types", "AspisV2Prover.FunsExternal"],
        "origin": "V2-PIN-6 pin18/pin18-raw-lean.sha256",
    },
    "AspisV2Pool.TypesExternal": {
        "rule": "emitted-pool-joint",
        "source_path": "emit:AspisV2Pool/TypesExternal.lean",
        "sha256": "f509d69797c8f9b1f9a8e6d54c55d4d0fb3022ad4327fe7dda491270258f6e15",
        "deps": ["Aeneas", "AspisV2.TypesExternal", "AspisV2Prover.TypesExternal"],
        "origin": "V2-PIN-6 raw 35a52c2f + docs/v2-128/compose/stage_funds10.py",
    },
    "AspisV2Pool.Types": {
        "rule": "emitted-pool",
        "source_path": "emit:AspisV2Pool/Types.lean",
        "sha256": "fd4e5c5e2f1a636624d36cdae6c43b17d6161632c1983e096008453d9a515c27",
        "deps": ["Aeneas", "AspisV2Pool.TypesExternal"],
        "origin": "V2-PIN-6 pin18/pin18-raw-lean.sha256 (ELF 48502802)",
    },
    "AspisV2Pool.FunsExternal": {
        "rule": "emitted-pool-joint",
        "source_path": "emit:AspisV2Pool/FunsExternal.lean",
        "sha256": "b4c8f958cfe73a28c9f6a12c28dba253714563a83b5a6c978874b6a101e3de40",
        "deps": ["Aeneas", "AspisV2Pool.Types", "AspisV2.FunsExternal", "AspisV2Prover.FunsExternal"],
        "origin": "V2-PIN-6 raw ec2903ec + docs/v2-128/pin5/joint_externals_pin5.py --mode pool-verifier-prover (JOINT-EXTERNALS.md)",
    },
    "AspisV2Pool.JointAliases": {
        "rule": "emitted-pool-joint",
        "source_path": "emit:AspisV2Pool/JointAliases.lean",
        "sha256": "4fc494c0cb37c9772f6e5220ff06ba790940fb7dd7a9674ff6d00e557cfef502",
        "deps": ["Aeneas", "AspisV2Pool.Funs", "AspisV2.FunsExternal", "AspisV2Prover.FunsExternal"],
        "origin": "docs/v2-128/pin5/joint_externals_pin5.py --mode pool-verifier-prover (JOINT-EXTERNALS.md)",
    },
    "AspisV2Pool.Funs": {
        "rule": "emitted-pool",
        "source_path": "emit:AspisV2Pool/Funs.lean",
        "sha256": "3083671b9d9586d06f5e50aa433e2d03511bbe4e4b1c9a1d5ab108f6d499de51",
        "deps": ["Aeneas", "AspisV2Pool.Types", "AspisV2Pool.FunsExternal"],
        "origin": "V2-PIN-6 pin18/pin18-raw-lean.sha256 (ELF 48502802)",
    },
}

# Superseded PIN-2/PIN-3 Funs.lean prefixes forbidden in V2-PIN-6 SELECTION-V2.tsv.
FORBIDDEN_SUPERSEDED_HASHES = ("fe9969cc", "4dced9af", "19acebaa", "d43f8547", "ece31aa1", "24c8e54d", "d9243c1d")

# Groups evaluated in isolated overlay lanes (see SELECTION-COUPLING.tsv) because
# coupling/Running.lean collides with refine/Running.lean and coupling3/stage.py
# mutates shared coupling/coupling2 modules in place.
COUPLING_LANE_GROUPS = {
    "coupling": "coupling",
    "coupling3": "coupling3",
    "coupling4": "coupling5",
    "coupling5": "coupling5",
}

# Groups whose theorems live in separate dependent cones (rebuilt against the
# faithful ext8 / arith externals and the balanced B12 hierarchy).  They share
# top-level module names with the main closure (Stages, Running, ...), cannot
# coexist with it under one LEAN_PATH, and are replayed by replay7pre/cp9_lane.sh
# and arith/cone_arith.py.  They are excluded from SELECTION-V2.tsv and only
# checked for declaration presence here.
CONE_LANE_GROUPS = {
    "arith": "arith-cone",
    "clientproof8": "cp9-cone",
    "clientproof9": "cp9-cone",
    "clientproof10": "cp10-cone",
    "funds12": "main_cone10",
    "complete": "complete10/fix11",
    "keysproof": "keys12",
    "expiry6": "expiry6",
}

# Elaboration-time V2-PIN-6 binary fixtures read via IO.FS.readBinFile.
FIXTURE_ASSETS = [
    ("docs/v2-128/b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.statement.bin", "b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.statement.bin"),
    ("docs/v2-128/b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.proof.bin", "b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.proof.bin"),
    ("docs/v2-128/b3replay/chain-fixtures/step2_transfer_A_to_R_C1.statement.bin", "b3replay/chain-fixtures/step2_transfer_A_to_R_C1.statement.bin"),
    ("docs/v2-128/b3replay/chain-fixtures/step2_transfer_A_to_R_C1.proof.bin", "b3replay/chain-fixtures/step2_transfer_A_to_R_C1.proof.bin"),
]


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: pathlib.Path) -> str:
    return sha256_bytes(path.read_bytes())


def strip_lean_comments(text: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments.
    out = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def parse_imports(text: str) -> list[str]:
    clean = strip_lean_comments(text)
    # Match optional module/public/private/meta/all modifiers before import.
    return re.findall(r"^(?:(?:public|private|meta|all)\s+)*import\s+([A-Za-z0-9_.']+)", clean, re.M)


def generate_dynamic_sources() -> dict[str, tuple[str, str, bytes, str]]:
    """Run deterministic repository generators that only depend on repo files.

    Returns map: module -> (rule, source_path_label, content_bytes, origin).
    """
    generated: dict[str, tuple[str, str, bytes, str]] = {}

    with tempfile.TemporaryDirectory() as td:
        td_path = pathlib.Path(td)

        # 1. campaign/transfer.py -> Transfer.lean
        tr_dir = td_path / "transfer"
        tr_dir.mkdir()
        subprocess.run(
            [sys.executable, "-B", str(V2_DIR / "campaign/transfer.py"), "--pin3"],
            cwd=tr_dir,
            check=True,
        )
        generated["Transfer"] = (
            "generated-campaign",
            "gen:docs/v2-128/campaign/transfer.py",
            (tr_dir / "Transfer.lean").read_bytes(),
            "generated from docs/v2-128/lean436/Priv/P16/SimSound.lean",
        )

        generated["Transfer3"] = (
            "generated-campaign",
            "gen:docs/v2-128/campaign/transfer.py --pin3",
            (tr_dir / "Transfer3.lean").read_bytes(),
            "PIN-3 specialisation of docs/v2-128/lean436/Priv/P16/SimSound.lean",
        )

        # 2. Cells.lean (exact algorithm of refine/port.py without its stale
        # ClockExcerpt.lean directory scan; checked against port436-runs.tsv).
        powers_text = (V2_DIR / "lean436/Sound/Powers.lean").read_text()
        start = powers_text.index("  have h0 := start x")
        cells = powers_text[start : powers_text.index("  exact separate", start)].strip() + "\n"

        def cell(i: int) -> str:
            row = next(r for r in cells.splitlines() if f"have h{i} :=" in r)
            return row[row.index("⟨") : row.index("⟩") + 1]

        cells_bytes = (
            f"import Sound.Powers\n"
            f"namespace V2.Refine\n"
            f"open V2.Sound V2.Sound.Certificate\n\n"
            f"theorem rootPowers {{K : Type}} [Field K] [CharP K p] (x : K) (hx : x^5 = x+6) :\n"
            f"    x^(2^31 : ℕ) = val x {cell(31)} ∧\n"
            f"    x^(2^32 : ℕ) = val x {cell(32)} ∧\n"
            f"    x^(2^62 : ℕ) = val x {cell(62)} := by\n"
            f"  {cells}\n"
            f"  exact ⟨h31,h32,h62⟩\n\n"
            f"#print axioms rootPowers\n"
            f"end V2.Refine\n"
        ).encode()
        assert sha256_bytes(cells_bytes) == "f0fd641a730e8b585d6dfc35add6d47c46776095b71cba4b090794576c17c7ef"
        generated["Cells"] = (
            "generated-refine",
            "gen:docs/v2-128/refine/port.py:Cells.lean",
            cells_bytes,
            "generated from docs/v2-128/lean436/Sound/Powers.lean",
        )

        # 3. refine/online_sources.py -> 13 Online*.lean modules
        on_dir = td_path / "online"
        on_dir.mkdir()
        subprocess.run(
            [sys.executable, "-B", str(V2_DIR / "refine/online_sources.py"), str(on_dir)],
            check=True,
        )
        for p in sorted(on_dir.glob("*.lean")):
            mod = p.stem
            generated[mod] = (
                "generated-refine",
                f"gen:docs/v2-128/refine/online_sources.py:{p.name}",
                p.read_bytes(),
                "generated from docs/v2-128/refine/*.lean",
            )

        # 4. redirect/reference.py -> Reference.lean
        ref_bytes = subprocess.check_output(
            [sys.executable, "-B", str(V2_DIR / "redirect/reference.py")]
        )
        generated["Reference"] = (
            "generated-redirect",
            "gen:docs/v2-128/redirect/reference.py",
            ref_bytes,
            "generated from docs/v2-128/lean436/Priv/P15/NonVacuity.lean",
        )

        # 5. redirect/coupling.py -> Coupling.lean
        coup_bytes = subprocess.check_output(
            [sys.executable, "-B", str(V2_DIR / "redirect/coupling.py")]
        )
        generated["Coupling"] = (
            "generated-redirect",
            "gen:docs/v2-128/redirect/coupling.py",
            coup_bytes,
            "generated from docs/v2-128/campaign/Simulation.lean",
        )

        # 6. redirect2/witness.py -> Witness.lean
        wit_bytes = subprocess.check_output(
            [sys.executable, "-B", str(V2_DIR / "redirect2/witness.py")]
        )
        generated["Witness"] = (
            "generated-redirect2",
            "gen:docs/v2-128/redirect2/witness.py",
            wit_bytes,
            "generated from docs/v2-128/lean436/Priv/P15/NonVacuity.lean",
        )

    sys.path.insert(0, str(V2_DIR / "priv3"))
    try:
        from generate import sources
        for mod, source in sources():
            assert mod not in generated
            generated[mod] = (
                "generated-priv3", "gen:docs/v2-128/priv3/generate.py", source.encode(),
                "PIN-3 privacy model and running counter",
            )
    finally:
        sys.path.pop(0)
    return generated


def load_observe_specs() -> dict[str, dict[str, object]]:
    """Load pinned Observe1..Observe48 specs generated from V2-PIN-6 Funs.lean (6449e344)."""
    hashes: dict[str, str] = {}
    with (REPLAY_DIR / "observe-pin5.tsv").open() as fh:
        for row in csv.DictReader(fh, delimiter="\t"):
            t = row["target"]
            if re.fullmatch(r"Observe\d+\.lean", t):
                hashes[t[:-5]] = row["source_sha256"]
    assert len(hashes) == 48, f"Expected 48 Observe modules in observe-pin5.tsv, got {len(hashes)}"
    specs: dict[str, dict[str, object]] = {}
    for k in range(1, 49):
        mod = f"Observe{k}"
        deps = ["Erase"] if k == 1 else [f"Observe{k - 1}"]
        if k == 4:
            deps.append("Branches")
        elif k == 10:
            deps.append("BranchBind")
        elif k == 30:
            deps.append("RowCase")
        specs[mod] = {
            "rule": "generated-refine-emit",
            "source_path": f"gen:docs/v2-128/port5b/stage.py:{mod}.lean",
            "sha256": hashes[mod],
            "deps": deps,
            "origin": "generated from V2-PIN-6 AspisV2/Funs.lean (6449e344) via port5b/stage.py",
        }
    return specs


def build_release_root_index() -> tuple[dict[str, tuple[str, pathlib.Path]], dict[str, list[tuple[str, str]]]]:
    """Index all Lean 4.36.0-rc2 release-eligible source roots.

    Returns (module_index, shadowed_inactive) where:
      - module_index maps module name -> (rule, path) for the active 4.36 release trees
      - shadowed_inactive records any duplicate filenames present across directories
        so collisions are explicitly surfaced.
    """
    # Active 4.36.0-rc2 roots in exact precedence order.
    # Note: lean-arklib/ contributes ONLY BCH.Bridge (its Sound/ and P4/ copies are
    # Lean 4.36.0 standalone mirrors excluded from the 4.36.0-rc2 release closure).
    # Note: refine/Forward.lean and refine/Audit.lean are unused Pass 4-7 files;
    # campaign/Forward.lean and campaign/Audit.lean own those names in campaign/.
    roots = [
        ("lean436", V2_DIR / "lean436", None),
        ("bchlink-vendor", V2_DIR / "bchlink/vendor", None),
        ("bchlink", V2_DIR / "bchlink", "BCHLink"),
        ("bch-bridge", V2_DIR / "lean-arklib", "BCH"),
        ("campaign", V2_DIR / "campaign", None),
        ("prefix", V2_DIR / "prefix", None),
        ("refine", V2_DIR / "refine", None),
        ("prover-refine2", V2_DIR / "prover-refine2", None),
        ("prover-refine3", V2_DIR / "prover-refine3", None),
        ("funds", V2_DIR, "funds"),
        ("funds2", V2_DIR, "funds2"),
        ("funds3", V2_DIR, "funds3"),
        ("funds4", V2_DIR, "funds4"),
        ("funds11", V2_DIR, "funds11"),
        ("funds12", V2_DIR, "funds12"),
        ("redirect", V2_DIR / "redirect", None),
        ("redirect2", V2_DIR / "redirect2", None),
        ("multirho", V2_DIR / "multirho", None),
        ("model", V2_DIR, "model"),
        ("priv3", V2_DIR, "priv3"),
    ]

    all_hits: dict[str, list[tuple[str, pathlib.Path]]] = defaultdict(list)
    for rule, root, sub in roots:
        scan = root if sub is None else root / sub
        for p in sorted(scan.rglob("*.lean")):
            rel = p.relative_to(root)
            if rule == "prover-refine2" and "simd-diff" in rel.parts:
                continue
            if rule == "bchlink" and "vendor" in rel.parts:
                continue
            if rule in ("campaign", "prefix") and "Referee" in rel.parts:
                continue
            if rule == "refine" and rel.parts[0] == "Referee":
                continue
            if rule == "refine" and rel.parts[:2] == ("rev", "Referee"):
                continue
            if rule in ("funds2", "funds3", "funds4", "model") and "Referee" in rel.parts:
                continue
            if rule == "redirect2" and "Referee" in rel.parts:
                continue
            if rule in ("prover-refine2", "prover-refine3", "multirho") and "Referee" in rel.parts:
                continue
            if rule == "lean436" and rel.parts[:2] == ("Cost3", "Referee"):
                continue
            mod = ".".join(rel.with_suffix("").parts)
            all_hits[mod].append((rule, p))

    selected: dict[str, tuple[str, pathlib.Path]] = {}
    duplicates: dict[str, list[tuple[str, str]]] = {}
    for mod, hits in sorted(all_hits.items()):
        if len(hits) > 1:
            duplicates[mod] = [(r, str(p.relative_to(REPO_ROOT))) for r, p in hits]
            # Campaign owns Forward and Audit; refine's unused copies are never imported.
            selected[mod] = hits[0]
        else:
            selected[mod] = hits[0]
    return selected, duplicates


def load_headlines() -> list[dict[str, str]]:
    path = REPLAY_DIR / "HEADLINES.tsv"
    with path.open() as fh:
        return list(csv.DictReader(fh, delimiter="\t"))


def validate_headlines(headlines: list[dict[str, str]], mod_index: dict[str, tuple[str, pathlib.Path]]) -> None:
    seen_decls = set()
    for i, row in enumerate(headlines, start=2):
        mod = row["module"]
        decl = row["declaration"]
        src_rel = row["source_path"]
        assert decl not in seen_decls, f"Duplicate headline declaration on line {i}: {decl}"
        seen_decls.add(decl)
        assert mod in mod_index, f"Headline module not in 4.36 index (line {i}): {mod}"
        _, path = mod_index[mod]
        assert str(path.relative_to(REPO_ROOT)) == src_rel, (
            f"Path mismatch on line {i}: {src_rel} != {path.relative_to(REPO_ROOT)}"
        )
        short = decl.rsplit(".", 1)[-1]
        text = strip_lean_comments(path.read_text())
        if not re.search(rf"\b(?:theorem|def|lemma|abbrev)\s+{re.escape(short)}\b", text):
            raise SystemExit(f"Declaration {decl} ({short}) not found in {src_rel}")


def compute_closure(
    root_modules: list[str],
    mod_index: dict[str, tuple[str, pathlib.Path]],
    generated_sources: dict[str, tuple[str, str, bytes, str]],
    observe_specs: dict[str, dict[str, object]],
) -> tuple[list[dict[str, str]], dict[str, list[str]], set[str]]:
    visited: set[str] = set()
    deps_map: dict[str, list[str]] = {}
    meta_map: dict[str, dict[str, str]] = {}
    ext_imports: set[str] = set()

    stack = list(dict.fromkeys(root_modules))
    while stack:
        mod = stack.pop()
        if mod in visited:
            continue
        visited.add(mod)

        if mod in EMITTED_SPECS or mod in observe_specs:
            spec = EMITTED_SPECS[mod] if mod in EMITTED_SPECS else observe_specs[mod]
            local_deps = []
            for d in spec["deps"]:
                if d.split(".", 1)[0] in EXTERNAL_ROOTS:
                    ext_imports.add(d)
                else:
                    local_deps.append(d)
                    if d not in visited:
                        stack.append(d)
            deps_map[mod] = local_deps
            meta_map[mod] = {
                "module": mod,
                "rule": str(spec["rule"]),
                "source_path": str(spec["source_path"]),
                "sha256": str(spec["sha256"]),
                "flags": "",
                "origin": str(spec["origin"]),
            }
            continue

        if mod in generated_sources:
            rule, src_label, content_bytes, origin = generated_sources[mod]
            raw_deps = parse_imports(content_bytes.decode())
            local_deps = []
            for d in raw_deps:
                if d.split(".", 1)[0] in EXTERNAL_ROOTS:
                    ext_imports.add(d)
                else:
                    local_deps.append(d)
                    if d not in visited:
                        stack.append(d)
            deps_map[mod] = local_deps
            meta_map[mod] = {
                "module": mod,
                "rule": rule,
                "source_path": src_label,
                "sha256": sha256_bytes(content_bytes),
                "flags": "",
                "origin": origin,
            }
            continue

        if mod not in mod_index:
            raise SystemExit(f"Unresolved module import: {mod}")

        rule, path = mod_index[mod]
        text = path.read_text()
        raw_deps = parse_imports(text)
        local_deps = []
        for d in raw_deps:
            if d.split(".", 1)[0] in EXTERNAL_ROOTS:
                ext_imports.add(d)
            else:
                local_deps.append(d)
                if d not in visited:
                    stack.append(d)
        deps_map[mod] = local_deps
        flags = "-DautoImplicit=false" if mod.startswith("ArkLib.") else ""
        meta_map[mod] = {
            "module": mod,
            "rule": rule,
            "source_path": str(path.relative_to(REPO_ROOT)),
            "sha256": sha256_file(path),
            "flags": flags,
            "origin": "repo:docs/v2-128",
        }

    # Deterministic Kahn topological sort (lexicographic tie-breaking).
    indeg: dict[str, int] = {m: 0 for m in visited}
    rev: dict[str, list[str]] = defaultdict(list)
    for m, ds in deps_map.items():
        for d in set(ds):
            rev[d].append(m)
            indeg[m] += 1

    heap = [m for m, deg in indeg.items() if deg == 0]
    heapq.heapify(heap)
    order: list[str] = []
    while heap:
        m = heapq.heappop(heap)
        order.append(m)
        for nxt in rev[m]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                heapq.heappush(heap, nxt)

    if len(order) != len(visited):
        cycle_nodes = sorted(visited - set(order))
        raise SystemExit(f"Cycle detected in module graph: {cycle_nodes[:10]}")

    rows = []
    for idx, m in enumerate(order, start=1):
        row = dict(meta_map[m])
        row["order"] = str(idx)
        row["deps_count"] = str(len(set(deps_map[m])))
        rows.append(row)
    return rows, deps_map, ext_imports


def per_headline_closure_check(
    headlines: list[dict[str, str]],
    deps_map: dict[str, list[str]],
) -> dict[str, dict[str, object]]:
    """Compute exact module count and emitted-project set for every headline module."""
    cache: dict[str, set[str]] = {}

    def reach(m: str) -> set[str]:
        if m in cache:
            return cache[m]
        res = {m}
        for d in deps_map[m]:
            res |= reach(d)
        cache[m] = res
        return res

    report = {}
    for row in headlines:
        m = row["module"]
        if m in report:
            continue
        cone = reach(m)
        emitted = sorted({x.split(".", 1)[0] for x in cone if x in EMITTED_SPECS})
        # Under funds4/joint_externals.py, AspisV2 and AspisV2Pool share TypesExternal
        # (and three concrete stdlib defs) and coexist in one Lean environment;
        # under model/joint_prover_externals.py, AspisV2 and AspisV2Prover share
        # TypesExternal and FunsExternal (2 types + 11 stdlib functions, zero axiom
        # duplication) and coexist in one Lean environment. AspisV2Pool and
        # AspisV2Prover remain disjoint.
        em_set = set(emitted)
        single_ok = (
            (len(em_set) <= 1)
            or (em_set == {"AspisV2", "AspisV2Pool"})
            or (em_set == {"AspisV2", "AspisV2Prover"})
        )
        report[m] = {
            "modules": len(cone),
            "emitted": emitted,
            "single_env_ok": single_ok,
        }
    return report


def render_selection_tsv(rows: list[dict[str, str]]) -> str:
    header = ["order", "module", "rule", "source_path", "sha256", "flags", "deps_count", "origin"]
    lines = ["\t".join(header)]
    for r in rows:
        lines.append("\t".join(r[k] for k in header))
    for name, kind, rel, rev, note in LIBRARY_PINS:
        lines.append("\t".join(["0", name, kind, rel, rev, "", "0", note]))
    for src_rel, stage_rel in FIXTURE_ASSETS:
        digest = sha256_file(REPO_ROOT / src_rel)
        lines.append("\t".join(["0", f"fixture:{stage_rel}", "fixture", src_rel, digest, "", "0", "elaboration-time binary fixture"]))
    return "\n".join(lines) + "\n"


def _classify_staged_module(mod: str, mod_index: dict[str, tuple[str, pathlib.Path]], staged_sha: str, observe_specs: dict[str, dict[str, object]]) -> tuple[str, str, str]:
    """Return (rule, source_path, origin) for a module in the staged V2-PIN-6 tree."""
    if mod in EMITTED_SPECS:
        sp = EMITTED_SPECS[mod]
        if staged_sha != sp["sha256"]:
            raise SystemExit(f"PIN-5 emitted hash mismatch for {mod}: got {staged_sha}, expected {sp['sha256']}")
        return str(sp["rule"]), str(sp["source_path"]), str(sp["origin"])
    if mod in observe_specs:
        sp = observe_specs[mod]
        if staged_sha != sp["sha256"]:
            raise SystemExit(f"PIN-5 Observe hash mismatch for {mod}: got {staged_sha}, expected {sp['sha256']}")
        return str(sp["rule"]), str(sp["source_path"]), str(sp["origin"])
    # Check direct unmodified repository files first (allows offline sha256 checking).
    direct_candidates: list[tuple[str, pathlib.Path]] = []
    if mod in mod_index:
        direct_candidates.append(mod_index[mod])
    rel = mod.replace(".", "/") + ".lean"
    if "." in mod:
        top = mod.split(".", 1)[0]
        if top == "f10":
            f10_p = V2_DIR / "funds10" / (mod.split(".", 1)[1] + ".lean")
            if f10_p.is_file():
                direct_candidates.append(("funds10", f10_p))
        elif top == "funds":
            direct_candidates.append(("funds", V2_DIR / rel))
        elif top == "funds2":
            direct_candidates.append(("funds2", V2_DIR / rel))
        elif top == "funds5":
            direct_candidates.append(("funds5", V2_DIR / rel))
        elif top in ("funds11", "funds12"):
            direct_candidates.append((top, V2_DIR / rel))
        elif top == "fgred":
            direct_candidates.append(("fgred", V2_DIR / rel))
        elif top == "d1sound":
            direct_candidates.append(("d1sound", V2_DIR / rel))
        elif top == "d1inst":
            direct_candidates.append(("d1inst", V2_DIR / rel))
        elif top == "d1route":
            direct_candidates.append(("d1route", V2_DIR / rel))
        elif top == "compose":
            direct_candidates.append(("compose", V2_DIR / rel))
        elif top == "compose4":
            direct_candidates.append(("compose4", V2_DIR / rel))
        elif top == "compose5":
            direct_candidates.append(("compose5", V2_DIR / rel))
        elif top == "compose6":
            direct_candidates.append(("compose6", V2_DIR / rel))
        elif top == "b3replay":
            direct_candidates.append(("b3replay", V2_DIR / rel))
    else:
        for rule, sub in (
            ("prover-refine5", "prover-refine5"),
            ("prover7", "prover7"),
            ("prover8", "prover8"),
            ("prover9", "prover9"),
            ("prover10", "prover10"),
            ("prover11", "prover11"),
            ("prover12", "prover12"),
            ("prover13", "prover13"),
            ("prover14", "prover14"),
        ):
            p = V2_DIR / sub / f"{mod}.lean"
            if p.is_file():
                direct_candidates.append((rule, p))
    for rule, p in direct_candidates:
        if p.is_file() and sha256_file(p) == staged_sha:
            return rule, str(p.relative_to(REPO_ROOT)), "repo:docs/v2-128"
    # Otherwise staged/generated by stage_pin5.py / stage_pin6.py overlays.
    top = mod.split(".", 1)[0] if "." in mod else ""
    if top == "f10":
        return "generated-funds10", f"gen:docs/v2-128/compose/stage_funds10.py:{rel}", "staged via compose/stage_funds10.py (V2-PIN-6 Pool 3083671b)"
    if top == "compose":
        return "generated-compose", f"gen:docs/v2-128/compose/interfaces.py:{rel}", "staged via compose/{interfaces,serial}.py"
    if top == "compose4":
        return "generated-compose4", f"gen:docs/v2-128/compose4/stage.py:{rel}", "staged via compose4/stage.py"
    if top == "compose5":
        return "generated-compose5", f"gen:docs/v2-128/compose6/snapshot.py:{rel}", "staged via compose6/snapshot.py (real PIN-5 ELF digests)"
    if top == "compose6":
        return "generated-compose6", f"gen:docs/v2-128/compose6/codecs.py:{rel}", "staged via compose6/codecs.py"
    if top in ("d1sound", "d1inst", "d1route", "Priv3"):
        return f"generated-{top.lower()}", f"gen:docs/v2-128/port5b/stage.py:{rel}", "staged via port5b/stage.py --with-prover5"
    if mod in ("Checkpoints6",):
        return "generated-prover-refine5", f"gen:docs/v2-128/port5b/checkpoints.py:{rel}", "generated from V2-PIN-6 AspisV2Prover/Funs.lean (16506334)"
    if mod.startswith(("Part14_", "Join14_")) or mod == "Interior14":
        return "generated-prover14-chunk", f"gen:docs/v2-128/prover14/generate.py:{rel}", "generated from prover14/generate.py (chunks.tsv verified)"
    if mod.startswith("Digest14_"):
        return "generated-prover14-digest", f"gen:docs/v2-128/prover14/transcript.py:{rel}", "generated from prover14/transcript.py"
    if mod.endswith("7"):
        return "generated-prover7", f"gen:docs/v2-128/prover7:{rel}", "staged via prover7/{fixture,checkpoint}.py"
    if mod.endswith("8"):
        return "generated-prover8", f"gen:docs/v2-128/prover8:{rel}", "staged via prover8 generators"
    if mod.endswith("9"):
        return "generated-prover9", f"gen:docs/v2-128/prover9:{rel}", "staged via prover9 generators"
    if mod.endswith("10"):
        return "generated-prover10", f"gen:docs/v2-128/prover10:{rel}", "staged via prover10 generators"
    if mod.endswith("11"):
        return "generated-prover11", f"gen:docs/v2-128/prover11:{rel}", "staged via prover11 generators"
    if mod.endswith("12"):
        return "generated-prover12", f"gen:docs/v2-128/prover12:{rel}", "staged via prover12 generators"
    if mod.endswith("14") or "_14_" in mod or re.match(r"^(?:After|Half|RowData)14_\d+$", mod):
        return "generated-prover14", f"gen:docs/v2-128/prover14:{rel}", "staged via prover14 generators"
    return "generated-port5b", f"gen:docs/v2-128/port5b/stage.py:{rel}", "staged via port5b/stage.py --with-prover5"


def compute_staged_closure(
    src_dir: pathlib.Path,
    headlines: list[dict[str, str]],
    mod_index: dict[str, tuple[str, pathlib.Path]],
    observe_specs: dict[str, dict[str, object]],
) -> tuple[list[dict[str, str]], dict[str, list[str]], set[str]]:
    """Compute exact topological closure from a staged V2-PIN-6 src/ tree."""
    main_headlines = [r for r in headlines if r["group"] not in COUPLING_LANE_GROUPS and r["group"] not in CONE_LANE_GROUPS]
    root_mods = list(dict.fromkeys(r["module"] for r in main_headlines))
    # Also include the two isolation-probe modules so they are verified in every replay.
    for probe in ("compose5.Isolation", "compose6.Isolation", "funds11.Isolation", "funds11.NonVacuity", "funds12.Isolation", "funds12.Step3Discharge"):
        if (src_dir / (probe.replace(".", "/") + ".lean")).is_file() and probe not in root_mods:
            root_mods.append(probe)
    visited: set[str] = set()
    deps_map: dict[str, list[str]] = {}
    meta_map: dict[str, dict[str, str]] = {}
    ext_imports: set[str] = set()

    stack = list(root_mods)
    while stack:
        mod = stack.pop()
        if mod in visited:
            continue
        visited.add(mod)
        p = src_dir / (mod.replace(".", "/") + ".lean")
        if not p.is_file():
            raise SystemExit(f"Unresolved module in staged V2-PIN-6 tree: {mod}")
        raw_deps = parse_imports(p.read_text())
        local_deps: list[str] = []
        for d in raw_deps:
            if d.split(".", 1)[0] in EXTERNAL_ROOTS:
                ext_imports.add(d)
            else:
                local_deps.append(d)
                if d not in visited:
                    stack.append(d)
        deps_map[mod] = local_deps
        digest = sha256_file(p)
        rule, src_label, origin = _classify_staged_module(mod, mod_index, digest, observe_specs)
        flags = "-DautoImplicit=false" if mod.startswith("ArkLib.") else ""
        meta_map[mod] = {
            "module": mod,
            "rule": rule,
            "source_path": src_label,
            "sha256": digest,
            "flags": flags,
            "origin": origin,
        }

    # Verify zero excluded directories leaked into closure.
    for row in meta_map.values():
        sp = row["source_path"]
        if "/coupling6/" in sp:
            raise SystemExit(f"Excluded directory leaked into closure: {sp}")

    indeg: dict[str, int] = {m: 0 for m in visited}
    rev: dict[str, list[str]] = defaultdict(list)
    for m, ds in deps_map.items():
        for d in set(ds):
            rev[d].append(m)
            indeg[m] += 1
    heap = [m for m, deg in indeg.items() if deg == 0]
    heapq.heapify(heap)
    order: list[str] = []
    while heap:
        m = heapq.heappop(heap)
        order.append(m)
        for nxt in rev[m]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                heapq.heappush(heap, nxt)
    if len(order) != len(visited):
        cycle_nodes = sorted(visited - set(order))
        raise SystemExit(f"Cycle detected in staged V2-PIN-6 graph: {cycle_nodes[:10]}")

    rows = []
    for idx, m in enumerate(order, start=1):
        row = dict(meta_map[m])
        row["order"] = str(idx)
        row["deps_count"] = str(len(set(deps_map[m])))
        rows.append(row)
    return rows, deps_map, ext_imports


def verify_selection_offline(out_path: pathlib.Path, headlines: list[dict[str, str]], observe_specs: dict[str, dict[str, object]]) -> int:
    """Offline check of committed V2-PIN-6 SELECTION-V2.tsv without raw emission dirs."""
    if not out_path.is_file():
        print(f"FAIL: missing {out_path}", file=sys.stderr)
        return 1
    sel_rows = list(csv.DictReader(out_path.open(), delimiter="\t"))
    compiled: dict[str, dict[str, str]] = {}
    lib_rows = []
    fixture_rows = []
    for r in sel_rows:
        rule = r["rule"]
        if rule in ("toolchain", "library"):
            lib_rows.append(r)
            continue
        if rule == "fixture":
            fixture_rows.append(r)
            continue
        mod = r["module"]
        if mod in compiled:
            print(f"FAIL: duplicate module in SELECTION-V2.tsv: {mod}", file=sys.stderr)
            return 1
        for bad in FORBIDDEN_SUPERSEDED_HASHES:
            if r["sha256"].startswith(bad):
                print(f"FAIL: superseded PIN-2/3/4 hash {bad} in SELECTION-V2.tsv for {mod}", file=sys.stderr)
                return 1
        if "/coupling6/" in r["source_path"]:
            print(f"FAIL: excluded dir in SELECTION-V2.tsv: {r['source_path']}", file=sys.stderr)
            return 1
        compiled[mod] = r

    # Verify all 12 emitted V2-PIN-6 modules.
    for mod, sp in EMITTED_SPECS.items():
        if mod not in compiled:
            print(f"FAIL: missing V2-PIN-6 emitted module {mod}", file=sys.stderr)
            return 1
        if compiled[mod]["sha256"] != sp["sha256"]:
            print(f"FAIL: emitted hash mismatch for {mod}: {compiled[mod]['sha256']} != {sp['sha256']}", file=sys.stderr)
            return 1

    # Verify all 48 Observe modules match V2-PIN-6 observe-pin5.tsv.
    for mod, sp in observe_specs.items():
        if mod in compiled and compiled[mod]["sha256"] != sp["sha256"]:
            print(f"FAIL: Observe hash mismatch for {mod}", file=sys.stderr)
            return 1

    # Verify every repo-backed file hash on disk.
    repo_checked = 0
    for mod, r in compiled.items():
        sp = r["source_path"]
        if sp.startswith(("emit:", "gen:")):
            continue
        p = REPO_ROOT / sp
        if not p.is_file():
            print(f"FAIL: missing repo source {sp} for {mod}", file=sys.stderr)
            return 1
        got = sha256_file(p)
        if got != r["sha256"]:
            print(f"FAIL: hash mismatch for {mod} ({sp}): {got} != {r['sha256']}", file=sys.stderr)
            return 1
        repo_checked += 1

    # Verify every fixture file hash on disk.
    expected_fx = {(src, st): sha256_file(REPO_ROOT / src) for src, st in FIXTURE_ASSETS}
    if len(fixture_rows) != len(FIXTURE_ASSETS):
        print(f"FAIL: fixture count mismatch: {len(fixture_rows)} != {len(FIXTURE_ASSETS)}", file=sys.stderr)
        return 1
    for fr in fixture_rows:
        st = fr["module"].split("fixture:", 1)[1]
        key = (fr["source_path"], st)
        if key not in expected_fx or fr["sha256"] != expected_fx[key]:
            print(f"FAIL: fixture mismatch for {fr['module']}", file=sys.stderr)
            return 1

    # Verify SELECTION-COUPLING.tsv for isolated coupling overlay lanes.
    coupling_path = REPLAY_DIR / "SELECTION-COUPLING.tsv"
    coupling_by_lane: dict[str, set[str]] = defaultdict(set)
    coupling_count = 0
    if coupling_path.is_file():
        for cr in csv.DictReader(coupling_path.open(), delimiter="\t"):
            lane = cr["lane"]
            mod = cr["module"]
            if "/coupling6/" in cr["source_path"]:
                print(f"FAIL: excluded dir in SELECTION-COUPLING.tsv: {cr['source_path']}", file=sys.stderr)
                return 1
            sp = cr["source_path"]
            if not sp.startswith("gen:"):
                p = REPO_ROOT / sp
                if not p.is_file():
                    print(f"FAIL: missing coupling source {sp} for {lane}:{mod}", file=sys.stderr)
                    return 1
                if sha256_file(p) != cr["sha256"]:
                    print(f"FAIL: hash mismatch for {lane}:{mod} ({sp})", file=sys.stderr)
                    return 1
            coupling_by_lane[lane].add(mod)
            coupling_count += 1
    else:
        print(f"FAIL: missing {coupling_path}", file=sys.stderr)
        return 1

    # Verify every headline module is present in its manifest and declaration exists in source.
    seen_decls = set()
    for i, r in enumerate(headlines, start=2):
        decl = r["declaration"]
        mod = r["module"]
        grp = r["group"]
        if decl in seen_decls:
            print(f"FAIL: duplicate headline declaration on line {i}: {decl}", file=sys.stderr)
            return 1
        seen_decls.add(decl)
        if grp in COUPLING_LANE_GROUPS:
            lane = COUPLING_LANE_GROUPS[grp]
            if mod not in coupling_by_lane[lane]:
                print(f"FAIL: coupling headline module missing from SELECTION-COUPLING.tsv ({lane}): {mod}", file=sys.stderr)
                return 1
        elif grp in CONE_LANE_GROUPS:
            pass
        elif mod not in compiled:
            print(f"FAIL: headline module missing from SELECTION-V2.tsv: {mod}", file=sys.stderr)
            return 1
        sp = REPO_ROOT / r["source_path"]
        if not sp.is_file():
            print(f"FAIL: missing headline source_path: {sp}", file=sys.stderr)
            return 1
        if sp.suffix == ".lean":
            short = decl.rsplit(".", 1)[-1]
            text = strip_lean_comments(sp.read_text())
            if not re.search(rf"\b(?:theorem|def|lemma|abbrev|noncomputable\s+def|noncomputable\s+theorem|instance)\s+(?:[A-Za-z0-9_]+\.)*{re.escape(short)}\b", text):
                print(f"FAIL: declaration {decl} not found in {sp}", file=sys.stderr)
                return 1

    # Verify topological order integers are contiguous 1..N.
    orders = [int(r["order"]) for r in sel_rows if r["rule"] not in ("toolchain", "library", "fixture")]
    if orders != list(range(1, len(compiled) + 1)):
        print("FAIL: non-contiguous topological order in SELECTION-V2.tsv", file=sys.stderr)
        return 1

    by_rule: dict[str, int] = defaultdict(int)
    for r in compiled.values():
        by_rule[r["rule"]] += 1
    print(f"OK: SELECTION-V2.tsv matches V2-PIN-6 ({len(compiled)} compiled modules, {repo_checked} repo hashes checked, {len(headlines)} headlines, {len(lib_rows)} library pins, {len(fixture_rows)} fixtures)")
    print(f"OK: SELECTION-COUPLING.tsv matches V2-PIN-6 ({coupling_count} overlay modules across lanes: {', '.join(sorted(coupling_by_lane))})")
    print("OK: V2-PIN-6 emitted targets: AspisV2.Funs=6449e344, AspisV2Prover.Funs=16506334, AspisV2Pool.Funs=3083671b")
    print("OK: zero superseded PIN-2/3/4 hashes; excluded dir coupling6/ absent")
    print("NOTE: SELECTION-MODEL4.tsv and SELECTION-MODEL5.tsv are retired PIN-3 snapshots (not in V2-PIN-6 selection; pass --check-legacy to inspect)")
    print("Rule breakdown:")
    for rule, count in sorted(by_rule.items()):
        print(f"  {rule:24s}: {count}")
    return 0


def verify_pin8_offline() -> int:
    """Offline check of committed V2-PIN-8 SELECTION-PIN8.tsv and HEADLINES-PIN8.tsv."""
    sel_path = REPLAY_DIR / "SELECTION-PIN8.tsv"
    head_path = REPLAY_DIR / "HEADLINES-PIN8.tsv"
    audit_path = REPLAY_DIR / "AuditPin8.lean"
    for p in (sel_path, head_path, audit_path):
        if not p.is_file():
            print(f"FAIL: missing {p}", file=sys.stderr)
            return 1

    sel_text = sel_path.read_text()
    head_text = head_path.read_text()
    if re.search(r"/Users/|/home/", sel_text + head_text):
        print("FAIL: host/user path leaked into PIN-8 manifest", file=sys.stderr)
        return 1

    sel_rows = list(csv.DictReader(sel_path.open(), delimiter="\t"))
    orders = [int(r["order"]) for r in sel_rows]
    if orders != list(range(1, len(sel_rows) + 1)):
        print("FAIL: non-contiguous order in SELECTION-PIN8.tsv", file=sys.stderr)
        return 1

    by_node: dict[tuple[bool, str], dict[str, str]] = {}
    by_pkg_mod: dict[tuple[str, str], dict[str, str]] = {}
    by_mod: dict[str, list[dict[str, str]]] = defaultdict(list)
    superseded = (
        *FORBIDDEN_SUPERSEDED_HASHES,
        "323ccaad", "5b6689ea", "6dd16b61",  # PIN-5
        "6449e344", "3083671b",              # PIN-6 verifier/pool
    )
    for r in sel_rows:
        p, m, h = r["package"], r["module"], r["sha256"]
        node = (p == "pin5_base", m)
        if node in by_node:
            print(f"FAIL: duplicate node in SELECTION-PIN8.tsv: {node}", file=sys.stderr)
            return 1
        for bad in superseded:
            if h.startswith(bad):
                print(f"FAIL: superseded hash {bad} in SELECTION-PIN8.tsv for {p}:{m}", file=sys.stderr)
                return 1
        by_node[node] = r
        by_pkg_mod[(p, m)] = r
        by_mod[m].append(r)

    # 1. Verify all 2,829 PIN-7 modules match pin7close/clean/runs.tsv byte-for-byte.
    p7_rows = [
        r for r in csv.DictReader((V2_DIR / "pin7close/clean/runs.tsv").open(), delimiter="\t")
        if r["package"] != "audit"
    ]
    assert len(p7_rows) == 2829
    for r in p7_rows:
        key = (r["package"], r["module"])
        if key not in by_pkg_mod:
            print(f"FAIL: missing PIN-7 module {key} in SELECTION-PIN8.tsv", file=sys.stderr)
            return 1
        if by_pkg_mod[key]["sha256"] != r["source_sha256"]:
            print(f"FAIL: PIN-7 hash mismatch for {key}", file=sys.stderr)
            return 1

    # 2. Verify pinned PIN-7 and PIN-8 emitted translation hashes.
    expected_emitted = {
        ("pin5_base", "AspisV2.Funs"): "34321ed909a7ea23",
        ("run/ext10", "AspisV2.Funs"): "34321ed909a7ea23",
        ("run/main_cone10", "AspisV2Pool.Funs"): "25c09b9f14654ad6",
        ("run/ext10", "AspisV2Prover.Funs"): "16506334836f688a",
        ("run/client", "AspisV2Client.Funs"): "83aeeae310a2aec9",
        ("pin8_emit", "AspisV2Pin8.Types"): "95c3b92e15ccaf7d",
        ("pin8_emit", "AspisV2Pin8.Funs"): "e2a853554f019664",
        ("pin8_emit", "AspisV2ProverPin8.Types"): "033e89a5516c495a",
        ("pin8_emit", "AspisV2ProverPin8.Funs"): "a02d0efcd3b8931b",
        ("pin8_emit", "AspisV2ClientPin8.Types"): "47a143d97d32b3a6",
        ("pin8_emit", "AspisV2ClientPin8.FunsExternal"): "a4f64e5732aca6a5",
        ("pin8_emit", "AspisV2ClientPin8.Funs"): "ba0dad1c141cbea6",
        ("AspisTree16", "AspisTree16.Funs"): "69a40d876f03fbc3",
    }
    for key, prefix in expected_emitted.items():
        if key not in by_pkg_mod or not by_pkg_mod[key]["sha256"].startswith(prefix):
            got = by_pkg_mod[key]["sha256"][:16] if key in by_pkg_mod else "MISSING"
            print(f"FAIL: emitted hash mismatch for {key}: got {got}, expected prefix {prefix}", file=sys.stderr)
            return 1

    # 3. Verify every repo-backed source file SHA-256 on disk.
    repo_checked = 0
    for r in sel_rows:
        sp = r["source_path"]
        if sp.startswith("docs/"):
            p = REPO_ROOT / sp
            if not p.is_file():
                print(f"FAIL: missing repo source {sp} for {r['module']}", file=sys.stderr)
                return 1
            got = sha256_file(p)
            if got != r["sha256"]:
                print(f"FAIL: hash mismatch for {r['module']} ({sp}): {got} != {r['sha256']}", file=sys.stderr)
                return 1
            repo_checked += 1

    # 4. Verify complete coverage of nkmodel, nkrefine (+ AspisTree16), nkwallet/{mask,arith,join}.
    def to_manifest_rel(p: pathlib.Path) -> str:
        rel = str(p.relative_to(REPO_ROOT))
        if rel.startswith("proofs/v2/"):
            return "docs/v2-128/" + rel[len("proofs/v2/"):]
        return rel

    expected_nk_paths: set[str] = set()
    for p in (V2_DIR / "nkmodel").rglob("*.lean"):
        expected_nk_paths.add(to_manifest_rel(p))
    for p in (V2_DIR / "nkrefine").rglob("*.lean"):
        expected_nk_paths.add(to_manifest_rel(p))
    for lane in ("mask", "arith", "join"):
        for p in (V2_DIR / "nkwallet" / lane).glob("*.lean"):
            expected_nk_paths.add(to_manifest_rel(p))
    manifest_paths = {r["source_path"] for r in sel_rows}
    missing_nk = sorted(expected_nk_paths - manifest_paths)
    if missing_nk:
        print(f"FAIL: NK repo files missing from SELECTION-PIN8.tsv ({len(missing_nk)}): {missing_nk[:5]}", file=sys.stderr)
        return 1

    # 5. Verify b3model and b3rank hashes match committed checks.tsv.
    b3m_hashes = {r["module"]: r["sha256"] for r in csv.DictReader((V2_DIR / "b3model/checks.tsv").open(), delimiter="\t")}
    b3r_hashes = {r["module"]: r["sha256"] for r in csv.DictReader((V2_DIR / "b3rank/checks.tsv").open(), delimiter="\t")}
    for r in sel_rows:
        if r["rule"] == "b3model" and b3m_hashes.get(r["module"]) != r["sha256"]:
            print(f"FAIL: b3model hash mismatch for {r['module']}", file=sys.stderr)
            return 1
        if r["rule"] == "b3rank" and b3r_hashes.get(r["module"]) != r["sha256"]:
            print(f"FAIL: b3rank hash mismatch for {r['module']}", file=sys.stderr)
            return 1

    # 6. Verify HEADLINES-PIN8.tsv modules, declarations, and AuditPin8.lean coverage.
    headlines = list(csv.DictReader(head_path.open(), delimiter="\t"))
    audit_prints = set(re.findall(r"^#print axioms\s+(\S+)", audit_path.read_text(), re.M))
    seen_decls: set[str] = set()
    for i, r in enumerate(headlines, start=2):
        decl = r["declaration"]
        key = (r["package"], r["module"])
        if decl in seen_decls:
            print(f"FAIL: duplicate headline {decl} on line {i}", file=sys.stderr)
            return 1
        seen_decls.add(decl)
        if key not in by_pkg_mod:
            print(f"FAIL: headline {decl} module {key} missing from SELECTION-PIN8.tsv", file=sys.stderr)
            return 1
        if r["audit_module"] == "AuditPin8" and decl not in audit_prints:
            print(f"FAIL: headline {decl} missing from AuditPin8.lean", file=sys.stderr)
            return 1
        sp = REPO_ROOT / r["source_path"]
        if not sp.is_file():
            print(f"FAIL: missing headline source {sp}", file=sys.stderr)
            return 1
        short = decl.rsplit(".", 1)[-1]
        text = strip_lean_comments(sp.read_text())
        if not re.search(rf"\b(?:theorem|def|lemma|abbrev|noncomputable\s+def|noncomputable\s+theorem|instance)\s+(?:[A-Za-z0-9_]+\.)*{re.escape(short)}\b", text):
            print(f"FAIL: declaration {decl} not found in {sp}", file=sys.stderr)
            return 1

    by_rule: dict[str, int] = defaultdict(int)
    for r in sel_rows:
        by_rule[r["rule"]] += 1
    print(f"OK: SELECTION-PIN8.tsv matches V2-PIN-8 tree ({len(sel_rows)} modules: 2829 PIN-7 + {len(sel_rows) - 2829} PIN-8/b3/Cost3, {repo_checked} repo SHA-256 verified, {len(headlines)} headlines)")
    print("OK: pinned translations: AspisV2=34321ed9, AspisV2Pool=25c09b9f, AspisV2Prover=16506334, AspisV2Client=83aeeae3, AspisV2Pin8=a99cc563(staged e2a85355), AspisV2ProverPin8=4c82b27d(staged a02d0efc), AspisV2ClientPin8=d9787e0d(staged ba0dad1c), AspisTree16=69a40d87")
    print("Rule breakdown:")
    for rule, count in sorted(by_rule.items()):
        print(f"  {rule:24s}: {count}")
    return 0


def verify_pin9_offline() -> int:
    """Verify SELECTION-PIN9.tsv and HEADLINES-PIN9.tsv against the repository tree."""
    sel_path = REPLAY_DIR / "SELECTION-PIN9.tsv"
    head_path = REPLAY_DIR / "HEADLINES-PIN9.tsv"
    audit_path = REPLAY_DIR / "AuditPin9.lean"
    for p in (sel_path, head_path, audit_path):
        if not p.is_file():
            print(f"FAIL: missing {p}", file=sys.stderr)
            return 1

    sel_rows = list(csv.DictReader(sel_path.open(), delimiter="\t"))
    orders = [int(r["order"]) for r in sel_rows]
    if orders != list(range(1, len(sel_rows) + 1)):
        print("FAIL: non-contiguous order in SELECTION-PIN9.tsv", file=sys.stderr)
        return 1

    by_node: dict[tuple[bool, str], dict[str, str]] = {}
    by_pkg_mod: dict[tuple[str, str], dict[str, str]] = {}
    superseded = (
        *FORBIDDEN_SUPERSEDED_HASHES,
        "323ccaad", "5b6689ea", "6dd16b61",  # PIN-5
        "6449e344", "3083671b",              # PIN-6 verifier/pool
        "a99cc563", "e2a85355",              # PIN-8 verifier
        "4c82b27d", "a02d0efc",              # PIN-8 prover
        "d9787e0d", "ba0dad1c",              # PIN-8 client
    )
    for r in sel_rows:
        p, m, h = r["package"], r["module"], r["sha256"]
        node = (p == "pin5_base", m)
        if node in by_node:
            print(f"FAIL: duplicate node in SELECTION-PIN9.tsv: {node}", file=sys.stderr)
            return 1
        for bad in superseded:
            if h.startswith(bad):
                print(f"FAIL: superseded hash {bad} in SELECTION-PIN9.tsv for {p}:{m}", file=sys.stderr)
                return 1
        by_node[node] = r
        by_pkg_mod[(p, m)] = r

    # 1. Verify all 2,829 PIN-7 modules match pin7close/clean/runs.tsv byte-for-byte.
    p7_rows = [
        r for r in csv.DictReader((V2_DIR / "pin7close/clean/runs.tsv").open(), delimiter="\t")
        if r["package"] != "audit"
    ]
    assert len(p7_rows) == 2829
    for r in p7_rows:
        key = (r["package"], r["module"])
        if key not in by_pkg_mod:
            print(f"FAIL: missing PIN-7 module {key} in SELECTION-PIN9.tsv", file=sys.stderr)
            return 1
        if by_pkg_mod[key]["sha256"] != r["source_sha256"]:
            print(f"FAIL: PIN-7 hash mismatch for {key}", file=sys.stderr)
            return 1

    # 2. Verify pinned PIN-7 and PIN-9 emitted translation hashes.
    expected_emitted = {
        ("pin5_base", "AspisV2.Funs"): "34321ed909a7ea23",
        ("run/ext10", "AspisV2.Funs"): "34321ed909a7ea23",
        ("run/main_cone10", "AspisV2Pool.Funs"): "25c09b9f14654ad6",
        ("run/ext10", "AspisV2Prover.Funs"): "16506334836f688a",
        ("run/client", "AspisV2Client.Funs"): "83aeeae310a2aec9",
        ("pin9_emit", "AspisV2Pin8.Types"): "95c3b92e15ccaf7d",
        ("pin9_emit", "AspisV2Pin8.Funs"): "2242cb7cd0c18d8d",
        ("pin9_emit", "AspisV2ProverPin8.Types"): "033e89a5516c495a",
        ("pin9_emit", "AspisV2ProverPin8.Funs"): "0d55bb20b71fb15a",
        ("pin9_emit", "AspisV2ClientPin8.Types"): "47a143d97d32b3a6",
        ("pin9_emit", "AspisV2ClientPin8.FunsExternal"): "a4f64e5732aca6a5",
        ("pin9_emit", "AspisV2ClientPin8.Funs"): "6c28aeaaf4be3c2d",
        ("AspisTree16", "AspisTree16.Funs"): "69a40d876f03fbc3",
    }
    for key, prefix in expected_emitted.items():
        if key not in by_pkg_mod or not by_pkg_mod[key]["sha256"].startswith(prefix):
            got = by_pkg_mod[key]["sha256"][:16] if key in by_pkg_mod else "MISSING"
            print(f"FAIL: emitted hash mismatch for {key}: got {got}, expected prefix {prefix}", file=sys.stderr)
            return 1

    # 3. Verify every repo-backed source file SHA-256 on disk.
    repo_checked = 0
    for r in sel_rows:
        sp = r["source_path"]
        if sp.startswith("docs/"):
            p = REPO_ROOT / sp
            if not p.is_file():
                print(f"FAIL: missing repo source {sp} for {r['module']}", file=sys.stderr)
                return 1
            got = sha256_file(p)
            if got != r["sha256"]:
                print(f"FAIL: hash mismatch for {r['module']} ({sp}): {got} != {r['sha256']}", file=sys.stderr)
                return 1
            repo_checked += 1

    # 4. Verify complete coverage of nkmodel, nkrefine (+ AspisTree16), nkwallet/{mask,arith,join} and complete9.
    def to_manifest_rel(p: pathlib.Path) -> str:
        rel = str(p.relative_to(REPO_ROOT))
        if rel.startswith("proofs/v2/"):
            return "docs/v2-128/" + rel[len("proofs/v2/"):]
        return rel

    expected_paths: set[str] = set()
    for d in ("nkmodel", "nkrefine", "complete9"):
        for p in (V2_DIR / d).rglob("*.lean"):
            expected_paths.add(to_manifest_rel(p))
    for lane in ("mask", "arith", "join"):
        for p in (V2_DIR / "nkwallet" / lane).glob("*.lean"):
            expected_paths.add(to_manifest_rel(p))
    manifest_paths = {r["source_path"] for r in sel_rows}
    missing = sorted(expected_paths - manifest_paths)
    if missing:
        print(f"FAIL: PIN-9 repo files missing from SELECTION-PIN9.tsv ({len(missing)}): {missing[:5]}", file=sys.stderr)
        return 1

    # 5. Verify b3model and b3rank hashes match committed checks.tsv.
    b3m_hashes = {r["module"]: r["sha256"] for r in csv.DictReader((V2_DIR / "b3model/checks.tsv").open(), delimiter="\t")}
    b3r_hashes = {r["module"]: r["sha256"] for r in csv.DictReader((V2_DIR / "b3rank/checks.tsv").open(), delimiter="\t")}
    for r in sel_rows:
        if r["rule"] == "b3model" and b3m_hashes.get(r["module"]) != r["sha256"]:
            print(f"FAIL: b3model hash mismatch for {r['module']}", file=sys.stderr)
            return 1
        if r["rule"] == "b3rank" and b3r_hashes.get(r["module"]) != r["sha256"]:
            print(f"FAIL: b3rank hash mismatch for {r['module']}", file=sys.stderr)
            return 1

    # 6. Verify HEADLINES-PIN9.tsv modules, declarations, and AuditPin9.lean coverage.
    headlines = list(csv.DictReader(head_path.open(), delimiter="\t"))
    audit_prints = set(re.findall(r"^#print axioms\s+(\S+)", audit_path.read_text(), re.M))
    seen_decls: set[str] = set()
    for i, r in enumerate(headlines, start=2):
        decl = r["declaration"]
        key = (r["package"], r["module"])
        if decl in seen_decls:
            print(f"FAIL: duplicate headline {decl} on line {i}", file=sys.stderr)
            return 1
        seen_decls.add(decl)
        if key not in by_pkg_mod:
            print(f"FAIL: headline {decl} module {key} missing from SELECTION-PIN9.tsv", file=sys.stderr)
            return 1
        if r["audit_module"] == "AuditPin9" and decl not in audit_prints:
            print(f"FAIL: headline {decl} missing from AuditPin9.lean", file=sys.stderr)
            return 1
        sp = REPO_ROOT / r["source_path"]
        if not sp.is_file():
            print(f"FAIL: missing headline source {sp}", file=sys.stderr)
            return 1
        short = decl.rsplit(".", 1)[-1]
        text = strip_lean_comments(sp.read_text())
        if not re.search(rf"\b(?:theorem|def|lemma|abbrev|noncomputable\s+def|noncomputable\s+theorem|instance)\s+(?:[A-Za-z0-9_]+\.)*{re.escape(short)}\b", text):
            print(f"FAIL: declaration {decl} not found in {sp}", file=sys.stderr)
            return 1

    by_rule: dict[str, int] = defaultdict(int)
    for r in sel_rows:
        by_rule[r["rule"]] += 1
    print(f"OK: SELECTION-PIN9.tsv matches V2-PIN-9 tree ({len(sel_rows)} modules: 2829 PIN-7 + {len(sel_rows) - 2829} PIN-9/complete9/b3/Cost3, {repo_checked} repo SHA-256 verified, {len(headlines)} headlines)")
    print("OK: pinned translations: AspisV2=34321ed9, AspisV2Pool=25c09b9f, AspisV2Prover=16506334, AspisV2Client=83aeeae3, AspisV2Pin8=3d002b03(staged 2242cb7c), AspisV2ProverPin8=1e91640d(staged 0d55bb20), AspisV2ClientPin8=86239948(staged 6c28aeaa), AspisTree16=69a40d87")
    print("Rule breakdown:")
    for rule, count in sorted(by_rule.items()):
        print(f"  {rule:24s}: {count}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="Verify SELECTION-PIN9.tsv and HEADLINES-PIN9.tsv against repository tree")
    ap.add_argument("--check-pin8-legacy", action="store_true", help="Verify retired PIN-8 SELECTION-PIN8.tsv")
    ap.add_argument("--check-pin6-legacy", action="store_true", help="Verify retired PIN-6 SELECTION-V2.tsv")
    ap.add_argument("--write", action="store_true", help="Write SELECTION-V2.tsv from staged tree")
    ap.add_argument("--staged-src", type=pathlib.Path, default=None, help="Pre-staged src/ directory")
    ap.add_argument("--verifier-raw", type=pathlib.Path, default=None, help="Raw AspisV2 emission dir")
    ap.add_argument("--prover-raw", type=pathlib.Path, default=None, help="Raw AspisV2Prover emission dir")
    ap.add_argument("--pool-raw", type=pathlib.Path, default=None, help="Raw AspisV2Pool emission dir")
    ap.add_argument("--check-legacy", action="store_true", help="Also verify retired PIN-3 SELECTION-MODEL4/5 manifests")
    args = ap.parse_args()

    if args.check_pin8_legacy:
        return verify_pin8_offline()

    if args.check and not args.staged_src and not args.check_pin6_legacy and not (args.verifier_raw and args.prover_raw and args.pool_raw):
        return verify_pin9_offline()

    headlines = load_headlines()
    observe_specs = load_observe_specs()
    out_path = REPLAY_DIR / "SELECTION-V2.tsv"

    if args.check_pin6_legacy:
        return verify_selection_offline(out_path, headlines, observe_specs)

    if args.check_legacy:
        mod_index, _ = build_release_root_index()
        generated_sources = generate_dynamic_sources()
        sys.path.insert(0, str(V2_DIR / "model4"))
        import selection
        model4 = selection.manifest(sys.modules[__name__], mod_index, generated_sources, observe_specs)
        profile = REPLAY_DIR / "SELECTION-MODEL4.tsv"
        print("LEGACY SELECTION-MODEL4.tsv match:", profile.is_file() and profile.read_text() == model4)

    has_raw = args.verifier_raw and args.prover_raw and args.pool_raw
    if args.staged_src or has_raw:
        mod_index, _ = build_release_root_index()
        if args.staged_src:
            rows, deps_map, ext_imports = compute_staged_closure(args.staged_src.resolve(), headlines, mod_index, observe_specs)
        else:
            sys.path.insert(0, str(REPLAY_DIR))
            import stage_pin5
            with tempfile.TemporaryDirectory() as td:
                info = stage_pin5.stage_all(pathlib.Path(td) / "work", args.verifier_raw, args.prover_raw, args.pool_raw)
                rows, deps_map, ext_imports = compute_staged_closure(info["src"], headlines, mod_index, observe_specs)
        content = render_selection_tsv(rows)
        if args.write:
            out_path.write_text(content)
            print(f"Wrote {out_path} ({len(rows)} compiled modules, {len(LIBRARY_PINS)} library pins, {len(FIXTURE_ASSETS)} fixtures, {len(headlines)} headlines)")
        elif args.check:
            if not out_path.is_file() or out_path.read_text() != content:
                print("FAIL: SELECTION-V2.tsv differs from recomputed V2-PIN-6 closure", file=sys.stderr)
                return 1
            print(f"OK: SELECTION-V2.tsv matches recomputed V2-PIN-6 closure ({len(rows)} compiled modules, {len(headlines)} headlines)")
        else:
            print(f"Computed V2-PIN-6 closure: {len(rows)} compiled modules across {len(headlines)} headlines")
        by_rule: dict[str, int] = defaultdict(int)
        for r in rows:
            by_rule[r["rule"]] += 1
        print("Rule breakdown:")
        for rule, count in sorted(by_rule.items()):
            print(f"  {rule:24s}: {count}")
        print(f"External library imports referenced: {len(ext_imports)}")
        return 0

    if args.write:
        raise SystemExit("--write requires --staged-src or all three of --verifier-raw, --prover-raw, --pool-raw")
    return verify_selection_offline(out_path, headlines, observe_specs)


if __name__ == "__main__":
    raise SystemExit(main())
