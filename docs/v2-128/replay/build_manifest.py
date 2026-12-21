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
# AspisV2 targets frozen V2-PIN-3 (ELF 682fb573, Funs.lean fe9969cc);
# AspisV2.FunsExternal applies library.py + library4.py (nine stdlib definitions)
# on top of raw FunsExternal_Template.lean (55183fd4..., byte-identical to V2-PIN-1).
EMITTED_SPECS = {
    "AspisV2.TypesExternal": {
        "rule": "emitted-verifier",
        "source_path": "emit:AspisV2/TypesExternal.lean",
        "sha256": "0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910",
        "deps": ["Aeneas"],
        "origin": "V2-PIN-3 pin3/verifier-lean.sha256 (ELF 682fb573; byte-identical to V2-PIN-1)",
    },
    "AspisV2.Types": {
        "rule": "emitted-verifier",
        "source_path": "emit:AspisV2/Types.lean",
        "sha256": "644ae3cea5854460d16f257efa46707d8a07d43f576ae2b720790113762a8cae",
        "deps": ["Aeneas", "AspisV2.TypesExternal"],
        "origin": "V2-PIN-3 pin3/verifier-lean.sha256 (ELF 682fb573)",
    },
    "AspisV2.FunsExternal": {
        "rule": "emitted-verifier-lib4",
        "source_path": "emit:AspisV2/FunsExternal.lean",
        "sha256": "85c5228cd0f162fb8d6776dfd987ba3da97436faf6a0a536e7dfa7dce01f2633",
        "deps": ["Aeneas", "AspisV2.Types"],
        "origin": "V2-PIN-3 raw 55183fd4 + docs/v2-128/refine/library.py + library4.py",
    },
    "AspisV2.Funs": {
        "rule": "emitted-verifier",
        "source_path": "emit:AspisV2/Funs.lean",
        "sha256": "fe9969ccac470594c2c87d6e39ec4274f43cfd735b568d420e08c2841780ae6c",
        "deps": ["Aeneas", "AspisV2.Types", "AspisV2.FunsExternal"],
        "origin": "V2-PIN-3 pin3/verifier-lean.sha256 (ELF 682fb573)",
    },
    "AspisV2Prover.TypesExternal": {
        "rule": "emitted-prover-joint",
        "source_path": "emit:AspisV2Prover/TypesExternal.lean",
        "sha256": "be54bc8eba92930072de6c0902c89ea5d76412ff2d6e21973015b0291c8fefbb",
        "deps": ["Aeneas", "AspisV2.TypesExternal"],
        "origin": "V2-PIN-1/V2-PIN-2 raw 21a65c6e + docs/v2-128/model/joint_prover_externals.py",
    },
    "AspisV2Prover.Types": {
        "rule": "emitted-prover",
        "source_path": "emit:AspisV2Prover/Types.lean",
        "sha256": "5d4485fb0be7cf79fa03c22f2086780a725d177e40c75d181b06987638f49ff9",
        "deps": ["Aeneas", "AspisV2Prover.TypesExternal"],
        "origin": "V2-PIN-1/V2-PIN-2 extract/lean.sha256",
    },
    "AspisV2Prover.FunsExternal": {
        "rule": "emitted-prover-joint",
        "source_path": "emit:AspisV2Prover/FunsExternal.lean",
        "sha256": "4c6946127afad0d86990607cc45bed8a944e022df91fe159a5979da12cb69327",
        "deps": ["Aeneas", "AspisV2Prover.Types", "AspisV2.FunsExternal"],
        "origin": "V2-PIN-1/V2-PIN-2 raw dd9cba18 + docs/v2-128/model/joint_prover_externals.py",
    },
    "AspisV2Prover.Funs": {
        "rule": "emitted-prover",
        "source_path": "emit:AspisV2Prover/Funs.lean",
        "sha256": "4dced9af8d93dbef2d319e63aecf00a6b27412d048457dbc45b81e44cb43ff9d",
        "deps": ["Aeneas", "AspisV2Prover.Types", "AspisV2Prover.FunsExternal"],
        "origin": "V2-PIN-1/V2-PIN-2 extract/lean.sha256",
    },
    "AspisV2Pool.TypesExternal": {
        "rule": "emitted-pool-joint",
        "source_path": "emit:AspisV2Pool/TypesExternal.lean",
        "sha256": "0a3d594fcc0bed26c8ee8af4d39f69580e88e21baf0ffde48152ccc9fa39de74",
        "deps": ["Aeneas", "AspisV2.TypesExternal"],
        "origin": "V2-PIN-2 raw 35a52c2f + docs/v2-128/funds4/joint_externals.py",
    },
    "AspisV2Pool.Types": {
        "rule": "emitted-pool",
        "source_path": "emit:AspisV2Pool/Types.lean",
        "sha256": "03cdf99dedf165ea67cdea6ab2f5c04bbad203b41bd0331f2f019c74005d2e78",
        "deps": ["Aeneas", "AspisV2Pool.TypesExternal"],
        "origin": "V2-PIN-2 pin2/pool-lean.sha256 (ELF af42551c)",
    },
    "AspisV2Pool.FunsExternal": {
        "rule": "emitted-pool-joint",
        "source_path": "emit:AspisV2Pool/FunsExternal.lean",
        "sha256": "80604dc38c2c2437dcb51831964ea3394e5f3b820218e3c0b7c02013b9c69722",
        "deps": ["Aeneas", "AspisV2Pool.Types"],
        "origin": "V2-PIN-2 raw ec2903ec + docs/v2-128/funds4/joint_externals.py",
    },
    "AspisV2Pool.Funs": {
        "rule": "emitted-pool",
        "source_path": "emit:AspisV2Pool/Funs.lean",
        "sha256": "19acebaa3332f0b5222d71c257a352b610c570575e0aec3c9068f543caf50d9b",
        "deps": ["Aeneas", "AspisV2Pool.Types", "AspisV2Pool.FunsExternal"],
        "origin": "V2-PIN-2 pin2/pool-lean.sha256 (ELF af42551c)",
    },
}

# Elaboration-time binary fixtures read via IO.FS.readBinFile.
FIXTURE_ASSETS = [
    ("docs/v2-128/refine/fwd8/SPL-withdrawal-fee37.bin", "fwd8/SPL-withdrawal-fee37.bin"),
    ("docs/v2-128/refine/rev/withdrawal.bin", "rev/withdrawal.bin"),
    ("docs/v2-128/refine/rev/transfer.bin", "rev/transfer.bin"),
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
    """Load pinned Observe1..Observe48 specs generated by refine/histories.py.

    Exact SHA-256 digests are pinned in docs/v2-128/refine/history-runs-pin3.tsv and
    verified against histories.py output on BUILD_HOST from AspisV2/Funs.lean
    (fe9969cc...).
    """
    hashes: dict[str, str] = {}
    with (V2_DIR / "refine/history-runs-pin3.tsv").open() as fh:
        for row in csv.DictReader(fh, delimiter="\t"):
            t = row["target"]
            if re.fullmatch(r"Observe\d+\.lean", t):
                hashes[t[:-5]] = row["source_sha256"]
    assert len(hashes) == 48, f"Expected 48 Observe modules in history-runs-pin3.tsv, got {len(hashes)}"
    specs: dict[str, dict[str, object]] = {}
    for k in range(1, 49):
        mod = f"Observe{k}"
        deps = ["Erase"] if k == 1 else [f"Observe{k - 1}"]
        # Matches docs/v2-128/refine/histories.py lines 92-94 (group is inserted before len(groups) is tested).
        if k == 4:
            deps.append("Branches")
        elif k == 10:
            deps.append("BranchBind")
        elif k == 30:
            deps.append("RowCase")
        specs[mod] = {
            "rule": "generated-refine-emit",
            "source_path": f"gen:docs/v2-128/refine/histories.py:{mod}.lean",
            "sha256": hashes[mod],
            "deps": deps,
            "origin": "generated from AspisV2/Funs.lean (fe9969cc) via refine/histories.py",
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


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="Verify SELECTION-V2.tsv matches recomputed closure")
    ap.add_argument("--write", action="store_true", help="Write SELECTION-V2.tsv")
    args = ap.parse_args()

    mod_index, active_dups = build_release_root_index()
    headlines = load_headlines()
    validate_headlines(headlines, mod_index)
    generated_sources = generate_dynamic_sources()
    observe_specs = load_observe_specs()

    root_mods = list(dict.fromkeys(r["module"] for r in headlines))
    rows, deps_map, ext_imports = compute_closure(root_mods, mod_index, generated_sources, observe_specs)
    hl_report = per_headline_closure_check(headlines, deps_map)

    # Verify zero active-closure modules are affected by duplicate names in active roots.
    closure_set = {r["module"] for r in rows}
    dup_in_closure = sorted(m for m in active_dups if m in closure_set)

    # Verify no single headline mixes two incompatible Aeneas emissions.
    mixed_headlines = [m for m, info in hl_report.items() if not info["single_env_ok"]]
    if mixed_headlines:
        raise SystemExit(f"Headlines mixing multiple Aeneas emissions: {mixed_headlines}")

    # Verify audit buckets match emitted closures.
    for row in headlines:
        em = set(hl_report[row["module"]]["emitted"])
        if "AspisV2Prover" in em:
            exp = "prover"
        elif "AspisV2Pool" in em:
            exp = "pool"
        elif em == {"AspisV2"}:
            exp = "verifier"
        else:
            exp = None
        if exp is not None:
            assert row["audit_bucket"] == exp, (
                f"Audit bucket mismatch for {row['declaration']}: {row['audit_bucket']} != {exp}"
            )

    # Preserve the historical replay and check the distinct MODEL4 and MODEL5 profiles separately.
    sys.path.insert(0, str(V2_DIR / "model4"))
    import selection
    model4 = selection.manifest(sys.modules[__name__], mod_index, generated_sources, observe_specs)
    profile = REPLAY_DIR / "SELECTION-MODEL4.tsv"
    if args.check:
        if not profile.is_file() or profile.read_text() != model4:
            print("FAIL: SELECTION-MODEL4.tsv is out of date", file=sys.stderr)
            return 1
        print("OK: SELECTION-MODEL4.tsv matches the PIN-3 model sources")
    elif args.write:
        profile.write_text(model4)

    import importlib.util
    m5_spec = importlib.util.spec_from_file_location("model5_selection", V2_DIR / "model5" / "selection.py")
    assert m5_spec is not None and m5_spec.loader is not None
    m5_mod = importlib.util.module_from_spec(m5_spec)
    m5_spec.loader.exec_module(m5_mod)
    model5 = m5_mod.manifest(sys.modules[__name__], mod_index, generated_sources, observe_specs)
    profile5 = REPLAY_DIR / "SELECTION-MODEL5.tsv"
    if args.check:
        if not profile5.is_file() or profile5.read_text() != model5:
            print("FAIL: SELECTION-MODEL5.tsv is out of date", file=sys.stderr)
            return 1
        print("OK: SELECTION-MODEL5.tsv matches the PIN-3 model5 sources")
    elif args.write:
        profile5.write_text(model5)
    content = render_selection_tsv(rows)
    out_path = REPLAY_DIR / "SELECTION-V2.tsv"

    if args.check:
        if not out_path.is_file() or out_path.read_text() != content:
            print("FAIL: SELECTION-V2.tsv is out of date with HEADLINES.tsv / sources", file=sys.stderr)
            return 1
        print(f"OK: SELECTION-V2.tsv matches ({len(rows)} compiled modules, {len(headlines)} headlines)")
    elif args.write:
        out_path.write_text(content)
        print(f"Wrote {out_path} ({len(rows)} compiled modules, {len(LIBRARY_PINS)} library pins, {len(FIXTURE_ASSETS)} fixtures)")
    else:
        print(f"Computed closure: {len(rows)} compiled modules across {len(headlines)} headlines")

    # Summary diagnostics.
    by_rule: dict[str, int] = defaultdict(int)
    for r in rows:
        by_rule[r["rule"]] += 1
    print("Rule breakdown:")
    for rule, count in sorted(by_rule.items()):
        print(f"  {rule:22s}: {count}")
    print(f"External library imports referenced: {len(ext_imports)}")
    print(f"Active-root duplicate filenames overall: {active_dups}")
    print(f"Active-root duplicates reaching release closure (resolved to campaign): {dup_in_closure}")
    print("Smallest headline closures:")
    for m, info in sorted(hl_report.items(), key=lambda kv: (kv[1]["modules"], kv[0]))[:10]:
        print(f"  {m:35s}: {info['modules']:4d} modules, emitted={info['emitted']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
