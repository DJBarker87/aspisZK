"""Prepare an isolated Lean source tree for funds pass 8 on FROZEN V2-PIN-3.

Verifies frozen V2-PIN-3 Pool raw digests (Types a62b7fca..., Funs d9243c1d...),
generates joint-compatible AspisV2Pool externals, ports funds2..5 sources
(pruning legacy PIN-2 verifier-dependent funds4/5 modules and unused Forward
imports so the PIN-3 build replays verbatim on post-8f8ded32731 HEAD with zero
PIN-2 verifier dependencies), stages the 18 PIN-3 wire-format modules
(ASPIS5FG, 73-byte header, 2142-byte initial input via model4/profile4.py) and
their dependants, and copies funds5p/*.lean into PRIVATE_SRC/funds5p.

Optional third argument RAW_VERIFIER_MODULE_DIR prepares PRIVATE_SRC/../pin3-cpi/src
with frozen V2-PIN-3 Verifier raw sources (Types 644ae3ce..., Funs fe9969cc...),
TypesExternal.lean (0319aaf1...), and FunsExternal.lean (85c5228c... via
refine/library.py + refine/library4.py) for Pin3VerifierCpi.lean (zero stale
d43f8547 verifier on its search path).
"""
from hashlib import sha256
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

base = Path(__file__).resolve().parent
v2_dir = base.parent
if len(sys.argv) not in (3, 4):
    sys.exit("Usage: prepare.py RAW_POOL_MODULE_DIR PRIVATE_SRC [RAW_VERIFIER_MODULE_DIR]")

raw_pool = Path(sys.argv[1]).resolve()
src = Path(sys.argv[2]).resolve()
raw_ver = Path(sys.argv[3]).resolve() if len(sys.argv) == 4 else None
if raw_pool == src / "AspisV2Pool" or src == v2_dir:
    sys.exit("Supply a separate build directory")

subprocess.run([sys.executable, str(v2_dir / "funds5/port.py"), str(src)], check=True)

# Reconcile post-8f8ded32731 HEAD (where campaign/Forward.lean targets PIN-3
# AspisV2 + Pin3Wire) and eliminate all unused PIN-2 verifier imports from the
# staged PIN-3 Pool tree without modifying manifest-pinned repo files:
# - funds4/NativePoolHandlers24.lean never uses any declaration from AdaptiveCpiBridge24;
# - funds4/Cost3Soundness24.lean never uses Forward and uses only terminalCount24 from
#   AdaptiveCpiBridge24;
# - legacy PIN-2 verifier-coupled modules (AdaptiveCpiBridge24, TheoremA5V2Pin2V4,
#   NonVacuityV4, funds5/Bound) are excluded from the PIN-3 funds5p staging tree.
native_handlers = src / "funds4/NativePoolHandlers24.lean"
nh_text = native_handlers.read_text()
nh_old = "import funds4.AdaptiveCpiBridge24\n"
if nh_old not in nh_text:
    sys.exit("Expected import funds4.AdaptiveCpiBridge24 in staged NativePoolHandlers24.lean")
native_handlers.write_text(nh_text.replace(nh_old, "", 1))

cost3_sound = src / "funds4/Cost3Soundness24.lean"
c3_text = cost3_sound.read_text()
for req in ("import Forward\n", "import funds4.AdaptiveCpiBridge24\n", "open V2.Funds4.AdaptiveCpiBridge24\n"):
    if req not in c3_text:
        sys.exit(f"Expected {req.strip()} in staged Cost3Soundness24.lean")
c3_text = c3_text.replace("import Forward\n", "", 1)
c3_text = c3_text.replace("import funds4.AdaptiveCpiBridge24\n", "", 1)
c3_text = c3_text.replace(
    "open V2.Funds4.AdaptiveCpiBridge24\n",
    "def terminalCount24 : List LedgerEvent24 → ℕ\n"
    "  | [] => 0\n"
    "  | .terminal _ _ :: rest => terminalCount24 rest + 1\n"
    "  | _ :: rest => terminalCount24 rest\n",
    1,
)
cost3_sound.write_text(c3_text)

for legacy_rel in (
    "funds4/AdaptiveCpiBridge24.lean",
    "funds4/TheoremA5V2Pin2V4.lean",
    "funds4/NonVacuityV4.lean",
    "funds5/Bound.lean",
):
    legacy_path = src / legacy_rel
    if legacy_path.exists():
        legacy_path.unlink()

joint = runpy.run_path(str(v2_dir / "funds4/joint_externals.py"))
joint["EXPECTED_SHAS"].update(
    Types="a62b7fca6646c26071567ba1cc005f2f18b94a0bd6d6bdbb2e74d3a5130098f3",
    Funs="d9243c1dbb4f67a72006484001a8dbcadd8703699c7f9f5c365ab216f0993df7",
)
saved_argv = sys.argv[:]
try:
    sys.argv[1:] = [str(raw_pool), str(src / "AspisV2Pool")]
    joint["main"]()
finally:
    sys.argv[:] = saved_argv

for name, digest in [
    ("TypesExternal", "0a3d594fcc0bed26c8ee8af4d39f69580e88e21baf0ffde48152ccc9fa39de74"),
    ("FunsExternal", "80604dc38c2c2437dcb51831964ea3394e5f3b820218e3c0b7c02013b9c69722"),
]:
    if sha256((src / "AspisV2Pool" / f"{name}.lean").read_bytes()).hexdigest() != digest:
        sys.exit(f"Unexpected joint external module {name}")

# Stage PIN-3 wire-format modules (ASPIS5FG, 73-byte header, 2142-byte initial input)
# and their wire-sensitive dependants via model4/profile4.py so V2.Campaign.Pin3.accepts
# and all downstream campaign/Cost3 theorems target the frozen PIN-3 wire grammar.
sys.path.insert(0, str(v2_dir / "model4"))
import profile4  # noqa: E402

with tempfile.TemporaryDirectory() as td:
    td_path = Path(td)
    subprocess.run(
        [sys.executable, "-B", str(v2_dir / "campaign/transfer.py"), "--pin3"],
        cwd=td_path,
        check=True,
    )
    wire_sources = [
        ("P5.Grammar", v2_dir / "lean436/P5/Grammar.lean", True),
        ("P9.Wire", v2_dir / "lean436/P9/Wire.lean", True),
        ("Cost2.Decode", v2_dir / "lean436/Cost2/Decode.lean", True),
        ("Cost3.ByteReplay", v2_dir / "lean436/Cost3/ByteReplay.lean", True),
        ("Cost3.ByteExtractor", v2_dir / "lean436/Cost3/ByteExtractor.lean", True),
        ("fwd8.TraceFromClean", v2_dir / "refine/fwd8/TraceFromClean.lean", True),
        ("Priv.P12.Wire", v2_dir / "lean436/Priv/P12/Wire.lean", True),
        ("Priv.P12.Layout", v2_dir / "lean436/Priv/P12/Layout.lean", False),
        ("Priv.P16.Binding", v2_dir / "lean436/Priv/P16/Binding.lean", True),
        ("Priv.P16.SimCore", v2_dir / "lean436/Priv/P16/SimCore.lean", False),
        ("Priv.P16.SimSound", v2_dir / "lean436/Priv/P16/SimSound.lean", True),
        ("Transfer", td_path / "Transfer.lean", True),
        ("Transfer3", td_path / "Transfer3.lean", True),
        ("Cost3.Proved", v2_dir / "lean436/Cost3/Proved.lean", False),
        ("Batch", v2_dir / "campaign/Batch.lean", False),
        ("model.Bridge.Ordered", v2_dir / "model/Bridge/Ordered.lean", False),
        ("model.Bridge.Book", v2_dir / "model/Bridge/Book.lean", False),
        ("model.Bridge.Batch", v2_dir / "model/Bridge/Batch.lean", False),
    ]
    for mod, src_path, do_spec in wire_sources:
        text = src_path.read_text()
        if do_spec:
            text = profile4.specialise(mod, text)
        if "ASPIS5BG" in text or "header.length = 70" in text or " = 2139" in text:
            sys.exit(f"PIN-2 wire literal remained in staged module {mod}")
        dest = src / (mod.replace(".", "/") + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text)

dst5p = src / "funds5p"
dst5p.mkdir(parents=True, exist_ok=True)
for mod in ["PrepVault.lean", "Pin3Bridge.lean", "InitState.lean", "PayoutWitness.lean"]:
    shutil.copy2(base / mod, dst5p / mod)

if raw_ver is not None:
    ver_expected = {
        "TypesExternal_Template.lean": "0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910",
        "FunsExternal_Template.lean": "55183fd49641edf1f4a36ee6ec2d7c0548d9fb0b4ceffaf8b793ae3399c96181",
        "Types.lean": "644ae3cea5854460d16f257efa46707d8a07d43f576ae2b720790113762a8cae",
        "Funs.lean": "fe9969ccac470594c2c87d6e39ec4274f43cfd735b568d420e08c2841780ae6c",
    }
    for fname, digest in ver_expected.items():
        if sha256((raw_ver / fname).read_bytes()).hexdigest() != digest:
            sys.exit(f"Unexpected frozen PIN-3 verifier input {fname}")
    cpi_src = src.parent / "pin3-cpi" / "src"
    (cpi_src / "AspisV2").mkdir(parents=True, exist_ok=True)
    shutil.copy2(raw_ver / "TypesExternal_Template.lean", cpi_src / "AspisV2" / "TypesExternal.lean")
    shutil.copy2(raw_ver / "FunsExternal_Template.lean", cpi_src / "AspisV2" / "FunsExternal.lean")
    subprocess.run([sys.executable, "-B", str(v2_dir / "refine/library.py"), str(cpi_src)], check=True)
    subprocess.run([sys.executable, "-B", str(v2_dir / "refine/library4.py"), str(cpi_src)], check=True)
    for name, digest in [
        ("TypesExternal", "0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910"),
        ("FunsExternal", "85c5228cd0f162fb8d6776dfd987ba3da97436faf6a0a536e7dfa7dce01f2633"),
    ]:
        if sha256((cpi_src / "AspisV2" / f"{name}.lean").read_bytes()).hexdigest() != digest:
            sys.exit(f"Unexpected staged pin3-cpi external module {name}")
    shutil.copy2(raw_ver / "Types.lean", cpi_src / "AspisV2" / "Types.lean")
    shutil.copy2(raw_ver / "Funs.lean", cpi_src / "AspisV2" / "Funs.lean")
    shutil.copy2(base / "Pin3VerifierCpi.lean", cpi_src / "Pin3VerifierCpi.lean")
