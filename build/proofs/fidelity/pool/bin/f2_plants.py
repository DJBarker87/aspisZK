#!/usr/bin/env python3
"""F2 (tool record, not a proof): planted-fault negative controls on v2-stage2-transfer-0.
Mutates (1) byte: flips 1 bit in the verifier oracle return_data, and (2) error: changes the verifier
oracle result to Custom(4243). Runs f2run on each mutated fixture and verifies f2_compare.py flags
DIFFERENT (exit code 1) against the unmutated Rust reference.
usage: f2_plants.py <f2run exe> <v2 fixture dir> <out dir>"""
from pathlib import Path
import os, subprocess, sys

exe, v2_fx, out_dir = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
compare_py = Path(__file__).resolve().parent / "f2_compare.py"
out_dir.mkdir(parents=True, exist_ok=True)
base_fixture = v2_fx / "v2-stage2-transfer-0.fixture"
base_rust = v2_fx / "v2-stage2-transfer-0.rust"

detected = 0
for kind in ("byte", "error"):
    lines = base_fixture.read_text(encoding="utf-8").splitlines()
    prefix = "verifier_return_data " if any(l.startswith("verifier_return_data ") for l in lines) else (
        "return_data " if kind == "byte" else "verifier "
    )
    if kind == "byte":
        idx = next(i for i, l in enumerate(lines) if l.startswith("verifier_return_data ") or l.startswith("return_data "))
        fields = lines[idx].split()
        raw = bytearray.fromhex(fields[-1])
        raw[8] ^= 1
        fields[-1] = raw.hex()
        lines[idx] = " ".join(fields)
    else:
        idx = next(i for i, l in enumerate(lines) if l.startswith("verifier "))
        fields = lines[idx].split()
        fields[2] = "Custom(4243)"
        lines[idx] = " ".join(fields)
    mut_fx = out_dir / f"{kind}.fixture"
    mut_lean = out_dir / f"{kind}.lean"
    mut_cmp = out_dir / f"{kind}.compare"
    mut_fx.write_text("\n".join(lines) + "\n", encoding="utf-8")
    with mut_lean.open("w", encoding="utf-8") as h:
        subprocess.run([str(exe)], env={**os.environ, "F2_FIXTURE": str(mut_fx)}, stdout=h, check=True)
    r = subprocess.run(
        ["python3", str(compare_py), f"plant-{kind}", str(mut_lean), str(base_rust)],
        capture_output=True,
        text=True,
    )
    mut_cmp.write_text(r.stdout + r.stderr, encoding="utf-8")
    print(r.stdout.strip())
    if r.returncode == 1 and "DIFFERENT" in r.stdout:
        detected += 1

sys.exit(0 if detected == 2 else 1)
