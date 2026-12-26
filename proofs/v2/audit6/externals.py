"""Locate each opaque declaration in the four PIN-6 replay packages."""
from hashlib import sha256
from pathlib import Path
import sys

root = Path(sys.argv[1]) / "run"
packages = {
    "ext10/src/AspisV2": "6449e344f37fa40dd838a59e187f14f8378429d3a1eeeb17e64a2ec362a7eaa4",
    "ext10/src/AspisV2Prover": "16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267",
    "main_cone10/src/AspisV2Pool": "3083671b9d9586d06f5e50aa433e2d03511bbe4e4b1c9a1d5ab108f6d499de51",
    "client/src/AspisV2Client": "83aeeae310a2aec93cdde282f3ee0c0e61c0165247184d70c3e15bef50600bec",
}
locations = dict.fromkeys(("propext", "Classical.choice", "Quot.sound"), "Lean")
for package, pin in packages.items():
    src = root / package
    if sha256((src / "Funs.lean").read_bytes()).hexdigest() != pin:
        raise ValueError(package)
    for stem in ("TypesExternal", "FunsExternal"):
        prefix = ""
        lines = (src / (stem + ".lean")).read_text().splitlines()
        for i, line in enumerate(lines, 1):
            if line.startswith("namespace "):
                prefix = line.split()[1] + "."
            if line.startswith("end "):
                prefix = ""
            if line == "axiom":
                line += " " + lines[i].strip()
            if line.startswith("axiom "):
                name = prefix + line.split()[1]
                if name in locations:
                    raise ValueError(name)
                locations[name] = f"{src.name}/{stem}.lean:{i}"

print("name\tdeclaration")
for name in sorted(sys.stdin.read().splitlines()):
    print(name, locations[name], sep="\t")
