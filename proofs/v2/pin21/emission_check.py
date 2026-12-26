"""Compare fresh LLBC after removing the two workspace paths."""
from hashlib import sha256
from pathlib import Path
import csv
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
p = Path(__file__).resolve().parent
if __name__ == "__main__":
    with (p / "pin21-llbc.tsv").open() as stream:
        llbc = list(csv.DictReader(stream, delimiter="\t"))
    raw = {name: sha for sha, name in (line.split() for line in (p / "pin21-raw-lean.sha256").read_text().splitlines())}
    for row in llbc:
        program = row["program"]
        emission = (Path(sys.argv[1]) / program / "emission").resolve()
        for name, sha in raw.items():
            target, rel = name.split("/", 1)
            if target == program:
                assert sha256((emission / rel).read_bytes()).hexdigest() == sha, name
        path = emission / "out.llbc"
        data = path.read_bytes()
        normal = data.replace(bytes(path), b"out.llbc").replace(bytes(emission.parent / "source"), b"source")
        assert sha256(normal).hexdigest() == row["paths_normalised_sha256"], program
        print(program, "LLBC and raw Lean match", row["paths_normalised_sha256"])
