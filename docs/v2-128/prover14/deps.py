"""Build only the dependencies of a requested target, in import order."""
from pathlib import Path
import re
import subprocess
import sys

prior = {r.split()[0]: r.split()[5] for r in Path("runs.tsv").read_text().splitlines()[1:]}
chunks = {r.split()[0]: r.split()[2] for r in Path("chunks.tsv").read_text().splitlines()}


def closure(*roots):
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        for imp in re.findall(r"^import (\S+)", Path(f"src/{name}.lean").read_text(), re.M):
            mod = imp.replace(".", "/")
            if mod in prior or mod == "Compression13" or re.fullmatch(r"[A-Za-z]+14(?:_\w+)?", mod):
                yield from visit(mod)
        yield name

    for name in roots:
        yield from visit(name)


if __name__ == "__main__":
    for target in closure(*sys.argv[1:]):
        if Path(f"lib/{target}.olean").is_file():
            continue
        if target.startswith("Part14_") or target == "Common14":
            raise SystemExit(f"Missing compression receipt and object for {target}")
        subprocess.run(["bash", "one.sh", target], check=True)
