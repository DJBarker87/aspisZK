"""Use three capped scopes. A target that fails leaves its receipt in place."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from queue import Empty, Queue
import subprocess
import threading
import sys

pending = Queue()
stop = threading.Event()
for row in Path("chunks.tsv").read_text().splitlines():
    name, blocks, sha = row.split()
    if not name.startswith("Part14_"):
        continue
    receipt = Path(f"logs/{name}.{sha}.time")
    if receipt.exists():
        fields = receipt.read_text().split()
        assert fields[0:2] == [name, "0"] and fields[5] == sha
        assert Path(f"lib/{name}.olean").is_file()
    else:
        pending.put(name)


def run(slot):
    first = True
    while not stop.is_set() and not Path("hold").exists():
        try:
            name = pending.get_nowait()
        except Empty:
            return
        try:
            subprocess.run(["bash", "scope.sh", "bash", "part.sh", name], check=True)
            if slot == 0 and first:
                # Serialise the missing bridge dependencies in this slot.
                subprocess.run(["bash", "scope.sh", "python3", "-B", "deps.py",
                                "Seeds12", "Padded12", "Withdrawal12", "Exact14"], check=True)
                first = False
        except BaseException:
            stop.set()
            raise


if __name__ == "__main__":
    if sys.argv[1:]:
        raise SystemExit("run in the staged build directory")
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(run, range(3)))
