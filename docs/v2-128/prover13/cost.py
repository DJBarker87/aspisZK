"""Count shared prefixes of padded messages, then extrapolate the pilot timing."""
import csv
import struct
import sys
from decimal import Decimal
from pathlib import Path

from pilot import calls, groups

keys = calls()
seen = set()
total = 0
print("stream\tbytes\treplies\tblocks\tdistinct_prefixes")
for name, first, size, width in groups:
    prefix = keys[first][:-width]
    old = len(seen)
    blocks = 0
    for j in range(1, size-1):
        message = prefix + j.to_bytes(width, "little")
        if message != keys[first+j]:
            raise ValueError((name, j))
        padded = message + b"\x80" + bytes((55-len(message)) % 64) + struct.pack(">Q", len(message)*8)
        for end in range(64, len(padded)+1, 64):
            seen.add(padded[:end])
            blocks += 1
    total += size-2
    print(name, len(prefix)+width, size-2, blocks, len(seen)-old, sep="\t")

if (total, len(seen)) != (13977, 22222):
    raise ValueError("unexpected workload")
with Path(sys.argv[1]).open() as fp:
    runs = {r["module"]: r for r in csv.DictReader(fp, delimiter="\t")}
pilot = runs["Pilot13"]
if pilot["exit"] != "0" or pilot["swap"] != "0":
    raise ValueError("invalid receipt")
rate = Decimal(pilot["wall_s"]) / 50
print("seconds per block", rate)
for label, count in [("all", len(seen)), ("remaining", len(seen)-50)]:
    print(f"{label} {count} blocks, {count*rate/3600:.4f} aggregate hours, "
          f"{count*rate/10800:.4f} hours at ideal three-way parallelism")
