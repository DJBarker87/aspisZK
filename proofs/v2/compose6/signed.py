"""Run the signed COMPOSE5 observer with PIN-5 digests in the two fixture fields."""
from hashlib import sha256
from pathlib import Path
import os

v2 = Path(__file__).resolve().parents[1]
elf = Path(os.environ["ELF"])
probe = Path("harness/stage/proofs/emission/r1-cost-probe/src/bin/compose5.rs")
digests = {}
for line in (v2 / "pin5/pin5-elf.tsv").read_text().splitlines()[1:]:
    name, size, digest, *_ = line.split()
    blob = (elf / name).read_bytes()
    if len(blob) != int(size) or sha256(blob).hexdigest() != digest:
        raise ValueError(name)
    digests[name] = list(bytes.fromhex(digest))
text = probe.read_text()
for byte, name in [("a5", "aspis_pool.so"), ("5a", "aspis_r1_cost_probe_program.so")]:
    old = f"executable_hash: [0x{byte}; 32]"
    if text.count(old) != 1:
        raise ValueError(old)
    text = text.replace(old, f"executable_hash: {digests[name]}")
probe.write_text(text)
