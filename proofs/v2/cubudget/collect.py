"""Reduce LiteSVM register dumps to control flow and syscall sizes."""
from collections import Counter
import json
from pathlib import Path
import struct
import sys


def collect(file):
    regs = file.read_bytes()
    insns = file.with_suffix('.insns').read_bytes()
    assert len(regs) == len(insns)*12
    pc = [x[0] for x in struct.iter_unpack('<88xQ', regs)]
    calls = Counter()
    flow = Counter()
    for i, (op, reg, _, imm) in enumerate(struct.iter_unpack('<BBhi', insns)):
        if (op & 7) == 5:
            flow[pc[i], pc[i+1] if i+1 < len(pc) else -1] += 1
        if op == 0x85 and reg == 0:
            args = struct.unpack_from('<4Q', regs, 96*i+8)
            sizes = tuple(n if n < 1_000_000 else None for n in args)
            calls[pc[i], hex(imm & 0xffffffff), *sizes] += 1
    return dict(elf=file.with_suffix('.exec.sha256').read_text(), start=pc[0], total=len(pc),
                jumps=[[*k, v] for k, v in sorted(flow.items())],
                calls=[[*k, v] for k, v in calls.items()])


if __name__ == '__main__':
    for directory in map(Path, sys.argv[1:]):
        rows = [collect(f) for f in sorted(directory.glob('*.regs'))]
        assert rows, directory
        print(directory, [(x['elf'][:8], x['total']) for x in rows], flush=True)
        directory.with_suffix('.json').write_text(json.dumps(rows))
