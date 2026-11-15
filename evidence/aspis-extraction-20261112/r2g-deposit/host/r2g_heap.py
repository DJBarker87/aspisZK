#!/usr/bin/env python3
"""Lane R2G: heap high-water marks from an f3_pool_sbf run whose "deployed" slot is a heap-measuring Pool build. Two
forms of the log line are read: the lane's patch (r2g-heap-probe.patch, used on the 17ac974ab2e preflight: 0x5232474845415000,
the bump allocator's final position, the bytes used, handler Ok, the heap length) and the committed default-off feature
pool-heap-measure-audit of 093bd37aef4 (0x48454150, the bytes used, 0, 0, 0). The allocator never frees, so the bytes
used after the instruction are its high-water mark. The heap length is 32,768 (solana-program-entrypoint 2.3.0).

usage: r2g_heap.py <runs.json> <label> <out.tsv>   (exit 1 if a run has no probe line)
"""
import json, sys
runs_path, label, out = sys.argv[1:4]
d = json.load(open(runs_path))
rows = ["scenario\t%s_error\t%s_cu\theap_used_bytes\theap_length\theadroom_bytes\thandler_ok\tposition" % (label, label)]
bad = 0
for r in d["runs"]:
    dep = r["deployed"]
    probe = [l for l in dep.get("logs", []) if l.startswith("Program log: 0x5232474845415000, ") or l.startswith("Program log: 0x48454150, ")]
    if len(probe) != 1:
        bad += 1
        rows.append("\t".join([r["name"], str(dep["error"] or "ok"), str(dep["transaction_cu"]), "no probe line (%d)" % len(probe), "", "", "", ""]))
        continue
    f = [int(x.strip(), 16) for x in probe[0][len("Program log: "):].split(",")]
    if f[0] == 0x48454150:
        used, pos, ok, length = f[1], None, "", 32768
    else:
        _, pos, used, ok, length = f
    rows.append("\t".join(str(x) for x in [r["name"], dep["error"] or "ok", dep["transaction_cu"], used, length, length - used, ok, "" if pos is None else hex(pos)]))
open(out, "w").write("\n".join(rows) + "\n")
print("\n".join(rows))
print("heap-probe ELF", d["deployed_pool_elf_sha256"], "runs without a probe line:", bad)
sys.exit(1 if bad else 0)
