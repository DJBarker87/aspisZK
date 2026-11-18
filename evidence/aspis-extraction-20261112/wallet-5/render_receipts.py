#!/usr/bin/env python3
"""Status: target not yet established. Format existing receipts, never execute a gate."""
import hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent
rows=[]
for p in sorted((root/'receipts').iterdir()):
    if not (p/'exit').exists():continue
    t=(p/'time.log').read_text()
    def field(label):
        found=re.search(re.escape(label)+r':\s*([^\n]*)',t)
        return found.group(1) if found else None
    name=p.name
    source='5deb2bfe467b48ecd3adf0f8c357ac2a96535436; wallet-source-final.sha256'
    if name in ['WALLET5-plants-01','WALLET5-build-02','WALLET5-local-03']:
        source='c812eca913dfe4469337a31bf4d25e23a63576df + wallet-source.sha256'
    if name=='WALLET5-plants-01':source+=' + wallet-only mutations in host-plants.sh'
    if name=='WALLET5-summary-09':source+='; summarize.py sha256 '+hashlib.sha256((root/'summarize.py').read_bytes()).hexdigest()
    row=dict(attempt=name,command=(p/'argv.txt').read_text().splitlines(),exit=int((p/'exit').read_text()),wall=field('Elapsed (wall clock) time (h:mm:ss or m:ss)'),peak_rss_kib=field('Maximum resident set size (kbytes)'),swap=field('Swaps'),cgroup_peak_bytes=(p/'cgroup_memory_peak').read_text().strip() if (p/'cgroup_memory_peak').exists() else None,limits=(p/'limits.txt').read_text().splitlines(),source_revision=source,axioms='not applicable; no formal target')
    rows.append(row)
(root/'attempts.json').write_text(json.dumps(dict(status='Status: target not yet established',attempts=rows),indent=2)+'\n')
s='# Host jobs\n\nStatus: target not yet established.\n\nEvery build/runtime job uses this lane’s `fv_slot.sh`, explicit MemoryHigh/MemoryMax and MemorySwapMax=0, with admission state retained. Commands below are the exact argv recorded inside the slot; the outer command is `FV_CAP_G=4` (plants/build/example), `FV_CAP_G=2` (receipt summary), or `FV_CAP_G=8` (validator/prover) `bash W/wallet-5/fv_slot.sh ATTEMPT TIMEOUT COMMAND`. Timeouts: plants/build 1200 s, example 300 s, local 2400 s, summary 120 s. All profiles are optimized release.\n\n| Attempt | Exit | Wall | Peak RSS KiB | Cgroup peak bytes | Swap |\n|---|---:|---|---:|---:|---:|\n'
for r in rows:s+=f'| {r["attempt"]} | {r["exit"]} | {r["wall"]} | {r["peak_rss_kib"]} | {r["cgroup_peak_bytes"]} | {r["swap"]} |\n'
s+='\nPeak RSS is the `time -v` receipt, which can undercount background validator descendants on interrupted jobs; cgroup peak covers the whole scope. No memory limit was raised.\n\n'
for r in rows:s+=f'## {r["attempt"]}\n\nSource: {r["source_revision"]}.\n\n```text\n'+ '\n'.join(r['command'])+'\n```\n\nLimits: '+', '.join(r['limits'])+'.\n\n'
s+='See EXECUTION-NOTES.md for the startup failures and exact source qualifications. Read-only source/receipt/host inspections and file transfers did not execute or repeat a build, gate, timing, suite, replay or transaction. No formal job or axiom audit ran.\n'
(root/'ATTEMPTS.md').write_text(s)
