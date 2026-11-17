#!/usr/bin/env python3
"""Status: target not yet established. Summarize retained receipts without reruns."""
import hashlib,json,pathlib,re,subprocess
r=pathlib.Path(__file__).resolve().parent
milestones={
'check-01':'uncommitted development snapshot; compile failed; not release evidence',
'test-02':'uncommitted development snapshot; superseded focused development',
'build-03':'uncommitted local04 driver; superseded',
'local-04':'pre-rollover-flag client; signed unsent failure retained',
'focused-05':'session refactor; focused only',
'plants-06':'per-mutation hashes in plants-06/results.json; weak fixture refused',
'build-07':'intermediate driver; superseded',
'plants-08':'per-mutation hashes in plants-08/results.json',
'final-build-09':'d5dfae80bbd library/driver snapshot',
'local-10':'00ab2d39884 local driver; stopped before funding on allowance',
'rollover-11':'unchanged AS8D + heap diagnostic; no proof',
'build-12':'00ab2d39884; final production-library unit run',
'plants-13':'00ab2d39884 production body; per-mutation hashes in plants-13',
'stage-14':'read-only WALLET-2 complete device/validator copy',
'build-paired-15':'5249c0047d1; paired-code.sha256 (superseded driver)',
'size-16':'startup failed, zero proof calls; portable archive correction',
'loaded-17':'WALLET-2 audit_loaded.py; exact loaded ELF hashes + tag plant',
'transfer-plant-18':'88686f8d57c test-only transfer expansion; plants-18 hashes',
'overhead-19':'final upload.rs ignored diagnostic; no prover',
'build-resume-20':'driver compilation failed on scoped verifier variable',
'build-resume-22':'88686f8d57c; resume-code.sha256',
'resume-23':'88686f8d57c local driver; final same-pool spend path',
'audits-24':'HPKE PASS; stale export root result INVALID',
'export-25':'corrected WALLET-3 export root; see route plant26',
'export-plant-26':'export-route-plant.json hashes; stale root rejected before write',
'size-27':'zero calls; premeasurement-stop-27.json; admission reservation correction',
'refunds-30':'public finalized receipt summary; no RPC or cleanup',
'build-reserved-31':'final paired.rs; paired-code.sha256',
'size-32':'zero calls; premeasurement-stop-32.json; kernel-queue correction',
'build-queued-33':'185b71046f5 final paired.rs; paired-code.sha256',
'size-34':'first measured run; 185b71046f5, identical WALLET-2 inputs',
'source-audit-35':'457 assigned-pin source hashes; PINNED-INPUTS.sha256',
'source-plant-36':'focused copied-source hash mutation FIRE/PASS; source-hash-plant.json',
}
def value(file):return file.read_text().strip() if file.exists() else None
rows=[]
for d in sorted((r/'receipts').glob('WALLET3-*')):
 time=value(d/'time.log') or ''
 def field(label):
  m=re.search(r'^\s*'+re.escape(label)+r': (.+)$',time,re.M);return m.group(1) if m else None
 events={}
 if (d/'memory_events').exists():events=dict(line.split() for line in (d/'memory_events').read_text().splitlines())
 limits={}
 if (d/'limits.txt').exists():limits=dict(line.split() for line in (d/'limits.txt').read_text().splitlines())
 suffix=d.name.removeprefix('WALLET3-')
 rows.append(dict(attempt=d.name,command=value(d/'argv.txt'),exit=value(d/'exit'),wall=field('Elapsed (wall clock) time (h:mm:ss or m:ss)'),peak_rss_kb=field('Maximum resident set size (kbytes)'),cgroup_peak_bytes=value(d/'cgroup_memory_peak'),swaps=field('Swaps'),limits=limits,memory_events=events,source=milestones.get(suffix,'see retained source/driver hashes'),axioms='not applicable: no Lean'))
(r/'attempts.json').write_text(json.dumps(dict(status='target not yet established',budget=80,attempts_recorded=len(rows),attempts=rows),indent=2)+'\n')
lines=['# Host attempts','', 'Status: target not yet established.','', 'All commands, caps, admission snapshots, output, timing, RSS, cgroup peak and swap evidence remain in receipts/. No Lean result; #print axioms is not applicable. Development snapshots are explicitly distinguished from final production evidence.','', '| Attempt | Exit | Wall | Peak RSS KiB | Cgroup peak bytes | Swaps | Source |','| --- | ---: | --- | ---: | ---: | ---: | --- |']
for a in rows:lines.append(f"| {a['attempt']} | {a['exit']} | {a['wall']} | {a['peak_rss_kb']} | {a['cgroup_peak_bytes']} | {a['swaps']} | {a['source']} |")
lines+=['',f'{len(rows)} of 80 receipt directories recorded. Missing exit means still running, never PASS. Failed/aborted attempts are retained.']
(r/'ATTEMPTS.md').write_text('\n'.join(lines)+'\n')
print(json.dumps(dict(status='target not yet established',receipts=len(rows),unfinished=[a['attempt'] for a in rows if a['exit'] is None])))
