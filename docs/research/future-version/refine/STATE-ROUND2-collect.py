#!/usr/bin/env python3
"""Status: target not yet established. Read existing STATE receipts only."""
import json
import pathlib
import re

W = pathlib.Path('/home/dombarker/project-offloads/future-version-20261111')
files = ['admission.log', 'argv.txt', 'cgroup_memory_peak', 'exit', 'limits.txt',
         'memory_events', 'scope_wall', 'slot.txt', 'stderr.log', 'stdout.log', 'time.log']
attempts = sorted(p.name for p in (W / 'receipts').glob('STATE1-r2-*'))
records = []
for attempt in attempts:
    receipt = W / 'receipts' / attempt
    data = {name: (receipt / name).read_text() for name in files if (receipt / name).exists()}
    digest = (W / 'state-1' / (attempt + '-input.sha256')).read_text().split()[0]
    timing = data.get('time.log', '')
    def field(pattern):
        match = re.search(pattern, timing)
        return match.group(1) if match else None
    module = pathlib.Path(data.get('argv.txt', 'unknown').strip().splitlines()[-1]).stem
    records.append(dict(attempt=attempt, module=module,
        path='docs/research/future-version/lean/refine/' + module + '.lean', source_sha256=digest,
        exit=int(data['exit']) if 'exit' in data else None,
        wall_time=field(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)'),
        peak_rss_kb=field(r'Maximum resident set size \(kbytes\): (\d+)'),
        swaps=field(r'Swaps: (\d+)'), receipt_files=data))
print(json.dumps(dict(status='target not yet established',
    source_revision_before_round2='db290c7d6314888553897a126126d593c7eb5f79',
    environment='X20; unchanged dependencies reused; only new/changed STATE files compiled',
    round1_reused=dict(attempt='STATE1-admission-08',
        source_sha256='67847dbb7175f3a8e19fa4e0dc33a036679bb8fd4ba6f557ae9736ddd554508c',
        receipt='STATE-ROUND1-COMPILES.json', recompiled=False),
    attempts=records), indent=2))
