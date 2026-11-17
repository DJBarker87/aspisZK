#!/usr/bin/env python3
"""Status: target not yet established. Collect only the new module's receipts."""
from pathlib import Path
import json, re

W = Path('/home/dombarker/project-offloads/future-version-20261111')
def collect(attempt):
    receipt = W / 'receipts' / attempt
    files = {p.name: p.read_text() for p in receipt.iterdir() if p.is_file()}
    lean_path = (W / 'state-1' / (attempt + '-lean-path.txt')).read_text().strip()
    def measured(pattern):
        match = re.search(pattern, files['time.log'])
        return match[1] if match else None
    return dict(
        attempt=attempt, module='AspisStateSystemFundingGap10', environment='X20',
        source_revision='622b7d4abac (round-10 new source snapshot identified by SHA256)',
        source_sha256=(W / 'state-1' / (attempt + '-input.sha256')).read_text().split()[0],
        LEAN_PATH=lean_path, lean_path=lean_path,
        command='env LEAN_PATH=' + lean_path + ' ' + ' '.join(files['argv.txt'].strip().splitlines()),
        compile_script='STATE-ROUND10-compile.sh', exit=int(files['exit']),
        wall_time=measured(r'Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)'),
        peak_rss_kb=measured(r'Maximum resident set size \(kbytes\): (\d+)'),
        swaps=measured(r'Swaps: (\d+)'), receipt_files=files)

print(json.dumps(dict(
    status='target not yet established',
    RuntimeAtomic6_status='named unadopted hypothesis with the owner; unused',
    poolSystemFundingOwner10_status='NEW UNADOPTED occurrence-local proposal; not assumed',
    attempts=[collect('STATE1-r10-funding-gap-01'), collect('STATE1-r10-funding-gap-02')],
    source_change_between_attempts='Comment corrected from eight to seven invocation forms; proof terms unchanged.'), indent=2))
