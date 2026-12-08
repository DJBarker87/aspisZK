#!/usr/bin/env python3
"""Source check: for every target the runner compiled (last exit-0 ledger row), the sha256 of the
source file in this checkout must equal the source_sha256 the runner recorded.  Run from the repo root:
  python3 tools/pinrep/source_check.py build/proofs/pinrep/LEDGER-default.tsv build/proofs/pinrep/LEDGER-quick.tsv"""
import csv, hashlib, os, sys
bad_total = 0
for led in sys.argv[1:]:
    rows = list(csv.DictReader(open(led), delimiter='\t'))
    last = {}
    for r in rows:
        if r['exit'] == '0':
            last[r['target']] = r
    miss = [t for t in last if not os.path.isfile(t)]
    bad = [t for t, r in last.items() if t not in miss and hashlib.sha256(open(t, 'rb').read()).hexdigest() != r['source_sha256']]
    print(f"{led}: ledger rows {len(rows)}, compiled targets {len(last)}, failed attempt rows {sum(r['exit'] != '0' for r in rows)}, "
          f"missing in checkout {len(miss)}, sha256 mismatch (stale object) {len(bad)}")
    for t in miss + bad:
        print('  STALE/MISSING', t)
    bad_total += len(miss) + len(bad)
sys.exit(1 if bad_total else 0)
