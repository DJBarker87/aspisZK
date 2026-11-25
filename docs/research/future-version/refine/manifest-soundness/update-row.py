#!/usr/bin/env python3
"""Update exactly one module row while preserving the rest of the manifest."""
import argparse
import json
import re
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('manifest', type=Path)
parser.add_argument('module')
parser.add_argument('commit')
parser.add_argument('sha256')
args = parser.parse_args()
if not re.fullmatch(r'[0-9a-f]{7,40}', args.commit) or not re.fullmatch(r'[0-9a-f]{64}', args.sha256):
    parser.error('expected a hexadecimal commit and 64-character SHA-256')
text = args.manifest.read_text()
data = json.loads(text)
rows = [row for row in data['modules'] if row.get('module') == args.module]
if len(rows) != 1:
    raise SystemExit(f'expected exactly one module row, found {len(rows)}')
# Find the row's original byte representation without reformatting the manifest.
marker = re.compile(r'(?m)^    \{\n      "module": ' + re.escape(json.dumps(args.module)) + r',\n')
matches = list(marker.finditer(text))
if len(matches) != 1:
    raise SystemExit(f'expected exactly one formatted row, found {len(matches)}')
start = matches[0].start() + 4
row, length = json.JSONDecoder().raw_decode(text[start:])
if row != rows[0]:
    raise SystemExit('row does not match parsed manifest')
old = text[start:start + length]
new = old
for key, value in [('commit', args.commit), ('sha256', args.sha256)]:
    new, count = re.subn(r'("' + key + r'":\s*)"[^"]*"', lambda m: m.group(1) + json.dumps(value), new)
    if count != 1:
        raise SystemExit(f'expected exactly one {key} field')
updated = json.loads(new)
expected = dict(row, commit=args.commit, sha256=args.sha256)
if updated != expected:
    raise SystemExit('unexpected row change')
print('before:', json.dumps(row, indent=2))
print('after:', json.dumps(updated, indent=2))
args.manifest.write_text(text[:start] + new + text[start + length:])
