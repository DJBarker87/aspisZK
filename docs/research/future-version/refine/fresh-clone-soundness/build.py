#!/usr/bin/env python3
"""Fail-closed placeholder: the phase-2 runner has not been validated."""
import argparse, json, pathlib, sys
p=argparse.ArgumentParser(); p.add_argument('--source-commit',required=True); p.add_argument('--base-root',required=True); p.add_argument('--work',required=True); p.add_argument('--memory-cap-gib',type=int,required=True); a=p.parse_args()
w=pathlib.Path(a.work)
if not 1 <= a.memory_cap_gib <= 8: sys.exit('memory cap must be between 1 and 8 GiB')
for f in ('metadata.json','disagreements.json','stage-errors.json','order-report.json'):
 if not (w/f).is_file(): sys.exit('STOP: missing '+f)
meta=json.loads((w/'metadata.json').read_text()); report=json.loads((w/'order-report.json').read_text())
if meta['diagnostic'] or json.loads((w/'disagreements.json').read_text()) or json.loads((w/'stage-errors.json').read_text()) or report['unresolved'] or report['cycles']: sys.exit('STOP: failed or diagnostic staging/order; no compilation authorized')
sys.exit('STOP: runner and shared admission/receipt integration are not yet implemented; do not use this for phase 2')
