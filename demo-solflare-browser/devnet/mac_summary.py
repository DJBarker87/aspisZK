#!/usr/bin/env python3
"""Stage times of a mac_e2e.py run from the page's own event log. Tool code, nothing proved. Usage: mac_summary.py E2E_JSON"""
import json, sys
d = json.load(open(sys.argv[1])); out = dict(deposit=d['deposit'], scan=d.get('wallet3_scan'))
for k in ('private_send', 'public_send'):
    s = d[k]; L = s['ui_log']
    def at(i, st):
        v = [e['at'] for e in L if e['e'].get('t') == 'stage' and e['e'].get('id') == i and e['e'].get('state') == st]; return v[0] / 1000 if v else None
    sigs = sorted({e['e']['sig'] for e in L if e['e'].get('t') == 'tx'})
    out[k] = dict(checkpoint_wait=s['click_seconds'] - s['step_seconds'], proving=s['proof_seconds'],
                  request_to_settled=at('settle', 'done') - at('request', 'active'), balance_refresh=at('balance', 'done') - at('balance', 'active'),
                  step=s['step_seconds'], click_to_result=s['click_seconds'], page_tx_sigs=len(sigs), settlement=s['settlement'], pasted=s.get('pasted'))
print(json.dumps(out, indent=1))
