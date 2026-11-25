#!/usr/bin/env python3
"""Status: target not yet established. Recompute fixed pair rule, never exclude rows."""
import copy,hashlib,json,pathlib
r=pathlib.Path(__file__).resolve().parent
result=json.loads((r/'size/size-result.json').read_text());pairs=result['pairs']
assert len(pairs)==10
assert {(p['kind'],p['round']) for p in pairs}=={(k,i) for k in ['transfer','withdrawal'] for i in range(5)}
old=json.loads((r.parent/'wallet-2/public/size-result.json').read_text())
def within(rows):return all(p['wallet']['wall_seconds']<=p['direct']['wall_seconds']*1.10 for p in rows)
plant=copy.deepcopy(pairs);plant[0]['wallet']['wall_seconds']=2*plant[0]['direct']['wall_seconds'];assert not within(plant)
checks=[];lines=['# WALLET-3 G-SIZE','', 'Status: target not yet established.','', 'Fixed rule: every one of the ten individual pairs must be within +10%. No pair is excluded or repeated. WALLET-2’s old failed result remains in ../wallet-2/SIZE.md.','', '| Spend | Round / order | Wallet s | Direct s | Ratio | +10% | Load at admission |','| --- | --- | ---: | ---: | ---: | --- | ---: |']
for p in pairs:
 k,i=p['kind'],p['round'];assert p['order']==('direct-wallet' if i%2==0 else 'wallet-direct')
 ref=next(a for a in old['pairs'] if a['kind']==k and a['round']==i)
 for field in ['compiled_public_sha256','request_sha256']:assert p[field]==ref[field]
 path=r/'size'/f'conditions-WALLET3-size-34-{k}-{i}.jsonl'
 all_states=[json.loads(s) for s in path.read_text().splitlines()]
 admitted=[s for s in all_states if s['admit'] and s['other_slot_locks_held']]
 assert len(admitted)==1
 c=admitted[0];assert c['load']<4 and not c['other_heavy_scopes'] and c['uptime']
 for mode in ['direct','wallet']:assert 1<=p[mode]['attempts']<=8 and p[mode]['wall_seconds']>0
 ratio=p['wallet']['wall_seconds']/p['direct']['wall_seconds'];ok=ratio<=1.10
 assert p['within_10_percent']==ok and abs(ratio-p['ratio'])<1e-12
 lines.append(f"| {k} | {i}/{p['order']} | {p['wallet']['wall_seconds']:.6f} | {p['direct']['wall_seconds']:.6f} | {ratio:.6f} | {'PASS' if ok else 'FAIL'} | {c['load']:.2f} |")
 checks.append(dict(kind=k,round=i,time_utc=c['time_utc'],uptime=c['uptime'],load=c['load'],other_heavy_scopes=c['other_heavy_scopes'],other_slot_locks_held=True,conditions_sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
receipt=r/'receipts/WALLET3-size-34'
assert (receipt/'exit').read_text().strip()=='0'
limits=dict(s.split() for s in (receipt/'limits.txt').read_text().splitlines());assert limits['memory.high']==limits['memory.max']=='8589934592' and limits['memory.swap.max']=='0'
events=dict(s.split() for s in (receipt/'memory_events').read_text().splitlines())
passed=within(pairs)
lines+=['',f"G-SIZE: {'PASS' if passed else 'FAIL'} on these ten pairs only. Maximum ratio {max(p['ratio'] for p in pairs):.6f}. All request/compiled-public hashes equal the corresponding WALLET-2 inputs.",'', 'Host: fv_slot release, FV_CAP_G=8, MemoryHigh=MemoryMax=8 GiB, MemorySwapMax=0; four pinned CPUs, Rayon=2. Every admission records uptime, scope reservations and all three other slot locks. The complete snapshots are in size/conditions-*.jsonl. No other heavy scope was admitted before any measured pair.', '',f"Memory events: `{json.dumps(events,sort_keys=True)}`. Peak, RSS, exact command, exit, swaps and wall time are in receipts/WALLET3-size-34/ and ATTEMPTS.md.",'', 'The timing-rule checker first rejects a copy with one wallet clock doubled, then evaluates the actual unchanged ten rows. This arithmetic plant is separate from the compiled wallet G-SPEC plants. No aggregate ratio substitutes for a failing individual pair.', '', 'All earlier size scopes ran zero calls: 16 failed copied-fast-snapshot startup; 27/32 stopped premeasurement to correct admission queuing. No measured sample was removed. The assigned prover pin is ea976ef67b6; the subsequently published dd3a383a63f8 client pin is outside this measurement.']
if passed:lines+=['','The conditional prover-free diagnostic was not run: no pair failed. Its ignored release target remains available, without substituting another gate.']
else:lines+=['','Individual failures remain failures. The separately scoped prover-free diagnostic is recorded in receipts/WALLET3-overhead-19/.']
(r/'SIZE.md').write_text('\n'.join(lines)+'\n')
(r/'SIZE-CHECK.json').write_text(json.dumps(dict(status='target not yet established',plant='FIRE',plant_scope='copied result: double one wallet clock',real='PASS' if passed else 'FAIL',pairs=10,reference_inputs_equal=True,limits=limits,memory_events=events,host_conditions=checks),indent=2)+'\n')
print(json.dumps(dict(status='target not yet established',pairs=10,passed=passed,max_ratio=max(p['ratio'] for p in pairs))))
