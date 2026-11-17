#!/usr/bin/env python3
"""Status: target not yet established. Transcribe existing receipts; execute no gate."""
import hashlib,json,pathlib,re
r=pathlib.Path(__file__).resolve().parent
rows=[]
for d in sorted((r/'receipts').glob('WALLET4-*')):
    def read(name):
        p=d/name
        return p.read_text().strip() if p.exists() else None
    t=read('time.log') or ''
    def field(label):
        m=re.search(r'^\s*'+re.escape(label)+r': (.+)$',t,re.M)
        return m.group(1) if m else None
    rows.append(dict(attempt=d.name,command=read('argv.txt'),exit=read('exit'),wall=field('Elapsed (wall clock) time (h:mm:ss or m:ss)'),peak_rss_kib=field('Maximum resident set size (kbytes)'),cgroup_peak_bytes=read('cgroup_memory_peak'),swaps=field('Swaps'),limits=read('limits.txt'),memory_events=read('memory_events'),source_revision='48c29c0c3d120f3e4e8679ad2f645df97e55f91e',axioms='not applicable: no Lean'))
(r/'attempts.json').write_text(json.dumps(dict(status='target not yet established',attempts=rows),indent=2)+'\n')
lines=['# WALLET-4 host receipts','','Status: target not yet established.','','Exact commands, source revision, admission state, limits, memory events, wall, RSS, swap and output are retained in receipts/. No Lean work; #print axioms is not applicable.','','| Attempt | Exit | Wall | RSS KiB | Cgroup peak bytes | Swaps |','| --- | ---: | --- | ---: | ---: | ---: |']
for x in rows:
    lines.append(f"| {x['attempt']} | {x['exit']} | {x['wall']} | {x['peak_rss_kib']} | {x['cgroup_peak_bytes']} | {x['swaps']} |")
lines+=['','build-01 failed on missing staged docs path dependency before compilation/tests. build-03 used the corrected complete inputs and executed the unit suite once. local-02 is the sole fresh-pool E2E. Missing exit is never a PASS.']
(r/'ATTEMPTS.md').write_text('\n'.join(lines)+'\n')
p=r/'public'
transactions=[]
def unbase58(s):
    alphabet='123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    n=0
    for c in s:
        n=n*58+alphabet.index(c)
    return b'\0'*(len(s)-len(s.lstrip('1')))+(n.to_bytes((n.bit_length()+7)//8,'big') if n else b'')
for f in p.glob('*.finalized.json'):
    raw=json.loads(f.with_name(f.name.replace('.finalized','')).read_text())
    v=json.loads(f.read_text())['transaction']
    x=dict(label=raw['label'],operation=raw['label'],signature=raw['signature'],bytes_sha256=raw['bytes_sha256'],slot=v['slot'],error=v['meta']['err'])
    for ix in v['transaction']['message']['instructions']:
        data=unbase58(ix['data'])
        if data.startswith(b'ASQ8'):
            x['operation']='terminal-rejected' if x['error'] is not None else 'terminal-success'
            x['request_sha256']=hashlib.sha256(data[:320]).hexdigest()
    transactions.append(x)
transactions.sort(key=lambda x:(x['slot'],x['signature']))
(r/'TRANSACTIONS.json').write_text(json.dumps(dict(status='target not yet established',transactions=transactions),indent=2)+'\n')
lines=['# Local transaction hashes','','Status: target not yet established.','','Every finalized transaction is listed in TRANSACTIONS.json; raw signed bytes and finalized metadata are retained in public/. These are local-validator signatures.','','| Operation | Signature | Signed bytes SHA-256 | Slot | Error |','| --- | --- | --- | ---: | --- |']
for x in transactions:
    if x['operation'] in ['deposit','keeper-0-0','keeper-0-254','keeper-0-255','terminal-rejected','terminal-success','verifier-refund'] or x['label'].startswith('keeper-1-'):
        lines.append(f"| {x['operation']} | `{x['signature']}` | `{x['bytes_sha256']}` | {x['slot']} | {json.dumps(x['error'])} |")
lines+=['','The rejected terminal is the existing deliberately compute-starved E2E step; it is followed by a fresh real proof of the same payment in the same approval session. It is not a separate plant suite. All keys and authority remain retained on the host.']
(r/'TRANSACTIONS.md').write_text('\n'.join(lines)+'\n')
