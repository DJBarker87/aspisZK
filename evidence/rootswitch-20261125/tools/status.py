#!/usr/bin/env python3
"""Acknowledge one committed receipt, then wait briefly for the next barrier."""
import argparse,json,os,pathlib,re,time
p=argparse.ArgumentParser();p.add_argument('marker',nargs='?',default='DONE');p.add_argument('--ack');p.add_argument('--wait',type=float,default=0);a=p.parse_args()
w=pathlib.Path(os.environ['W']);assert re.fullmatch(r'DONE(?:-[A-Za-z0-9_-]+)?',a.marker)
assert 0<=a.wait<=55
if a.ack:
    assert re.fullmatch(r'[A-Za-z0-9_-]+',a.ack)
    receipt=w/'receipts'/a.ack;assert (receipt/'result.json').exists()
    (receipt/'ACK').touch()
summary='SUMMARY'+a.marker[4:]+'.json';deadline=time.monotonic()+a.wait
while True:
    pending=[]
    for p in sorted((w/'receipts').glob('*/result.json')):
        if (p.parent/'ACK').exists():continue
        r=json.loads(p.read_text())
        if r['exit']:
            text=(p.parent/'output').read_text(errors='replace')
            text=text.replace(str(w),'$W').replace(str(pathlib.Path.home()),'$BUILD_HOME')
            r['diagnostic']='\n'.join(line for line in text.splitlines() if any(word in line.lower() for word in ['error','exception','killed','abort']) or line.startswith('  '))[:12000]
        pending.append(r)
    done=(w/a.marker).exists()
    if pending or done or time.monotonic()>=deadline:break
    time.sleep(.25)
print(json.dumps(dict(pending=pending,done=done,summary=json.loads((w/summary).read_text()) if (w/summary).exists() else None)))
