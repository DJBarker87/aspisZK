#!/usr/bin/env python3
"""Read pending portable receipts under a capped metadata scope."""
import json,os,pathlib,re
w=pathlib.Path(os.environ['W']);pending=[]
for p in sorted((w/'receipts').glob('*/result.json')):
 if (p.parent/'ACK').exists():continue
 r=json.loads(p.read_text())
 if r['exit']:
  text=(p.parent/'output').read_text(errors='replace')
  text=text.replace(str(w),'$W').replace(str(pathlib.Path.home()),'$BUILD_HOME')
  r['diagnostic']='\n'.join(line for line in text.splitlines() if any(word in line.lower() for word in ['error','exception','killed','abort']) or line.startswith('  '))[:12000]
 pending.append(r)
print(json.dumps(dict(pending=pending,done=(w/'DONE').exists(),summary=json.loads((w/'SUMMARY.json').read_text()) if (w/'SUMMARY.json').exists() else None)))
