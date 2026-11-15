#!/usr/bin/env python3
"""Status: target not yet established. Stop only our obsolete post-1 timeout,
identified by its exact receipt wrapper and child ancestry; keep its receipt.
"""
import os,signal
from pathlib import Path
r=Path('/home/dombarker/project-offloads/future-version-20261111/receipts/R2I-21257e92f27-post-1')
if (r/'exit').exists():
 print('old post already exited', (r/'exit').read_text().strip());raise SystemExit(0)
prefix=f'R={r}; cg=/sys/fs/cgroup'.encode()
found=[]
for p in Path('/proc').iterdir():
 if not p.name.isdigit():continue
 try:args=(p/'cmdline').read_bytes().split(b'\0')
 except OSError:continue
 if len(args)>2 and Path(args[0].decode(errors='replace')).name=='bash' and args[1]==b'-c' and args[2].startswith(prefix):found.append(int(p.name))
assert len(found)==1,found
wrapper=found[0]
def children(pid):return [int(x) for x in Path(f'/proc/{pid}/task/{pid}/children').read_text().split()]
cs=children(wrapper);assert len(cs)==1,cs
timer=cs[0];args=Path(f'/proc/{timer}/cmdline').read_bytes().split(b'\0');assert args[0]==b'/usr/bin/time',args[:2]
cs=children(timer);assert len(cs)==1,cs
timeout=cs[0];fd=os.pidfd_open(timeout,0)
try:
 args=Path(f'/proc/{timeout}/cmdline').read_bytes().split(b'\0')
 assert Path(args[0].decode()).name=='timeout'
 assert b'PHASE=post' in args and b'21257e92f27' in args
 assert Path(f'/proc/{timeout}/cgroup').read_bytes()==Path(f'/proc/{wrapper}/cgroup').read_bytes()
 assert timeout in children(timer)
 signal.pidfd_send_signal(fd,signal.SIGTERM,None,0)
 print('Status: target not yet established');print('sent SIGTERM only to own obsolete timeout',timeout,'receipt',r)
finally:os.close(fd)
