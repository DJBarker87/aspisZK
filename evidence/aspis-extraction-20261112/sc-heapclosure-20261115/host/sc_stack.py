#!/usr/bin/env python3
"""Stream C lane sc-heapclosure (tool record, nothing proved). Frame sizes of the functions of a linked, unstripped Pool
ELF (the cargo-build-sbf target directory's aspis_pool.so, not the stripped output), from llvm-objdump -d. cargo-build-sbf
prints 'Stack offset of N exceeded max offset of 4096' only for frames over 4096 bytes, so a function under the limit has
no warning; this script reads the frame instead: the largest N of any frame-pointer-relative access in the function body
(an instruction addressing [r10 - N], or a register copied from r10 by `mov64 rA, r10` and then moved by `add64 rA, -N`). It is an
estimate of the function's own frame (callee frames are separate and not added) from direct addressing; it does not
see an access made through a register computed another way.
usage: sc_stack.py <objdump> <unstripped.so> <out.tsv> [substring ...]   rows: all functions with frame >= 512 bytes and every
function whose name contains one of the substrings"""
import re, subprocess, sys
objdump, so, out = sys.argv[1:4]
subs = sys.argv[4:]
txt = subprocess.run([objdump, '-d', '--no-show-raw-insn', so], capture_output=True, text=True, check=True).stdout
frame, mark, cur = {}, set(), None
HDR = re.compile(r'^[0-9a-f]+ <(.+)>:$')
INS = re.compile(r'^\s*[0-9a-f]+:\s+(.*)$')
OFF = re.compile(r'\[r10 - (0x[0-9a-f]+|\d+)\]')
for line in txt.split('\n'):
    m = HDR.match(line)
    if m:
        cur = m.group(1); frame.setdefault(cur, 0); mark = set(); continue
    mi = INS.match(line)
    if cur is None or not mi: continue
    s = mi.group(1).strip()
    for o in OFF.finditer(s):
        frame[cur] = max(frame[cur], int(o.group(1), 0))
    mm = re.match(r'^mov64 (r\d+), r10$', s)
    if mm: mark.add(mm.group(1)); continue
    ma = re.match(r'^add64 (r\d+), -(0x[0-9a-f]+|\d+)$', s)
    if ma and ma.group(1) in mark:
        frame[cur] = max(frame[cur], int(ma.group(2), 0)); continue
    mw = re.match(r'^(?:mov64|mov32|add64|sub64|mul64|or64|and64|lsh64|rsh64|ldx\w+|lddw|neg64|add32) (r\d+), ', s)
    if mw and mw.group(1) in mark: mark.discard(mw.group(1))
def demangle(n): return re.sub(r'17h[0-9a-f]{16}E$', '', n)
rows = [(demangle(n), v) for n, v in frame.items()]
rows = sorted(rows, key=lambda r: -r[1])
with open(out, 'w') as f:
    f.write('function\tframe_bytes_estimate\n')
    for n, v in rows:
        if v >= 512 or any(x in n for x in subs):
            f.write('%s\t%d\n' % (n, v))
print(open(out).read())
