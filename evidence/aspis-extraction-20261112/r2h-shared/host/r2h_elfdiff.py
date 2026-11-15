#!/usr/bin/env python3
"""Lane R2H: where two SBF ELFs of the verifier differ. Usage: python3 -I r2h_elfdiff.py <objdump> <old.so> <new.so> <out dir>
Writes sections-{old,new}.txt (llvm-readelf -S), and text.diff: a diff of the two .text disassemblies after normalising
the operands that move when code shifts (pc-relative call targets and lddw addresses), with the original lines of each
changed hunk and their addresses. The ELFs have no function symbols, so hunks are located by address only.
A tool record; nothing here is a proof."""
import sys, os, re, subprocess, difflib
od, old, new, out = sys.argv[1:5]
os.makedirs(out, exist_ok=True)
readelf = os.path.join(os.path.dirname(od), 'llvm-readelf')
for tag, f in (('old', old), ('new', new)):
    open(os.path.join(out, f'sections-{tag}.txt'), 'w').write(subprocess.run([readelf, '-S', '-W', f], capture_output=True, text=True).stdout)
def dis(f):
    t = subprocess.run([od, '-d', '--no-show-raw-insn', f], capture_output=True, text=True).stdout
    rows = []
    for line in t.split('\n'):
        m = re.match(r'^\s*([0-9a-f]+):\s+(.*)$', line)
        if m:
            rows.append((int(m.group(1), 16), m.group(2).strip()))
    return rows
def norm(i):
    i = re.sub(r'\s*<[^>]*>$', '', i)   # llvm-objdump's symbol+offset annotation of a branch target
    i = re.sub(r'^call -?0x[0-9a-f]+|^call -?\d+', 'call <rel>', i)
    i = re.sub(r'^lddw (r\d+), 0x[0-9a-f]+', r'lddw \1, <addr>', i)
    return i
a, b = dis(old), dis(new)
na, nb = [norm(x[1]) for x in a], [norm(x[1]) for x in b]
sm = difflib.SequenceMatcher(None, na, nb, autojunk=False)
ops = [o for o in sm.get_opcodes() if o[0] != 'equal']
with open(os.path.join(out, 'text.diff'), 'w') as f:
    f.write(f'instructions: old {len(a)}, new {len(b)}; differing hunks after normalisation: {len(ops)}\n')
    for tag, i1, i2, j1, j2 in ops:
        f.write(f'\n== {tag} old [{i1}:{i2}] addr {a[i1][0] if i1 < len(a) else -1:#x}..  new [{j1}:{j2}] addr {b[j1][0] if j1 < len(b) else -1:#x}..  ({i2-i1} -> {j2-j1} instructions)\n')
        lo = max(0, i1 - 6)
        for k in range(lo, i1):
            f.write(f'   {a[k][0]:#8x}  {a[k][1]}\n')
        for k in range(i1, i2):
            f.write(f' - {a[k][0]:#8x}  {a[k][1]}\n')
        for k in range(j1, j2):
            f.write(f' + {b[k][0]:#8x}  {b[k][1]}\n')
        for k in range(i2, min(len(a), i2 + 4)):
            f.write(f'   {a[k][0]:#8x}  {a[k][1]}\n')
print(f'instructions old {len(a)} new {len(b)}; hunks {len(ops)}; changed old instructions {sum(o[2]-o[1] for o in ops)}, new {sum(o[4]-o[3] for o in ops)}')
