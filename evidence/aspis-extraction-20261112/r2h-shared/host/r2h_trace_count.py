#!/usr/bin/env python3
"""Lane R2H: executed instructions inside one function of two verifier ELFs, from LiteSVM register traces.
Usage: python3 -I r2h_trace_count.py <llvm-objdump> <head.so> <head trace dir> <round.so> <round trace dir> <function start>
The function body is the set of instructions reachable from its start by fall-through and intra-function jumps,
stopping at `exit` (calls are followed by their fall-through, not entered). A trace has 12 u64 per executed
instruction, the last being pc, an instruction index into .text (address = .text address + 8 * pc). Only the trace
files of the verifier program (BLgz..., the program id the tool deploys the verifier at) are counted. Each executed
SBF instruction costs one compute unit. Attribution evidence only; nothing here is a proof."""
import sys, os, re, array, subprocess, collections
od, he, hd, re_, rd, start = sys.argv[1:7]
start = int(start, 16)
def text_addr(elf):
    out = subprocess.run([os.path.join(os.path.dirname(od), 'llvm-readelf'), '-S', '-W', elf], capture_output=True, text=True).stdout
    m = re.search(r'\.text\s+PROGBITS\s+([0-9a-f]+)', out)
    return int(m.group(1), 16)
def body(elf):
    rows = {}
    order = []
    for line in subprocess.run([od, '-d', '--no-show-raw-insn', elf], capture_output=True, text=True).stdout.split('\n'):
        m = re.match(r'^\s*([0-9a-f]+):\s+(.*)$', line)
        if m:
            a = int(m.group(1), 16); rows[a] = m.group(2).strip(); order.append(a)
    seen, todo = set(), [start]
    while todo:
        a = todo.pop()
        while a in rows and a not in seen:
            seen.add(a); i = rows[a]
            if i == 'exit':
                break
            m = re.match(r'^(ja|j[a-z]+)\b.*?([+-]0x[0-9a-f]+|[+-]\d+)(\s*<.*>)?$', i)
            if m:
                off = int(m.group(2), 16) if 'x' in m.group(2) else int(m.group(2))
                todo.append(a + 8 + 8 * off)
                if m.group(1) == 'ja':
                    break
            a += 16 if i.startswith('lddw') else 8
    return seen
def count(elf, d):
    t = text_addr(elf); b = body(elf)
    pcs_in = 0; total = 0; files = 0
    for f in sorted(os.listdir(d)):
        if not f.endswith('.program_id'):
            continue
        if not open(os.path.join(d, f)).read().strip().startswith('BLgz'):
            continue
        files += 1
        regs = array.array('Q'); regs.frombytes(open(os.path.join(d, f[:-len('.program_id')] + '.regs'), 'rb').read())
        pcs = regs[11::12]; total += len(pcs)
        c = collections.Counter(pcs)
        pcs_in += sum(c.get((a - t) // 8, 0) for a in b)
    return len(b), files, total, pcs_in
hb, hf, ht, hi = count(he, hd)
rb, rf, rt, ri = count(re_, rd)
print(f'function @{start:#x}: body instructions head {hb}, round {rb}')
print(f'head:  verifier trace files {hf}, executed instructions {ht}, inside the function {hi}')
print(f'round: verifier trace files {rf}, executed instructions {rt}, inside the function {ri}')
print(f'change inside the function {ri - hi} ({(ri - hi) / hi * 100:.2f} percent of the head function); change in all executed verifier instructions {rt - ht}')
