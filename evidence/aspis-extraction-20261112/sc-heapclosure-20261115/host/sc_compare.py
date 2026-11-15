#!/usr/bin/env python3
"""Stream C lane sc-heapclosure (tool record, nothing proved). Compares f2_pool_replay outcome files of the three Pool
ELFs (labels frozen, rejected, head) on the same specs, and reads the heap-measurement builds (labels frozen-heap,
rejected-heap, head-heap).
Per case: result and compute of each release ELF; whether rejected and head are byte-identical to frozen in the outcome
file apart from line 1 (ELF hash, spec, compute, fee) and the runtime's 'consumed N of M compute units' log lines
(same_all), and whether the result line, return data, every account line and every cpi line agree (same_state: the
same-post-state comparison without log lines); the Pool's abort log line when its result is not a program error code;
for each heap build: the result, whether it equals the release ELF's result, and the bytes the Pool's allocator had
handed out when the instruction returned (sol_log_64 0x48454150), or none.
usage: sc_compare.py <dir> <out.tsv> <spec dir>   (reads <dir>/<label>/<case>.rust)"""
import os, re, sys
D, OUT, SPECS = sys.argv[1:4]
cases = sorted(f[:-len('.spec.json')] for f in os.listdir(SPECS) if f.endswith('.spec.json'))
CONSUMED = re.compile(r'^# log Program [1-9A-HJ-NP-Za-km-z]+ consumed [0-9]+ of [0-9]+ compute units$')
HEAP = re.compile(r'Program log: 0x48454150, 0x([0-9a-f]+), 0x0, 0x0, 0x0')
def read(label, case):
    p = os.path.join(D, label, case + '.rust')
    return open(p).read().split('\n') if os.path.exists(p) else None
def result(o): return o[1][len('result '):] if o and o[1].startswith('result ') else 'missing'
def cu(o):
    m = re.search(r'compute (\d+)', o[0]) if o else None
    return m.group(1) if m else '-'
def body(o): return [x for x in o[1:] if not CONSUMED.match(x)]
def state(o): return [x for x in o[1:] if x.startswith(('result ', 'return_data', 'account ', 'cpi '))]
def abort(o):
    for x in o or []:
        if x.startswith('# log Program log: Error: memory allocation failed') or 'panicked' in x:
            return x[len('# log '):]
    return ''
def heap(o):
    v = [int(m.group(1), 16) for x in o or [] for m in [HEAP.search(x)] if m]
    return str(v[-1]) if v else 'none'
hdr = ['case', 'frozen_result', 'frozen_cu', 'rejected_result', 'rejected_cu', 'rejected_same_all', 'rejected_same_state', 'rejected_abort_line',
       'head_result', 'head_cu', 'head_same_all', 'head_same_state', 'frozen_heap_bytes', 'rejected_heap_bytes', 'head_heap_bytes', 'heapbuilds_result_equal_release']
rows = ['\t'.join(hdr)]
for c in cases:
    f, r, h = read('frozen', c), read('rejected', c), read('head', c)
    fh, rh, hh = read('frozen-heap', c), read('rejected-heap', c), read('head-heap', c)
    if f is None:
        rows.append(c + '\tmissing'); continue
    yn = lambda b: 'yes' if b else 'NO'
    row = [c, result(f), cu(f)]
    for o in (r, h):
        if o is None: row += ['missing'] * (6 if o is r else 4); continue
        row += [result(o), cu(o), yn(body(o) == body(f)), yn(state(o) == state(f))]
        if o is r: row += [abort(o)]
    row += [heap(fh), heap(rh), heap(hh)]
    row += [yn(result(fh) == result(f) and result(rh) == result(r) and result(hh) == result(h))]
    rows.append('\t'.join(row))
open(OUT, 'w').write('\n'.join(rows) + '\n')
print('\n'.join(rows))
