#!/usr/bin/env python3
"""Stream C lane sc-heapclosure (tool record, nothing proved). Tables from f3_pool_sbf runs.json files (F3's harness,
copied unchanged; its "deployed" slot is the reference, its "frozen" slot the variant).
  variant <runs.json> <label> <out.tsv>   per scenario: reference (frozen) and variant decisions, compute, whether the
        variant decides as the reference (error, Pool end line, cross-program calls) and leaves every instruction account
        byte-identical (lamports, owner, data length, data SHA-256); at the raised limit and at 1,400,000
  heap <runs.json> <out.tsv>   per scenario: the heap bytes of the reference (deployed slot) and the variant (frozen slot)
        from the 0x48454150 log line of a pool-heap-measure build, error and the abort line when no heap line
exit 1 if a scenario differs (variant) or has no heap line without a recorded abort (heap)."""
import json, sys
mode = sys.argv[1]
d = json.load(open(sys.argv[2]))
def heapof(lines):
    v = [int(l.split(',')[1].strip(), 16) for l in (lines or []) if l.startswith('Program log: 0x48454150, ')]
    return str(v[-1]) if v else 'none'
bad = 0
if mode == 'variant':
    label, out = sys.argv[3:5]
    rows = ['scenario\tids\treference_error\treference_cu\treference_at_1400000\t%s_error\t%s_cu\t%s_at_1400000\tsame_decision_raised\tsame_post_state_raised\tsame_decision_1400000\tsame_post_state_1400000' % (label, label, label)]
    for r in d['runs']:
        a, b, a14, b14 = r['deployed'], r['frozen'], r['deployed_at_1400000'], r['frozen_at_1400000']
        sd = a['error'] == b['error'] and a['pool_end'] == b['pool_end'] and a['cpis'] == b['cpis']
        sp = a['post'] == b['post']
        sd14 = a14['error'] == b14['error'] and a14['pool_end'] == b14['pool_end'] and a14['cpis'] == b14['cpis']
        sp14 = a14['post'] == b14['post']
        bad += (not (sd and sp and sd14 and sp14))
        rows.append('\t'.join(str(x) for x in [r['name'], 'Aspis' if r['name'].startswith('aspis') else 'PIN2', a['error'] or 'ok', a['transaction_cu'], a14['error'] or 'ok',
                                               b['error'] or 'ok', b['transaction_cu'], b14['error'] or 'ok', sd, sp, sd14, sp14]))
    rows.append('# reference ELF %s; %s ELF %s; instrumented %s' % (d['deployed_pool_elf_sha256'], label, d['frozen_pool_elf_sha256'], d['f3_pool_elf_sha256']))
else:
    out = sys.argv[3]
    rows = ['scenario\treference_error\treference_heap_bytes\tvariant_error\tvariant_heap_bytes\tvariant_abort_line']
    for r in d['runs']:
        a, b = r['deployed'], r['frozen']
        hb = heapof(b.get('pool_lines'))
        ab = [l for l in (b.get('pool_lines') or []) if 'memory allocation failed' in l]
        bad += (hb == 'none' and not ab)
        rows.append('\t'.join([r['name'], a['error'] or 'ok', heapof(a.get('pool_lines')), b['error'] or 'ok', hb, ab[0] if ab else '']))
    rows.append('# reference (deployed slot) ELF %s; variant (frozen slot) ELF %s' % (d['deployed_pool_elf_sha256'], d['frozen_pool_elf_sha256']))
open(out, 'w').write('\n'.join(rows) + '\n')
print('\n'.join(rows)); print('differing/unreadable scenarios:', bad); sys.exit(1 if bad else 0)
