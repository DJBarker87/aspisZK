#!/usr/bin/env python3
"""Lane R2H: compute of a round gate's runs against another round gate's runs (here: round 2h part 2 against rounds/nx8,
whose verifier and Pool ELFs are the head's, 33d66a28 / 6302e355). Usage: python3 -I r2h_compute_cmp.py <base round dir>
<round dir>. Prints one row per run present in both: file, scenario, ELF label, variant/mode, transaction and verifier
compute, base and round, and the change; the post-state hash equality where the run records one. Then the heaviest
transaction compute in each. A tool record; nothing here is a proof."""
import sys, os, json
base, rnd = sys.argv[1:3]
def runs(d):
    out = {}
    for f in sorted(os.listdir(d)):
        if not f.endswith('.json') or not (f.startswith('replay-') or f.startswith('worst-')):
            continue
        j = json.load(open(os.path.join(d, f)))
        if 'results' in j:
            for r in j['results']:
                for e in r['elfs']:
                    for x in e['runs']:
                        out[(f, r['scenario'], e['elf'], x.get('variant', ''))] = (x.get('transaction_cu'), x.get('verifier_cu'), x.get('post_state_sha256'), x.get('error'), e['elf_sha256'][:8])
        else:
            for x in j['runs']:
                out[(f, j.get('recorded_signature', '')[:8], 'one-tx', x.get('mode', ''))] = (x.get('transaction_cu'), x.get('verifier_cu'), x.get('post_state_sha256'), x.get('error'), j.get('one_tx_verifier_elf_sha256', '')[:8])
    return out
a, b = runs(base), runs(rnd)
print('file\tscenario\telf\tvariant\tbase elf\tround elf\tbase tx\tround tx\tchange tx\tbase verifier\tround verifier\tchange verifier\tpost-state equal\terrors')
heavy = {'base': 0, 'round': 0}
for k in a:
    if k not in b:
        print('\t'.join(map(str, k)) + '\tonly in base'); continue
    x, y = a[k], b[k]
    dt = (y[0] - x[0]) if (x[0] is not None and y[0] is not None) else ''
    dv = (y[1] - x[1]) if (x[1] is not None and y[1] is not None) else ''
    ps = '' if x[2] is None and y[2] is None else str(x[2] == y[2])
    print('\t'.join(map(str, k)) + f'\t{x[4]}\t{y[4]}\t{x[0]}\t{y[0]}\t{dt}\t{x[1]}\t{y[1]}\t{dv}\t{ps}\t{x[3]}|{y[3]}')
    if k[0].startswith('worst-') and x[3] is None and y[3] is None and x[0] and y[0]:
        heavy['base'] = max(heavy['base'], x[0]); heavy['round'] = max(heavy['round'], y[0])
for k in b:
    if k not in a:
        print('\t'.join(map(str, k)) + '\tonly in round')
print(f'# heaviest worst-case transaction compute: base {heavy["base"]}, round {heavy["round"]}, change {heavy["round"] - heavy["base"]} ({(heavy["round"] - heavy["base"]) / heavy["base"] * 100:.4f} percent)')
