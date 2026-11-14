#!/usr/bin/env python3
"""F1 (fidelity run, verifier program): a deterministic seeded sample of the round gate's mutant corpus, and the
recorded inputs the corpus is built from.

The corpus is tools/r1-cost-probe/src/bin/one_tx_mutants.rs run on the two recorded PIN2 payments
(W/devnet/PIN2_TRANSACTIONS.json); its deployed-feature verdicts are W/rounds/nx6/mutants-deployed.verdicts.txt
(byte-identical to the frozen gate's W/frz/c1/mutants-deployed.verdicts.txt): `<operation> <mutant> <verdict>`.

Sample (seed 20261114, Python random.Random): per operation and per verdict value, every mutant kind present in
that class is represented by at least one line, then the class is filled up to PER_CLASS lines at random; the
four length mutants of each operation are always included. The unmutated proofs are written separately by
f1_gen ("none").

Also writes, per operation, the statement (the 1,880-byte account owned by the upload program in the stage-1
pre-state) and the proof buffer (the >50,000-byte account owned by the upload program in the stage-2 pre-state),
selected as one_tx_mutants.rs `recorded` selects them.

usage: python3 -I f1_mutant_sample.py <verdicts.txt> <PIN2_TRANSACTIONS.json> <out dir>"""
import base64, collections, hashlib, json, os, random, sys

PER_CLASS = 27
SEED = 20261114


def recorded(tx, owner, pick):
    for a in tx['pre']['accounts']:
        if not a.get('exists') or a.get('owner') != owner:
            continue
        data = base64.b64decode(a['data_base64'])
        assert len(data) == a['space']
        if pick(len(data)):
            return data
    raise SystemExit('no such recorded account')


def main():
    vpath, tpath, od = sys.argv[1:4]
    os.makedirs(od, exist_ok=True)
    lines = open(vpath).read().splitlines()
    headers = [l for l in lines if l.startswith('#')]
    rows = [l.split(' ') for l in lines if not l.startswith('#')]
    classes = collections.defaultdict(list)
    for r in rows:
        op, verdict, name = r[0], r[-1], ' '.join(r[1:-1])
        classes[(op, verdict)].append(name)
    rng = random.Random(SEED)
    chosen = []
    for (op, verdict) in sorted(classes):
        names = [n for n in classes[(op, verdict)] if n != 'none']
        by_kind = collections.defaultdict(list)
        for n in names:
            by_kind[n.split(' ')[0]].append(n)
        pick = []
        for kind in sorted(by_kind):
            if kind == 'len':
                pick += by_kind[kind]
            else:
                pick.append(rng.choice(by_kind[kind]))
        rest = [n for n in names if n not in pick]
        rng.shuffle(rest)
        pick += rest[:max(0, PER_CLASS - len(pick))]
        for n in pick:
            chosen.append((op, n, verdict))
    with open(os.path.join(od, 'mutant-sample.tsv'), 'w') as f:
        for i, (op, n, verdict) in enumerate(chosen):
            f.write('%s\t%s\t%s-%s\t%s\n' % (op, n, op, n.replace(' ', '-'), verdict))
    summary = collections.Counter((op, v) for op, _, v in chosen)
    kinds = collections.Counter((op, n.split(' ')[0]) for op, n, _ in chosen)
    all_verdicts = sorted(set(r[-1] for r in rows))
    tx = json.load(open(tpath))
    upload = tx['upload_program']
    find = {t['name']: t for t in tx['transactions']}
    files = {}
    for op in ('transfer', 'withdrawal'):
        st = recorded(find[op + '-stage1'], upload, lambda n: n == 1880)
        pr = recorded(find[op + '-stage2'], upload, lambda n: n > 50000)
        open(os.path.join(od, op + '-statement.bin'), 'wb').write(st)
        open(os.path.join(od, op + '-proof-account.bin'), 'wb').write(pr)
        files[op] = {'statement_sha256': hashlib.sha256(st).hexdigest(), 'proof_account_sha256': hashlib.sha256(pr).hexdigest(),
                     'proof_account_bytes': len(pr)}
    meta = {'verdicts_file': vpath, 'verdicts_sha256': hashlib.sha256(open(vpath, 'rb').read()).hexdigest(),
            'transactions_sha256': hashlib.sha256(open(tpath, 'rb').read()).hexdigest(),
            'corpus_headers': headers, 'seed': SEED, 'per_class': PER_CLASS, 'sample_size': len(chosen),
            'verdict_values_in_corpus': all_verdicts,
            'verdict_values_in_sample': sorted(set(v for _, _, v in chosen)),
            'per_class': {'%s %s' % k: v for k, v in sorted(summary.items())},
            'per_kind': {'%s %s' % k: v for k, v in sorted(kinds.items())},
            'corpus_class_sizes': {'%s %s' % k: len(v) for k, v in sorted(classes.items())},
            'inputs': files}
    json.dump(meta, open(os.path.join(od, 'mutant-sample.json'), 'w'), indent=1)
    print('sample %d; verdicts in corpus %s; in sample %s' % (len(chosen), all_verdicts, meta['verdict_values_in_sample']))


if __name__ == '__main__':
    main()
