"""Check the focused UNLINK receipts and optionally compare fresh Lean logs."""
import argparse
import csv
import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
ORDER = (
    'Public Linkage Envelope Assumptions EnvelopeReductions Events Distance '
    'Campaign Rows Bound Swap SingleKeySwap Combined Limits'
).split()
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def check(condition, detail):
    if not condition:
        raise SystemExit(f'UNLINK audit failed for {detail}')


def rows(name):
    with (ROOT / name).open() as handle:
        return list(csv.DictReader(handle, delimiter='\t'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--logs', type=Path)
    args = parser.parse_args()
    runs = rows('checks.tsv')
    axioms = rows('axioms.tsv')
    check([r['module'] for r in runs] == ORDER, 'compile order')
    check(set(p.stem for p in ROOT.glob('*.lean')) == set(ORDER), 'module inventory')
    check({r['module'] for r in axioms} == set(ORDER), 'axiom inventory')
    for row in runs:
        name = row['module']
        path = ROOT / (name + '.lean')
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        check(row['source_sha256'] == digest, name)
        check(row['exit'] == row['swaps'] == '0' and float(row['wall_s']) > 0 and
              0 < int(row['peak_RSS_KiB']) < 8 * 1024**2, name)
        rev = row['revision']
        check(re.fullmatch('[a-f0-9]{40}', rev), name)
        orig = subprocess.check_output(['git', 'show', f'{rev}:docs/v2-128/unlink/{name}.lean'],
                                       cwd=ROOT)
        check(orig == path.read_bytes(), f'{name} at {rev}')
        src = path.read_text()
        check(not re.search(r'\b(sorry|admit|native_decide|unsafe|axiom)\b', src), name)
        decls = re.findall(r'^#print axioms (\S+)$', src, flags=re.M)
        records = [a for a in axioms if a['module'] == name]
        check(
            decls
            and len(records) == len(decls)
            and all(
                a['declaration'] == d or a['declaration'].endswith('.' + d)
                for a, d in zip(records, decls)
            ),
            name,
        )
        for a in records:
            check(set(a['axioms'].split(', ')) <= STANDARD, a)
        if args.logs:
            lines = (args.logs / (name + '.log')).read_text().splitlines()
            expected = [f"'{a['declaration']}' depends on axioms: [{a['axioms']}]" for a in records]
            check(lines[:-1] == expected, name)
            stat = lines[-1].split('\t')
            check(len(stat) == 7 and stat[:3] == ['STATS', 'unlink/' + name, '0']
                  and stat[-2:] == ['0', digest], name)
    print(f'{len(runs)} checked files, {len(axioms)} axiom reports, standard axioms only')


if __name__ == '__main__':
    main()
