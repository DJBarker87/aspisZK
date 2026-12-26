"""Verify the focused receipts, the recorded Git revision and optional fresh logs."""
import argparse
import csv
from decimal import Decimal
from hashlib import sha256
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def check(ok, label):
    if not ok:
        raise SystemExit(f'Invalid evidence for {label}')


def read(name):
    with (ROOT / name).open() as f:
        return list(csv.DictReader(f, delimiter='\t'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--logs', type=Path)
    args = parser.parse_args()
    rows, reports = read('checks.tsv'), read('axioms.tsv')
    sources = [s.split() for s in (ROOT/'sources.sha256').read_text().splitlines()]
    expected = {f'redirect3/{p.name}' for p in ROOT.glob('*.lean')} | {'model4/Redirect3.lean'}
    check({s for _, s in sources} == expected and len(sources) == len(expected), 'sources')
    check(len({r['revision'] for r in rows}) == 1, 'single revision')
    names = []
    for row, (digest, source) in zip(rows, sources, strict=True):
        module = source[:-5]
        rev = row['revision']
        check(re.fullmatch('[a-f0-9]{40}', rev) and row['module'] == module, module)
        blob = (ROOT.parent/source).read_bytes()
        original = subprocess.check_output(['git', 'show', f'{rev}:docs/v2-128/{source}'], cwd=ROOT)
        check(original == blob and sha256(blob).hexdigest() == digest == row['source_sha256'], module)
        check(row['exit'] == row['swaps'] == '0' and Decimal(row['wall_s']) > 0 and
              0 < int(row['peak_RSS_KiB']) < 8 * 1024**2, module)
        src = blob.decode()
        check(not re.search(r'\b(sorry|admit|native_decide|unsafe|axiom)\b', src), module)
        printed = re.findall(r'^#print axioms (\S+)$', src, flags=re.M)
        here = [a for a in reports if a['module'] == module]
        check(printed and len(printed) == len(here) and
              all(a['declaration'].endswith('.' + decl) for a, decl in zip(here, printed)), module)
        names.extend(a['declaration'] for a in here)
        for a in here:
            if a['axioms'] != 'none':
                check(set(a['axioms'].split(', ')) <= ALLOWED, a)
        if args.logs:
            lines = (args.logs / (Path(source).stem + '.log')).read_text().splitlines()
            art = [
                f"'{a['declaration']}' does not depend on any axioms"
                if a['axioms'] == 'none'
                else f"'{a['declaration']}' depends on axioms: [{a['axioms']}]"
                for a in here
            ]
            check(lines[:-1] == art, module)
            tag, name, status, wall, rss, swaps, sha = lines[-1].split('\t')
            check((tag, name, status, swaps, sha) == ('STATS', module, '0', '0', digest)
                  and Decimal(wall) > 0 and 0 < int(rss) < 8 * 1024**2, module)
    check(len(reports) == len(names) == len(set(names)), 'axiom inventory')
    print(len(rows), 'files,', len(reports), 'reports, standard axioms only')
    print(sum(Decimal(r['wall_s']) for r in rows), 'seconds,',
          max(int(r['peak_RSS_KiB']) for r in rows), 'KiB peak, zero swaps')


if __name__ == '__main__':
    main()
