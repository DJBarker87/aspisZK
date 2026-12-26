"""Collect one checked result per selected module, without host metadata."""
import argparse
import csv
import hashlib
import re
import subprocess
from decimal import Decimal
from pathlib import Path

HERE = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def summarise(logdir, revision):
    sha = subprocess.check_output(['git','rev-parse','--verify',revision+'^{commit}'],
                                  cwd=HERE, text=True).strip()
    selection = HERE/'selection.tsv'
    prefix = 'docs/v2-128/d1sound/'
    if subprocess.check_output(['git','show',sha+':'+prefix+selection.name], cwd=HERE) != selection.read_bytes():
        raise SystemExit('Selection does not match source revision')
    checks = ['module\texit\twall_seconds\tpeak_rss_KiB\tswaps\tsha256\taudits']
    audits = ['module\tdeclaration\taxioms']
    wall, rss, swaps = Decimal(0), 0, 0
    for row in csv.DictReader(selection.read_text().splitlines(), delimiter='\t'):
        if row['mode'] != 'focused':
            continue
        m = row['module']
        log = (logdir/(m+'.log')).read_text()
        stats = re.findall(r'^STATS\t(.*)$',log,re.M)
        if len(stats) != 1 or 'sorryAx' in log or 'error:' in log:
            raise ValueError(m)
        name, status, sec, peak, count, digest = stats[0].split('\t')
        if (name, status, digest) != (m,'0',row['sha256']):
            raise ValueError(stats)
        wall += Decimal(sec)
        rss = max(rss,int(peak))
        swaps += int(count)
        found = re.findall(r"^'([^'\n]*(?:'[^'\n]*)*)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",log,re.M)
        if len(found) != log.count('depends on axioms:') + log.count('does not depend on any axioms'):
            raise ValueError('Incomplete audit in '+m)
        for decl, names in found:
            values = [s.strip() for s in names.split(',') if s.strip()]
            if set(values)-ALLOWED:
                raise ValueError((decl,values))
            audits.append('\t'.join((m,decl,','.join(values) or 'none')))
        checks.append(stats[0]+'\t'+str(len(found)))
    if not any(line.startswith('d1sound.Audit\tV2Model.secureD1Adaptive\t') for line in audits):
        raise ValueError('Missing adaptive theorem audit')
    for title, lines in [('checks',checks), ('axioms',audits)]:
        (HERE/(title+'.tsv')).write_text('\n'.join(lines)+'\n')
    metadata = [f'source {sha}', f'targets {len(checks)-1}', f'audits {len(audits)-1}',
                f'sum_wall_seconds {wall}', f'peak_rss_KiB {rss}', f'swaps {swaps}']
    for f in ('selection.tsv','checks.tsv','axioms.tsv'):
        metadata.append(f'sha256 {hashlib.sha256((HERE/f).read_bytes()).hexdigest()}  {f}')
    summary = '\n'.join(metadata)+'\n'
    (HERE/'results.txt').write_text(summary)
    print(summary, end='')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('logs', type=Path)
    parser.add_argument('revision')
    args = parser.parse_args()
    summarise(args.logs, args.revision)
