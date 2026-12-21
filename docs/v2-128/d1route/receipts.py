"""Collect one checked result per selected module, without host metadata."""
import argparse
import stage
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
    prefix = 'docs/v2-128/d1route/'
    for file in sorted(HERE.glob('*.py')) + sorted(HERE.glob('*.lean')):
        if subprocess.check_output(['git','show',sha+':'+prefix+file.name], cwd=HERE) != file.read_bytes():
            raise SystemExit('Source revision mismatch in '+file.name)
    checks = ['module\texit\twall_seconds\tpeak_rss_KiB\tswaps\tsha256\taudits']
    audits = ['module\tdeclaration\taxioms']
    wall, rss, swaps = Decimal(0), 0, 0
    for name in stage.TARGETS:
        m = 'd1route.' + name
        data = stage.source(name)
        log = (logdir/(m+'.log')).read_text()
        stats = re.findall(r'^STATS\t(.*)$',log,re.M)
        if len(stats) != 1 or 'warning:' in log or 'sorryAx' in log or 'error:' in log:
            raise ValueError(m)
        name, status, sec, peak, count, digest = stats[0].split('\t')
        if (name, status, digest) != (m,'0',hashlib.sha256(data).hexdigest()):
            raise ValueError(stats)
        wall += Decimal(sec)
        rss = max(rss,int(peak))
        swaps += int(count)
        found = re.findall(r"^'([^'\n]*(?:'[^'\n]*)*)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",log,re.M)
        if not found or len(found) != log.count('depends on axioms:') + log.count('does not depend on any axioms'):
            raise ValueError('Incomplete audit in '+m)
        for decl, names in found:
            values = [s.strip() for s in names.split(',') if s.strip()]
            if set(values)-ALLOWED:
                raise ValueError((decl,values))
            audits.append('\t'.join((m,decl,','.join(values) or 'none')))
        checks.append(stats[0]+'\t'+str(len(found)))
    if not any(line.startswith('d1route.Audit\tV2Model.D1Route.secureD1Adaptive\t') for line in audits):
        raise ValueError('Missing adaptive theorem audit')
    for title, lines in [('checks',checks), ('axioms',audits)]:
        (HERE/(title+'.tsv')).write_text('\n'.join(lines)+'\n')
    metadata = [f'source {sha}', f'unlink2 {stage.REV}', f'fixtures {stage.fixtures.CHAIN}', f'targets {len(checks)-1}', f'audits {len(audits)-1}',
                f'sum_wall_seconds {wall}', f'peak_rss_KiB {rss}', f'swaps {swaps}']
    for f in ('checks.tsv','axioms.tsv'):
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
