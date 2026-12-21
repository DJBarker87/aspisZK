"""Generate an isolated V2-PIN-5 model. Never overwrite the historical modules."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tarfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from replay import build_manifest as bm
from layout import privacy, check_schedule
from port import port
from wire import WIRE, specialise

# These leaves occur in historical imports. No translated theorem is a
# release claim of this model replay.
BOUNDARIES = {'AspisV2.Funs', 'AspisV2Prover.Funs', 'Observe48', 'Observe29'}


def filename(m):
    return m.replace('.', '/') + '.lean'


def stage(work, write):
    index, _ = bm.build_release_root_index()
    generated = bm.generate_dynamic_sources()

    def get(m):
        if m in generated:
            return generated[m][2].decode()
        if m in index:
            return index[m][1].read_text()
        if m in BOUNDARIES:
            return ''
        path = HERE.parent / filename(m)
        if path.is_file():
            return path.read_text()
        if m in ('d1sound.Values','d1sound.Enclosure','d1sound.Opening','d1sound.Solver','d1sound.Ledger'):
            return ''
        raise ValueError(f'Unresolved module {m}')

    body = {}
    for m, (_, _, data, _) in generated.items():
        if not m.startswith('Priv3.'):
            continue
        s = data.decode()
        if m in ['Priv3.Priv.P11.'+n for n in ('Mask','Helper','D')]:
            cert_path = work/'certs'/filename(m.split('.')[-1])
            if not cert_path.exists():
                cert_path = HERE.parent/'lean436/Pin3/generated/Priv/P11'/filename(m.split('.')[-1])
            text = cert_path.read_text()
            s = text.replace('import Priv.', 'import Priv3.Priv.').replace('V2.ZK.', 'V2.ZK3.')
        body[m] = privacy(m, s)

    # redirect3.Instances targets the pre-UNLINK2 fresh-key API at e164f3ded25;
    # d1route uses the single-key UNLINK2 API under V2Model.FG.Routed.
    for name in ('Campaign', 'Rows', 'Bound'):
        body['unlink.' + name] = subprocess.check_output(
            ['git', 'show', f'e164f3ded25:docs/v2-128/unlink/{name}.lean'],
            cwd=HERE, text=True)
    roots = port(body, get)
    check_schedule(body["model.Bridge.Air"])
    sources, jobs, frontier = {}, {}, {}
    def visit(m):
        if m in sources or m.split('.')[0] in bm.EXTERNAL_ROOTS:
            return
        original = get(m)
        s = body.get(m, original)
        if m in WIRE or m.startswith('Priv3.'):
            s = specialise(m, s)
        imports = bm.parse_imports(s)
        for dep in imports:
            visit(dep)
        sources[m] = s
        # As in MODEL4, refresh wire literals and the listed layout lemmas.
        # Propagate every change to the AIR and privacy templates through
        # their consumers. Track dependencies even across cached modules.
        parents = set().union(*(frontier.get(d, set()) for d in imports))
        if (m in WIRE or m.startswith('d1sound.') or s != original
                or any(d in jobs and d not in WIRE for d in imports)):
            if re.search(r'\b(?:sorry|admit|axiom|native_decide)\b', bm.strip_lean_comments(s)):
                raise ValueError(f'Unexpected proof shortcut in {m}')
            jobs[m] = sorted(parents)
            frontier[m] = {m}
        else:
            frontier[m] = parents

    for m in sorted(WIRE) + roots + ['d1sound.Links', 'd1sound.Audit', 'Priv3.Ledger', 'priv3.Secure']:
        visit(m)
    manifest = ['module\tmode\tsha256']
    checksums = []
    for m, s in sources.items():
        digest = hashlib.sha256(s.encode()).hexdigest()
        mode = 'focused' if m in jobs else 'cache'
        if m in BOUNDARIES:
            mode, digest = 'external', '-'
        manifest.append(f'{m}\t{mode}\t{digest}')
        if m in jobs:
            checksums.append(f'{digest}  {filename(m)}\n')
    selection = HERE/'selection.tsv'
    result = '\n'.join(manifest)+'\n'
    if write:
        selection.write_text(result)
    elif selection.read_text() != result:
        raise ValueError('D1 selection or source hash mismatch')
    for m in jobs:
        p = work/'src'/filename(m)
        p.parent.mkdir(parents=True, exist_ok=True)
        if not p.exists() or p.read_text() != sources[m]:
            p.write_text(sources[m])
    (work/'jobs.json').write_text(json.dumps(jobs, indent=1))
    (work/'sources.sha256').write_text(''.join(checksums))
    # Preserve both priv3.Payment and Priv3.* when staging on macOS.
    with tarfile.open(work/'focused.tar.gz', 'w:gz') as archive:
        for m in jobs:
            name = 'src/'+filename(m)
            archive.add(work/name, name)
        for name in ['jobs.json','sources.sha256']:
            archive.add(work/name, name)
        for name in ['check.py','one.sh']:
            archive.add(HERE/name, 'd1sound/'+name)
    print(len(jobs), 'focused targets in', len(sources), 'modules')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('work', type=Path)
    switch = parser.add_mutually_exclusive_group()
    switch.add_argument('--write', action='store_true', help='record a new selection')
    switch.add_argument('--check', action='store_true', help='match recorded selection (default)')
    args = parser.parse_args()
    stage(args.work, args.write)
