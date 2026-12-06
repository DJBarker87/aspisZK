#!/usr/bin/env python3
"""Package one emission the way the pin3 host recipe did (OFFLOADS/pin-20261202-v2/tools/package.py), with paths as
arguments: keep the principal modules, apply the X20 shared-external packaging to the on-chain programs, and replace
the source-tree prefix by <SOURCE_TREE> on generated `Source:` lines only (reversibly). Nothing else changes.

usage: package.py <verifier|pool|client-default|client-quick> <work dir> <repository checkout>
  raw input:      <work dir>/emit-<p>/aeneas/raw/<NS> (on-chain) or <work dir>/emit-<p>/raw/ProverAspis (client)
  source prefix:  <repository checkout> (on-chain) or <work dir>/client-src-<flavour> (client)
  shared externs: the committed AspisShared files named in artefact/selection/SELECTION.tsv
  output:         <work dir>/packages/<p>/{src/..., SHA256SUMS, raw-sha256.json}
A tool record; nothing here is a proof.
"""
from pathlib import Path
import hashlib, json, re, shutil, sys

SHARED = 'evidence/aspis-extraction-20261112/x19-pkg/packaged/src/AspisShared'


def main():
    p, work, repo = sys.argv[1], Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve()
    ns = {'verifier': 'AspisX1', 'pool': 'AspisX2'}.get(p, 'ProverAspis')
    onchain = p in ('verifier', 'pool')
    raw = work / f'emit-{p}' / ('aeneas/raw' if onchain else 'raw') / ns
    prefix = str(repo if onchain else work / ('client-src-' + p.removeprefix('client-')))
    dest = work / 'packages' / p / 'src' / ns
    dest.mkdir(parents=True)
    hashes, transform = {}, {}

    def split(s):
        parts = re.split(r'(?=/-- )', s)
        blocks = {}
        for b in parts[1:]:
            names = re.findall(r'^axiom\s+(\S+)', b, re.M)
            assert len(names) == 1 and names[0] not in blocks
            blocks[names[0]] = b
        assert len(re.findall(r'^axiom\s+', s, re.M)) == len(blocks)
        return parts[0], blocks

    def normalize(data):
        out = b'\n'.join(l.replace(prefix.encode(), b'<SOURCE_TREE>') if re.match(rb'\s*Source:', l) else l
                         for l in data.split(b'\n'))
        assert out.replace(b'<SOURCE_TREE>', prefix.encode()) == data
        return out

    for m in ('TypesExternal', 'Types', 'FunsExternal', 'Funs'):
        source = raw / (m + ('_Template' if m.endswith('External') else '') + '.lean')
        data = source.read_bytes()
        hashes[source.name] = hashlib.sha256(data).hexdigest()
        if m.endswith('External') and onchain:
            h, blocks = split(data.decode())
            sharedfile = repo / SHARED / (m + '.lean')
            _, shared = split(sharedfile.read_text())
            assert all(n in blocks and blocks[n] == b for n, b in shared.items()), 'X20 shared raw mismatch'
            sh = dest.parent / 'AspisShared'
            sh.mkdir(exist_ok=True)
            shutil.copyfile(sharedfile, sh / sharedfile.name)
            h = h.replace('public import Aeneas\n', 'public import Aeneas\n' + f'public import AspisShared.{m}\n')
            data = (h + f'namespace {ns}\n' + ''.join(b for n, b in blocks.items() if n not in shared)
                    + f'\nend {ns}\n').encode()
        data = normalize(data)
        (dest / (m + '.lean')).write_bytes(data)
        transform[m] = hashlib.sha256(data).hexdigest()
    (dest.parent.parent / 'raw-sha256.json').write_text(json.dumps(hashes, indent=2) + '\n')
    with (dest.parent.parent / 'SHA256SUMS').open('w') as f:
        for x in sorted(dest.parent.rglob('*.lean')):
            f.write(hashlib.sha256(x.read_bytes()).hexdigest() + '  ' + str(x.relative_to(dest.parent.parent)) + '\n')
    print(json.dumps(dict(package=p, namespace=ns, raw=hashes, normalized=transform), indent=2))


if __name__ == '__main__':
    main()
