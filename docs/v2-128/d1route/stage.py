"""Stage UNLINK2 under a disjoint namespace beside cached D1SOUND and D1INST."""
from pathlib import Path
from subprocess import check_output
import argparse
import hashlib
import external_cert
import fixtures

HERE = Path(__file__).resolve().parent
REV = 'ab5bbb9d3931007b302336420796ee2e02005717'


def port(name):
    if name == 'LinkedBytes':
        return fixtures.generate()
    if name == 'ExternalCert':
        return external_cert.generate()
    src = check_output(['git', 'show', f'{REV}:docs/v2-128/unlink/{name}.lean'],
                       cwd=HERE, text=True)
    src = src[:src.index('/-!')] + src[src.index('noncomputable section'):]
    if name == 'Campaign':
        src = src[:src.index('/-! ## Merkle Membership')] + src[src.index('#print axioms Routing.'):]
        src = src.replace('#print axioms sentinelMissRate\n', '')
    if name == 'Bound':
        src = src[:src.index('theorem varMinorise')] + src[src.index('end Poly'):]
        src = src[:src.index('/-- Ideal-permutation distinguishing')] + src[src.index('private theorem activeCard_le'):]
        src = src[:src.index('/-- Main unified')]+'''#print axioms totalRun
#print axioms budget_cap
#print axioms planSplit
end V2Model.FG.Unlink
'''
        for lemma in ['varReplay','varSigmaExt','safeSeparate','budget_cap','planSplit']:
            src = src.replace('private theorem '+lemma, 'theorem '+lemma)
    return (src.replace('V2Model.FG.Unlink','V2Model.FG.Routed')
            .replace('import unlink.Campaign','import d1route.Campaign')
            .replace('import unlink.Rows','import d1route.Rows'))


TARGETS = ('Campaign Rows Bound Counting Owner Wallet Ledger Transfer Reduction Adaptive '
           'Chain Snapshot Family LinkedBytes Linked ExternalCert Path Budget Audit').split()


def source(name):
    if name in ('Campaign', 'Rows', 'Bound', 'LinkedBytes', 'ExternalCert'):
        return port(name).encode()
    return (HERE / (name + '.lean')).read_bytes()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for name in TARGETS:
        data = source(name)
        path = args.output / 'd1route' / (name + '.lean')
        if not args.check:
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(data)
        if path.read_bytes() != data:
            raise SystemExit('Source mismatch in '+name)
        print(hashlib.sha256(data).hexdigest(), ' d1route/'+path.name)


if __name__ == '__main__':
    main()
