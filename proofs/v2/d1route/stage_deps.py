"""Stage the updated D1-instantiated redirect3/d1sound tail and d1inst chain slice."""
import argparse
import contextlib
import hashlib
import io
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def stage_deps(out: Path, check: bool):
    sys.path.insert(0, str(ROOT / 'd1sound'))
    import campaign as d1campaign

    def get(m: str) -> str:
        rel = m.replace('.', '/') + '.lean'
        p = ROOT / rel
        if p.is_file():
            return p.read_text()
        raise ValueError(f'Missing {rel}')

    # Instantiate the D1-specialised redirect3 + d1sound tail using d1sound/campaign.py
    def inst(s: str) -> str:
        return d1campaign.instantiate(s)

    t = get('model.NoDuplicateNotes')
    lemma = (
        'open V2.Funds.MerkleForest24\n'
        + t[t.index('private inductive CreatedSource'):t.index('/-- **Conclusion (d.1)')]
        + '''theorem d1_no_empty (L : CampaignLedger) (hL : LedgerValid (profile d1) L) :
    NoEmptyCommitment modelPoseidon24Ops L := by
'''
        + t[t.index('  intro n hn', t.index('theorem pin3_no_empty_commitment')):t.index('/-- Distinct accepted spends')].replace(
            'createdNote_source ops', 'createdNote_source modelPoseidon24Ops'
        )
    )
    sec = inst(get('redirect3.Secure'))
    sec = sec.replace('def spends :', lemma + '#print axioms d1_no_empty\n\ndef spends :')
    sec = sec.replace('pin3_no_empty_commitment _ _ _ good', 'd1_no_empty _ good')
    d1sound_ledger = sec[:sec.index('\nnamespace V2Model\n')]

    m4r = get('model4.Redirect3').replace('import redirect3.Secure', 'import d1sound.Adaptive')
    m4r = m4r[:m4r.index('theorem d1Payments')] + m4r[m4r.index('#print axioms alternatives'):]
    m4r = (
        inst(m4r.replace('#print axioms d1Payments\n', ''))
        .replace('pin3Payments', 'd1Payments')
        .replace('secureAdaptive', 'secureD1Adaptive')
        .replace('Offset.Model', 'D1.Model')
        .replace('Q u 4', 'Q u 6')
        .replace('3*h', '6*h')
        .replace('(Q+u) 4', '(Q+u) 6')
        .replace('b ideal).2.2.2', 'b ideal).2.2.2.2')
    )

    tail = [
        ('redirect3/Lists.lean', get('redirect3.Lists')),
        ('redirect3/Game.lean', get('redirect3.Game')),
        ('redirect3/Reduction.lean', get('redirect3.Reduction')),
        ('redirect3/Owner.lean', get('redirect3.Owner')),
        ('redirect3/Offset.lean', get('redirect3.Offset')),
        ('redirect3/Instances.lean', get('redirect3.Instances')),
        ('redirect3/Campaign.lean', get('redirect3.Campaign')),
        ('redirect3/Pin.lean', inst(get('redirect3.Pin')).replace('opened valid', 'openedD1 valid').replace('exact opened (', 'exact openedD1 (')),
        ('redirect3/Ledger.lean', 'import model.Bridge.Entry\n' + inst(get('redirect3.Ledger'))),
        ('redirect3/Consumption.lean', get('redirect3.Consumption')),
        ('redirect3/Bound.lean', get('redirect3.Bound')),
        ('d1sound/Ledger.lean', d1sound_ledger),
        ('redirect3/D1.lean', get('redirect3.D1').replace('secureD1Adaptive', 'secureD1Conditional')),
        ('d1sound/Adaptive.lean', get('d1sound.Adaptive')),
        ('model4/Redirect3.lean', m4r),
        ('d1sound/Audit.lean', get('d1sound.Audit')),
    ]

    # Stage the 8 d1inst chain modules imported transitively by d1inst.Registry
    sys.path.insert(0, str(ROOT / 'd1inst'))
    import stage as d1inst_stage
    with contextlib.redirect_stdout(io.StringIO()):
        d1inst_all = dict(d1inst_stage.ordered())
    d1inst_need = ['Generic', 'Blocks', 'Cells', 'Deposit', 'Transfer', 'Withdrawal', 'Ledger', 'Registry']
    for name in d1inst_need:
        tail.append((f'd1inst/{name}.lean', d1inst_all[name]))

    for rel, text in tail:
        data = text.encode()
        path = out / rel
        if not check:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        if path.read_bytes() != data:
            raise SystemExit('Source mismatch in ' + rel)
        print(hashlib.sha256(data).hexdigest(), ' ' + rel)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    stage_deps(args.output, args.check)


if __name__ == '__main__':
    main()
