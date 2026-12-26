"""Generate bounded Poseidon2 block certificates for the lane-0 B3 chain (1000 -> 600+363+37 -> 250+76+37)."""
import contextlib
import io
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
D1INST = HERE.parent / 'd1inst'


def generate():
    sys.path.insert(0, str(D1INST))
    from chain import rounds
    import capture as fixture

    with contextlib.redirect_stdout(io.StringIO()):
        _, _, tx_rows, *_ = fixture.check('transfer')
    sk = tx_rows[12][:10]
    pk = tx_rows[11][:10]
    recipient = tx_rows[444][:10]

    data = {'sk': sk, 'pk': pk, 'recipient': recipient}
    body = [
        'import d1inst.Registry',
        'noncomputable section',
        'namespace V2Model.B3Witness.ChainCert',
        'open V2.Sound V2.Redirect2 V2.ZK.P15 V2Model.FG V2Model.D1Inst V2Model.D1Inst.Chain',
        'open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24',
        'open scoped Classical V2.Sound.Concrete',
        'set_option autoImplicit false',
        'set_option maxRecDepth 4096',
        'set_option maxHeartbeats 1200000',
    ]

    def block(name, start, msg):
        state = data[start] if isinstance(start, str) else [0] * 14 + list(start) + [0] * 8
        init = start if isinstance(start, str) else f'(tag {start[0]} {start[1]})'
        steps = list(rounds(state, msg))
        assert len(steps) == 16
        data[name] = steps[-1]
        mids = '\n    '.join(map(str, steps[:-1]))
        refs = ' '.join(['(Eq.refl _)'] * 16)
        body.append(f'def {name} : List ℕ := {steps[-1]}')
        body.append(f'theorem {name}Cert : poseidonBlockNat {init} {msg} = {name} :=')
        body.append(f'  @poseidonBlockNat_steps2 {init} {msg}')
        body.append(f'    {mids}')
        body.append(f'    {name}')
        body.append(f'    {refs}')

    def note_cm(name, pk_name, val, salt_name):
        a = data[pk_name][:10] + data[salt_name][:4]
        b = data[salt_name][4:10] + [val, 77]
        block(name + 'Mid', (0x41530003, 22), a)
        block(name, name + 'Mid', b)
        assert data[name][9] != 0
        body.append(
            f'theorem {name}Eq : modelPoseidon24Ops.noteCommitment (dig {pk_name}) (({val} : ℕ) : M)'
            f' 77 (dig {salt_name}) = dig {name} :='
        )
        body.append(f'  note _ _ {val} (by decide) (by decide) {name}MidCert {name}Cert')

    def spend_nf_salts(name, salt_name, roles):
        block(name + 'Mid', (0x41530002, 20), sk + data[salt_name][:4])
        block(name, name + 'Mid', data[salt_name][4:10])
        body.append(f'theorem {name}State : StateMatches (nullifierFinalState (dig sk) (dig {salt_name})) {name} :=')
        body.append(f'  serial _ _ (by decide) (by decide) {name}MidCert {name}Cert')
        body.append(f'theorem {name}Eq : modelPoseidon24Ops.nullifierHash (dig sk) (dig {salt_name}) = dig {name} :=')
        body.append(f'  low {name}State')
        for idx, label in enumerate(roles):
            block(label + 'Out', name, [0x41530007 + idx])
            out = data[label + 'Out']
            data[label] = out[10:14] + out[:6]
            bstr = str(bool(idx)).lower()
            body.append(f'def {label} : List ℕ := {data[label]}')
            body.append(f'theorem {label}Eq : FG.d1 {bstr} (dig sk) (dig {salt_name}) = dig {label} := by')
            body.append(f'  have eq := salt {bstr} {name}State (by decide) {label}OutCert')
            body.append(f'  exact eq.trans (funext (by decide : ∀ i, packed {label}Out i = dig {label} i))')

    # Lane 0, pair 0 deposit (value 1000)
    block('dep0', (0x41530006, 2), [0, 0])
    body.append('theorem dep0Eq : v2FaerieSaltSpec.depositSalt 0 0 = dig dep0 :=')
    body.append('  low (step (depositMsg 0 0) (initial _ _) (by decide) dep0Cert)')
    note_cm('inCM0', 'pk', 1000, 'dep0')

    # Spend 0: transfer (1000 -> 600 recipient + 363 change + 37 fee)
    spend_nf_salts('nf0', 'dep0', ['chgSalt0', 'recSalt0'])
    note_cm('chgCM0', 'pk', 363, 'chgSalt0')
    note_cm('recCM0', 'recipient', 600, 'recSalt0')

    # Spend 1: withdrawal (363 -> 250 withdrawn + 76 change + 37 fee)
    spend_nf_salts('nf1', 'chgSalt0', ['chgSalt1'])
    note_cm('chgCM1', 'pk', 76, 'chgSalt1')

    # Nullifier of the withdrawal's change note (for 3-note nfHit check in chainBook)
    block('nf2Mid', (0x41530002, 20), sk + data['chgSalt1'][:4])
    block('nf2', 'nf2Mid', data['chgSalt1'][4:10])
    body.append('theorem nf2State : StateMatches (nullifierFinalState (dig sk) (dig chgSalt1)) nf2 :=')
    body.append('  serial _ _ (by decide) (by decide) nf2MidCert nf2Cert')
    body.append('theorem nf2Eq : modelPoseidon24Ops.nullifierHash (dig sk) (dig chgSalt1) = dig nf2 :=')
    body.append('  low nf2State')

    # Pairwise distinctness checks
    assert len({data['dep0'][0], data['chgSalt0'][0], data['recSalt0'][0], data['chgSalt1'][0]}) == 4
    assert len({data['nf0'][0], data['nf1'][0], data['nf2'][0]}) == 3
    assert len({data['inCM0'][0], data['chgCM0'][0], data['recCM0'][0], data['chgCM1'][0]}) == 4

    body.extend([
        '#print axioms dep0Eq',
        '#print axioms inCM0Eq',
        '#print axioms nf0Eq',
        '#print axioms chgSalt0Eq',
        '#print axioms recSalt0Eq',
        '#print axioms chgCM0Eq',
        '#print axioms recCM0Eq',
        '#print axioms nf1Eq',
        '#print axioms chgSalt1Eq',
        '#print axioms chgCM1Eq',
        '#print axioms nf2Eq',
        'end V2Model.B3Witness.ChainCert',
        '',
    ])
    return '\n'.join(body)


if __name__ == '__main__':
    print(len(generate()), 'bytes')
