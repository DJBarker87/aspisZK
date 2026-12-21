"""Generate bounded Poseidon2 block certificates for the non-degenerate fixture."""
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
        _, _, w_rows, *_ = fixture.check('withdrawal')
    sk = w_rows[12][:10]
    pk = w_rows[11][:10]
    in_salt = w_rows[28][10:14] + w_rows[44][:6]

    sk_ext = [1] + [0] * 9
    salt_ext = [2] + [0] * 9
    zero = [0] * 10

    def perm(state, msg):
        return list(rounds(state, msg))[-1]

    nf_ext_mid = perm([0] * 14 + [0x41530002, 20] + [0] * 8, sk_ext + salt_ext[:4])
    nf_ext = perm(nf_ext_mid, salt_ext[4:10])
    rec_ext_out = perm(nf_ext, [0x41530008])
    rec_ext = rec_ext_out[10:14] + rec_ext_out[:6]

    data = {'sk': sk, 'pk': pk, 'inSalt': in_salt, 'recExt': rec_ext, 'zero': zero}
    body = [
        'import d1route.ExternalCert',
        'import d1inst.Audit',
        'noncomputable section',
        'namespace V2Model.B3Witness.FixtureCert',
        'open V2.Sound V2.Redirect2 V2.ZK.P15 V2Model.FG V2Model.D1Inst V2Model.D1Inst.Chain',
        'open V2Model.D1Route.ExternalCert',
        'open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24',
        'open scoped Classical V2.Sound.Concrete',
        'set_option autoImplicit false',
        'set_option maxRecDepth 4096',
        'set_option maxHeartbeats 1200000',
        f'def inSalt : List ℕ := {in_salt}',
        'theorem inSaltEq : D1Inst.inputSalt = dig inSalt := by',
        '  funext i; fin_cases i <;> rfl',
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

    # 1. Nullifier of honest key on the note received from the external transfer
    block('nfRecExtMid', (0x41530002, 20), sk + rec_ext[:4])
    block('nfRecExt', 'nfRecExtMid', rec_ext[4:10])
    body.append('theorem nfRecExtState : StateMatches (nullifierFinalState (dig sk) (dig recExt)) nfRecExt :=')
    body.append('  serial _ _ (by decide) (by decide) nfRecExtMidCert nfRecExtCert')
    body.append('theorem nfRecExtEq : modelPoseidon24Ops.nullifierHash (dig sk) (dig recExt) = dig nfRecExt :=')
    body.append('  low nfRecExtState')

    # 2. Input commitment of the frozen withdrawal (owner = pk, value = 1000, asset = 77, salt = inSalt)
    block('wInCMMid', (0x41530003, 22), pk + in_salt[:4])
    block('wInCM', 'wInCMMid', in_salt[4:10] + [1000, 77])
    assert data['wInCM'][9] != 0
    body.append('theorem wInCMEq : modelPoseidon24Ops.noteCommitment (dig pk) ((1000 : ℕ) : M) 77 (dig inSalt) = dig wInCM :=')
    body.append('  note _ _ 1000 (by decide) (by decide) wInCMMidCert wInCMCert')

    # 3. Commitment of the fallback/unused witness (sk = 0, salt = 0, value = 0, asset = 77)
    block('pkZero', (0x41530001, 10), zero)
    body.append('theorem pkZeroEq : owner zeroDigest24 = dig pkZero :=')
    body.append('  low (step (ownerMsg zeroDigest24) (initial _ _) (by decide) pkZeroCert)')
    block('unusedCMMid', (0x41530003, 22), data['pkZero'][:10] + zero[:4])
    block('unusedCM', 'unusedCMMid', zero[4:10] + [0, 77])
    body.append('theorem unusedCMEq : modelPoseidon24Ops.noteCommitment (dig pkZero) ((0 : ℕ) : M) 77 zeroDigest24 = dig unusedCM :=')
    body.append('  note _ _ 0 (by decide) (by decide) unusedCMMidCert unusedCMCert')

    # Sanity check pairwise distinctness of limb 0 across all commitments and nullifiers
    assert data['unusedCM'][0] != data['wInCM'][0]
    assert data['unusedCM'][0] != perm(perm([0]*14+[0x41530003,22]+[0]*8, pk+rec_ext[:4]), rec_ext[4:10]+[400,77])[0]
    assert data['unusedCM'][0] != perm(perm([0]*14+[0x41530003,22]+[0]*8, pk+perm([0]*14+[0x41530006,2]+[0]*8,[3,0])[:4]), perm([0]*14+[0x41530006,2]+[0]*8,[3,0])[4:10]+[1000,77])[0]

    body.extend([
        '#print axioms inSaltEq',
        '#print axioms nfRecExtEq',
        '#print axioms wInCMEq',
        '#print axioms pkZeroEq',
        '#print axioms unusedCMEq',
        'end V2Model.B3Witness.FixtureCert',
        '',
    ])
    return '\n'.join(body)


if __name__ == '__main__':
    print(len(generate()), 'bytes')
