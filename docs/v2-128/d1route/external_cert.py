"""Generate bounded Poseidon2 block certificates for a concrete external D1 transfer."""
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
    honest_sk = tx_rows[12][:10]
    honest_pk = tx_rows[11][:10]

    sk_ext = [1] + [0] * 9
    salt_ext = [2] + [0] * 9
    assert sk_ext != honest_sk

    data = {'skExt': sk_ext, 'saltExt': salt_ext, 'honestPk': honest_pk}
    body = [
        'import d1inst.Registry',
        'noncomputable section',
        'namespace V2Model.D1Route.ExternalCert',
        'open V2.Sound V2.Redirect2 V2.ZK.P15 V2Model.FG V2Model.D1Inst V2Model.D1Inst.Chain',
        'open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24',
        'open scoped Classical V2.Sound.Concrete',
        'set_option autoImplicit false',
        'set_option maxRecDepth 4096',
        'set_option maxHeartbeats 1200000',
        f'def skExt : List ℕ := {sk_ext}',
        f'def saltExt : List ℕ := {salt_ext}',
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

    block('pkExt', (0x41530001, 10), sk_ext)
    assert data['pkExt'][0] != honest_pk[0]
    body.append('theorem pkExtEq : owner (dig skExt) = dig pkExt :=')
    body.append('  low (step (ownerMsg (dig skExt)) (initial _ _) (by decide) pkExtCert)')

    block('nfExtMid', (0x41530002, 20), sk_ext + salt_ext[:4])
    block('nfExt', 'nfExtMid', salt_ext[4:10])
    body.append('theorem nfExtState : StateMatches (nullifierFinalState (dig skExt) (dig saltExt)) nfExt :=')
    body.append('  serial _ _ (by decide) (by decide) nfExtMidCert nfExtCert')
    body.append('theorem nfExtEq : modelPoseidon24Ops.nullifierHash (dig skExt) (dig saltExt) = dig nfExt :=')
    body.append('  low nfExtState')

    block('chgExtOut', 'nfExt', [0x41530007])
    chg_ext = data['chgExtOut'][10:14] + data['chgExtOut'][:6]
    data['chgExt'] = chg_ext
    body.append(f'def chgExt : List ℕ := {chg_ext}')
    body.append('theorem chgExtEq : FG.d1 false (dig skExt) (dig saltExt) = dig chgExt := by')
    body.append('  have eq := salt false nfExtState (by decide) chgExtOutCert')
    body.append('  exact eq.trans (funext (by decide : ∀ i, packed chgExtOut i = dig chgExt i))')

    block('recExtOut', 'nfExt', [0x41530008])
    rec_ext = data['recExtOut'][10:14] + data['recExtOut'][:6]
    data['recExt'] = rec_ext
    body.append(f'def recExt : List ℕ := {rec_ext}')
    body.append('theorem recExtEq : FG.d1 true (dig skExt) (dig saltExt) = dig recExt := by')
    body.append('  have eq := salt true nfExtState (by decide) recExtOutCert')
    body.append('  exact eq.trans (funext (by decide : ∀ i, packed recExtOut i = dig recExt i))')

    def note_cm(name, pk_name, val, salt_name):
        a = data[pk_name][:10] + data[salt_name][:4]
        b = data[salt_name][4:10] + [val, 77]
        block(name + 'Mid', (0x41530003, 22), a)
        block(name, name + 'Mid', b)
        assert data[name][9] != 0
        pk_expr = 'dig pk' if pk_name == 'honestPk' else f'dig {pk_name}'
        body.append(
            f'theorem {name}Eq : modelPoseidon24Ops.noteCommitment ({pk_expr}) (({val} : ℕ) : M)'
            f' 77 (dig {salt_name}) = dig {name} :='
        )
        body.append(f'  note _ _ {val} (by decide) (by decide) {name}MidCert {name}Cert')

    note_cm('extInCM', 'pkExt', 500, 'saltExt')
    note_cm('extChgCM', 'pkExt', 63, 'chgExt')
    note_cm('extRecCM', 'honestPk', 400, 'recExt')

    body.extend([
        'def extPath : Fin 24 → Bool × Digest24 := fun _ => (false, zeroDigest24)',
        'def extSpend : SpendEntry where',
        '  pub := ⟨.privateTransfer, 77,',
        '    pairLeafFold24 modelPoseidon24Ops false (dig extInCM) 24 extPath,',
        '    dig nfExt, some (dig extRecCM), dig extChgCM, 0, 37, ⟨rfl, rfl⟩⟩',
        '  wit := ⟨dig skExt, dig saltExt, 500, 400, 63, dig pk, dig recExt, dig pkExt, dig chgExt,',
        '    ⟨dig extInCM, zeroDigest24, false, trivial⟩, extPath⟩',
        '',
        'theorem extInputCM : inputCommitment24 modelPoseidon24Ops extSpend.pub extSpend.wit = dig extInCM := by',
        '  change modelPoseidon24Ops.noteCommitment (owner (dig skExt)) ((500 : ℕ) : M) 77 (dig saltExt) = _',
        '  rw [pkExtEq]',
        '  exact extInCMEq',
        '',
        'theorem extSpendValid : ProfileSpendRelation (profile d1) extSpend.pub extSpend.wit := by',
        '  refine ⟨⟨nfExtEq.symm, rfl, extChgCMEq.symm, ?_, extInputCM.symm, rfl,',
        '    fun h => absurd h (by decide), ?_⟩, chgExtEq.symm, fun _ => recExtEq.symm⟩',
        '  · exact congrArg some extRecCMEq.symm',
        '  · rw [extInputCM]; rfl',
        '',
        'theorem extSpenderNe : extSpend.wit.sk ≠ keys 0 := fun h => by',
        '  have w : dig skExt 0 = dig sk 0 := congrFun h 0',
        '  have diff : dig skExt 0 ≠ dig sk 0 := by decide',
        '  exact diff w',
        '',
        'theorem extChangeOwnerNe : extSpend.wit.changeOwner ≠ owner (keys 0) := fun h => by',
        '  have w := congrFun (h.trans pkEq) 0',
        '  exact absurd w (by decide)',
        '',
        'theorem extRecipientOwnerEq : extSpend.wit.recipientOwner = owner (keys 0) := pkEq.symm',
        '',
        'theorem extRecipientSaltEq : extSpend.wit.recipientSalt = d1 true extSpend.wit.sk extSpend.wit.salt :=',
        '  recExtEq.symm',
        '',
        '#print axioms extSpendValid',
        '#print axioms extSpenderNe',
        '#print axioms extChangeOwnerNe',
        '#print axioms extRecipientOwnerEq',
        '#print axioms extRecipientSaltEq',
        'end V2Model.D1Route.ExternalCert',
        '',
    ])
    return '\n'.join(body)


if __name__ == '__main__':
    print(len(generate()), 'bytes')
