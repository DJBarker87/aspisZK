from fractions import Fraction
import re


def numerics(key, text):
    n, u, radix = 2**20, 151520000, 2**256
    limit = 2**96 + 1369*n + 2**28*(n+n)
    loss = 8*(Fraction(3, radix)+Fraction(29591, 2**496))
    loss += 24576 * Fraction(radix % (2**31-1)**5, radix)**2
    if key == "Priv/P10/Numerics":
        loss += 2176 * Fraction(-(-radix // (2**31-1)**5), radix)
    total = n*(Fraction(u*u + 200*(1+limit), radix) + loss)
    return re.sub(r'\d{100,} /\n      \(\d{100,}', f'{total.numerator} /\n      ({total.denominator}', text)


def extend(body, root, dimensions):
    lean = root / 'lean436'
    def read(key):
        return (lean / (key+'.lean')).read_text()
    affine = read('P8/Affine').replace('import P8.Total','import priv3.Payment')
    affine = affine.replace('namespace V2.Sound.IOP.Payment','namespace V2.Sound.IOP.Payment.Pin3')
    coeff = read('P8/Coefficients')
    affine = affine[:affine.index('end V2.Sound.IOP.Payment')]
    body['Response'] = (affine.replace('variable (s : Statement)', 'def pts (x : Point) : V2.ZK.Concrete.Points := ⟨x,0,0,0,0,0,0⟩\nvariable (r : Point) (s : Statement)') +
        coeff[coeff.index('def response'):coeff.index('#print axioms')] +
        '#print axioms affineCoefficients\nend V2.Sound.IOP.Payment.Pin3\n')
    for path in sorted((lean/'Priv').glob('P*/*.lean')):
        key = str(path.relative_to(lean).with_suffix(''))
        if key in body or int(path.parent.name[1:]) >= 15:
            continue
        s = dimensions(key,path.read_text())
        if key in ('Priv/P10/Numerics','Priv/P11/Numerics'):
            s = numerics(key,s)
        if key == 'Priv/P8/Computation':
            s = 'import Response\n' + s
            s = re.sub(r'\b(pts|response|terminalAt|summand|fixedBase|diff|affineCoefficients|relation)\b',r'Payment.Pin3.\1',s)
        if key == 'Priv/P12/Result':
            s = re.sub(r'\b(summand|completeAir|individual|booleanTotal)\b',r'Payment.Pin3.\1',s)
        s = s.replace('Payment.difference','Payment.allZero')
        s = pin(s)
        if key == 'Priv/P14/Attempted':
            s = re.sub(r'(?<![.])\bselected\b','Schedule.selected',s)
            s = s.replace('def coeffRelation', '''def reindex (R : IOP.Relation M F) : IOP.Relation M F where
  lanes a := R.lanes (IOP.unpermute Payment.perm a)
  copies a := R.copies (IOP.unpermute Payment.perm a)

def coeffRelation''')
            s = s[:s.index(' : Relation M F where')] + ''' : Relation M F :=
  reindex (Payment.Pin3.relation s D)

''' + s[s.index('def coeffWitness'):]
            s = s[:s.index('def toCoeffTrace')] + '''private theorem reindexValid {R : IOP.Relation M F} (v : ValidTrace R) :
    IOP.Valid (reindex R) (coeffWitness v.1) := by
  change IOP.Valid R (IOP.unpermute Payment.perm (coeffWitness v.1))
  rw [coeffWitness, unpermute_perm_invol]
  exact v.2

''' + s[s.index('def toCoeffTrace'):s.index('  ⟨coeffWitness v.1, by')] + '''  ⟨coeffWitness v.1, reindexValid v⟩

''' + s[s.index('abbrev CoeffFamily'):]
        if key == 'Priv/P14/RealArith':
            s = s.replace('theorem openedBaseEq', """theorem sameWeights (x : Payment.Point) (r j : ℕ) :
    V2.ZKOLD.Concrete.weights (Payment.pts x) r j =
      Concrete.weights (Payment.Pin3.pts x) r j := by
  unfold V2.ZKOLD.Concrete.weights Concrete.weights
  rfl

theorem openedBaseEq""").replace('coeffs,weightsPtsEq,mul_comm]', 'coeffs,weightsPtsEq,sameWeights,mul_comm]')
        if key == 'Priv/P14/Measure':
            s = 'import Pin3.Ranks\n' + re.sub(r'Trial.Four.failure (e0?) Packed.Eval.tests', r'V2.ZK.Pin3.failure \1',s)
            # Keep the common finite probability lemmas independent of the
            # campaign estimate. The simulation uses only this prefix.
            cut = s.index('/-- Adaptive 1-coordinate')
            body['UniformLaws'] = s[:cut] + 'end Joint\nend V2.ZK.Campaign.Seeded.Online.Wire\n'
            s = ('import UniformLaws\n' + s[s.index('noncomputable section'):s.index('/-! ### Finite uniform')] +
                 re.sub(r'(?<![.])\bselected\b','Schedule.selected',s[cut:]))
            cut = s.index('section BadBounds')
            body['Adaptivity'] = s[:cut].replace('private theorem location_lt', 'theorem location_lt') + (
                'end Joint\nend V2.ZK.Campaign.Seeded.Online.Wire\n')
            s = ('import Adaptivity\n' + s[s.index('noncomputable section'):s.index('/-- Adaptive 1-coordinate')] + s[cut:])
        if key == 'Priv/P14/Causal':
            s = s.replace('exact hshape.2.symm','exact hshape.2')
            s = s.replace('rw [Payment.maskValue]', 'rw [Payment.maskValue, show V2.ZKOLD.Concrete.maskIndex = Concrete.maskIndex from rfl]')
            s = s.replace('unfold Payment.Pin3.rows','unfold Payment.Pin3.rows\n    simp only [Payment.Pin3.maskAt]')
            s = s.replace('unfold Payment.Pin3.sums','simp only [Payment.Pin3.sums, Payment.Pin3.maskAt]')
        body[key] = s
    for key in ['OracleTape','Shared','Seeds','LazyCampaign','Counter','Reorder','Privacy','RunningPrivacy','Aborts']:
        body[key] = dimensions(key,(root/'multirho'/(key+'.lean')).read_text())
    view = (root/'multirho/CampaignView.lean').read_text()
    body['CampaignView'] = (dimensions('CampaignView', view).replace('16500', '16492')
        .replace('import Helper', 'import Aborts')
        .replace('wRustWitness', 'wWitness').replace('wRustRealWitnesses', 'wRealWitnesses'))
    body['Privacy'] = 'import Priv.P14.Owner\n' + body['Privacy']
    body['Privacy'] = body['Privacy'].replace(
        'campaignPrivacy_rustSkipOnPole e family w t q k p budget masked',
        'campaignPrivacy e family w _ t q k p budget (realWitnesses_rustSkipOnPole e family w masked)')
    lazy = (root/'prover-refine3/LazyCoinsAndSetup.lean').read_text()
    body['LazyCoinsAndSetup'] = (lazy[lazy.index('import Priv.P11.Slots'):lazy.index('/-! ## A3')]
        .replace('open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.ProverRefine2','open V2.Sound')
        + lazy[lazy.index('/-- Attempt index owning'):lazy.index('/-- **Interactive-game')]
        + '#print axioms fill_and_finish_indep_after_stop\nend\nend V2.ProverRefine3\n')
    tape = (root/'prover-refine3/TraceNoiseFull.lean').read_text()
    body['TraceNoiseFull'] = ('import Priv.P9.Expanders\nnoncomputable section\nnamespace V2.ProverRefine3\n'
        'open V2.Sound V2.ZK.Hybrid.Lazy.PrivateDraws\nopen scoped Classical V2.Sound.Concrete\n'
        'abbrev RDigest := V2.Sound.RO.Digest\n' +
        tape[tape.index('def first8Digest'):tape.index('private theorem uniform_tail_map')] +
        'end V2.ProverRefine3\n')
    free = read('Priv/P15/FreeDisjoint')
    free = free[:free.index('private def activeIdx')]
    free = free.replace('import P6.Active','import priv3.Payment').replace('133 copy','138 copy')
    free = free.replace('  unfold Payment.payment\n', '''  unfold Payment.Pin3.payment
  split
  · subst r
    simp only [hcell 1017 0 (by decide) (by decide) (by decide),
      hcell 1017 1 (by decide) (by decide) (by decide)]
  unfold Payment.payment
''')
    free = free.replace('    Payment.payment s r (Payment.cell', '    Payment.Pin3.payment s r (Payment.cell')
    free = pin(free).replace('  unfold Payment.Pin3.payment\n  by_cases hi24','  unfold Payment.payment\n  by_cases hi24')
    body['Priv/P15/FreeDisjoint'] = dimensions('Priv/P15/FreeDisjoint',free) + '''
#print axioms freeMap_eq_zero_of_constrained
#print axioms realTrace_lanes_indep
#print axioms realTrace_copyLane_indep
end V2.ZK.P15
'''
    pole = (root/'prover-refine2/LogUpPole.lean').read_text()
    pole = pole[:pole.index('/-! ## Zero-loss')] + pole[pole.index('/-- Explicit skip'):pole.index('/-- `campaignPrivacy` instantiated')]
    pole = pole.replace('import Priv.P15.NonVacuity\n','').replace('import ProverMerkle\n','')
    pole = re.sub(r'/--.*?-/', '', pole, flags=re.S)
    pole = pin(pole).replace('rw [hbase0]; exact v.2.2','rw [hbase0]; exact Payment.Pin3.differences v.2')
    pole = re.sub(r'^( +)unfold Payment.Pin3.(rows|cut|sums)(.*)$',r'\1unfold Payment.Pin3.\2\3\n\1simp only [Payment.Pin3.maskAt]',pole,flags=re.M)
    start = pole.index('theorem realWitnesses_rustSkipOnPole')
    header = pole[:pole.index('def rustSkipInv')]
    body['HelperRows'] = dimensions('LogUpPole',pole[:start].replace('import Priv.P14.Owner\n','')) + '''
#print axioms rustHelperOne_sum
#print axioms validPayment_of_valid_rustSkipOnPole
end V2.ProverRefine2
'''
    body['LogUpPole'] = 'import HelperRows\n' + header.replace('Priv.P14.Owner','Priv.P14.Inject') + pole[start:] + '''
#print axioms realWitnesses_rustSkipOnPole
end V2.ProverRefine2
'''
    from campaign3 import generate_campaign
    generate_campaign(body, root)
    from witness import witness
    witness(body, root)
    for key in list(body):
        body[key] = body[key].replace('ProverRefine3','Stopping3').replace('ProverRefine2','Helper3').replace('MultiRho','MultiRho3')


def pin(s):
    names = ('rows sums lanes allZero difference links enabled pattern edge edges slots copyLane '
             'pts terminalAt atSlot atPoint helperAt rowTerm helperTerm helperSum summand individual '
             'rowIdentity relation Side unique usedSide pair share term cut readRow sumPair')
    s = re.sub(r'Payment\.('+'|'.join(names.split())+r')\b',r'Payment.Pin3.\1',s)
    return re.sub(r'\bLink\b','Link3',s)
