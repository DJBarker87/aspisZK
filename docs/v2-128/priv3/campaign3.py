"""Replay the simulator and reductions for the new tape, retaining ordered acceptance."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from layout3 import part


def live(text):
    text = text.replace('V2.SimSound','V2.SimSound3')
    text = re.sub(r'V2.Campaign.Pin3\.(?!accepts\b|transport\b)', 'V2Model.Live.',text)
    text = text.replace('V2.Campaign.seen','V2Model.Live.seen')
    text = re.sub(r'(\(w (?:x )?j\).2.1.property)',r'(Payment.Pin3.extractTrace \1).1', text)
    return text


def generate_campaign(body, root):
    def read(f):
        return (root/(f+'.lean')).read_text()
    for name in ['Binding','SimCore','SimOracle','SimTape','SimSound']:
        key = 'Priv/P16/'+name
        s = read('lean436/'+key)
        if name == 'SimSound':
            s = part(s,(1,600),(2110,2112)) + 'end V2.SimSound\n'
        if name == 'SimCore':
            s = s.replace('import Priv.P14.Measure','import UniformLaws')
            s = s.replace('simp at hlen; omega,','simp at hlen <;> omega,')
        if name in ('SimCore','SimOracle'):
            s = re.sub(r'(?<![.])\bselected\b','Schedule.selected',s)
        body[key] = s.replace('V2.SimSound','V2.SimSound3')
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([sys.executable, '-B', str(root/'campaign/transfer.py'), '--pin3'],
                       cwd=tmp, check=True)
        s = (Path(tmp)/'Transfer3.lean').read_text()
    s = s[:s.index('def acceptedAt')] + s[s.index('section Transfer'):]
    s = s.replace('import model.Bridge.Book', 'import Transfer3')
    body['Transfer'] = (s.replace('V2.SimSound','V2.SimSound3')
        .replace('V2.Campaign.Pin3','V2.Campaign.Pin3.Live')
        .replace('open V2.SimSound3','open V2.SimSound (slice_header_publicBytes parseProof_copy0_input)\nopen V2.SimSound3'))
    sim = read('campaign/Simulation')
    bridge = read('model/Bridge/Simulation')
    s = ('import Transfer\nimport model.Bridge.Batch\nimport Campaign\nnoncomputable section\n'
         'namespace V2Model.Live\n'
         'open V2.Campaign (View mass splitMass Offer oracleCost separated clean_separated)\n'
         'open V2.Campaign.Pin3 (accepts recovered covered recoverBatch missing_le)\n' +
         part(sim,(7,30),(32,32)) + part(read('campaign/Campaign'),(26,27)) +
         sim[sim.index('variable {I V'):sim.index('def batchOK')] +
         part(bridge,(31,151)) + 'end V2Model.Live\n')
    body['Simulation'] = live(s).replace('unfold mass','unfold V2.Campaign.mass').replace(
        'rw [yes_map_bool_eq_chance', 'rw [show V2.ZKOLD.yes = V2.ZK.yes by rfl, yes_map_bool_eq_chance').replace('exact acceptedAt_transfer','exact V2.Campaign.Pin3.Live.acceptedAt_transfer')
    d = read('redirect2/Disclosure')
    s = ('import Simulation\nimport model.Hypotheses\nnoncomputable section\nnamespace V2Model.Live\n'
         'open V2.Redirect2\n' + part(d,(5,14)) + 'section\n' +
         part(read('redirect/RedirectReduction'),(18,20),(25,32)) +
         'end\n' + part(d,(18,82)) + 'end V2Model.Live\n')
    body['Disclosure'] = live(s)
    hyp = read('model/Hypotheses')
    s = ('import Disclosure\nimport RunningPrivacy\nimport Priv.P14.Owner\nimport Pin3.Campaign\n'
         'noncomputable section\nnamespace V2Model.Live\n' +
         part(hyp,(48,62)) + part(sim,(107,109)) + part(hyp,(329,342),(648,669),(719,1014),(1019,1023),
              (1043,1045),(1064,1080),(1112,1138)) + '''
theorem samplingLoss : samplingLossOfFree 8246 = Strict.loss := by
  rw [Strict.floorValue]
  unfold samplingLossOfFree
  norm_num

theorem pin3PrivacyBound_eq (n q k p : ℕ) :
    pin3PrivacyBound n q k p = Joint.campaignBound n q k p := by
  unfold pin3PrivacyBound privacyBoundOfFree pin3RetryGeom Joint.campaignBound Joint.badBound
  rw [samplingLoss, show internalOfFree 8246 = internal by rfl]
  rw [show V2.ZKOLD.Hybrid.Lazy.Secret.cost = Secret.cost from rfl,
      show V2.ZKOLD.Campaign.Seeded.Strict.limit = Strict.limit from rfl,
      show V2.ZKOLD.Honest.Trial.Four.cost = Trial.Four.cost from rfl]
  dsimp only
  ring

#print axioms pin3PrivacyBound_eq
end V2Model.Live
''')
    prefix = 'noncomputable section\nnamespace V2Model.Live\n' + part(hyp,(48,62))
    body['Reductions'] = live('import Disclosure\n' +
        prefix.replace('open V2.ProverRefine2 V2.MultiRho','') +
        s[s.index('def extractedWitnessOfTape'):s.index('def modelBound')] +
        'end V2Model.Live\n')
    body['Premises'] = live('import Reductions\n' + s[:s.index('def extractedWitnessOfTape')] +
                            s[s.index('def modelBound'):])
    s = read('model/Bridge/Ledger').replace('import model.Hypotheses','import Reductions').replace('open V2.ProverRefine2 V2.MultiRho','')
    s = s.replace('V2Model.Bridge','V2Model.Live').replace('open V2.Redirect ',
        'open V2Model.Bridge (extractEntry entry_valid entry_nullifier entry_change entry_recipient)\nopen V2.Redirect ')
    s = s[:s.index('  /-- Honest payments use')] + s[s.index('  honestLink :'):]
    at = s.index('/-- Campaign spend entries')
    s = s[:at] + '''theorem Setting.honestExtra {I V : Type} {h m n Q k : ℕ}
    {d : Schedule h m} {build : Public h m → Plan I V n Q k}
    (S : Setting d build) (x : Keys h) (j : I) :
    Pin3TraceExtra ((build (publish d x)).family j).data.toStatement (S.honestData x j).2.1.val :=
  (Payment.Pin3.extractTrace (S.honestData x j).2.1.property).2

''' + s[at:]
    body['Ledger'] = live(s).replace('V2.Campaign.Pin3.transport','V2Model.Live.transport')
    top = read('model/V2Model')
    s = ('import Ledger\nimport Premises\nnoncomputable section\nnamespace V2Model.Live\n' +
         part(top,(55,63),(65,71),(76,76),(82,94),(127,134),(138,156),(190,201),(282,293),(871,1250)) +
         'end V2Model.Live\n')
    s = s.replace('private theorem secure_of_close','theorem secure_of_close')
    s = re.sub(r'    -- \(c\).*?8250 pin2RetryGeom n Q 0 0\) ∧\n      pin3PrivacyBound.*?∧',
               '    Close μ_real μ_sim (pin3PrivacyBound n Q 0 0) ∧',s, flags=re.S)
    s = s.replace('    refine ⟨?_, pin3PrivacyBound_le_pin2 n Q 0 0⟩\n    rw [privacyBoundOfFree_pin2_eq]',
                  '    rw [pin3PrivacyBound_eq]')
    closed = read('model/Bridge/NonVacuity')
    closed = closed.replace('import model.NonVacuity','import priv3.Secure\nimport Example\nimport model.NonVacuity')
    closed = closed.replace('V2Model.Bridge','V2Model.Live').replace('open V2.Redirect ', 'open V2Model.Bridge (fixtureRows fixture_valid)\nopen V2.Redirect ')
    closed = closed.replace('  honestExtra _ i := i.elim\n','').replace('demoProductLaw','V2.MultiRho.productLaw')
    closed = closed.replace('V2Model.secure_bridge_pin2','V2Model.secure').replace('V2.Campaign.sim ', 'V2Model.Live.sim ')
    closed = closed.replace('V2.ZK.yes','V2.ZKOLD.yes').replace('V2.ZK.uniformOfFintype','V2.ZKOLD.uniformOfFintype')
    body['Closed'] = live(closed)
    body['Core'] = live(s).replace('V2.Campaign.mass yes','V2.Campaign.mass V2.ZKOLD.yes')
