"""Use the existing symbolic block lemmas and two certified nonzero commitments."""
import re
from layout3 import part


def witness(body, root):
    old = (root/'lean436/Priv/P15/NonVacuity.lean').read_text()
    amounts = {'187':'200','100':'93','50':'70','87':'107'}
    s = re.sub(r'(?<!\d)(187|100|50|87)(?!\d)',lambda m:amounts[m[0]],old)
    s = s.replace('V2.Referee.Sound.probeGeometry','V2.Sound.Geom.v2Geometry')
    shared = '''
open V2.ZKOLD.P15 (StateM externalM fullM partialRoundM quadFill quadNext pairNext blockState blockRowM)
open V2Model (demoSk0 demoDep0 v2FaerieSaltSpec joinInput)
'''
    pre = part(s,(5,7),(10,17)) + shared
    end = '\nend V2.ZK.P15\n'
    base = ('import model.Pin3Witness\nimport priv3.Payment\n' + pre +
            part(s,(49,100),(138,139),(147,435)) + '''
def wSk : StateM := fun c => if h : c < 10 then demoSk0 ⟨c,h⟩ else 0
''' + part(s,(438,441)) + '''
def wAbs1 : StateM := fun c =>
  if c < 10 then wPk c else if h : c < 14 then demoDep0.salt ⟨c-10,by omega⟩ else 0
def wOut1 : StateM := blockState wInit1 wAbs1 11
def wAbs2 : StateM := fun c =>
  if h : c < 6 then demoDep0.salt ⟨c+4,by omega⟩ else if c = 6 then ((200 : ℕ) : M)
  else if c = 7 then 1 else 0
def wOut2 : StateM := blockState wOut1 wAbs2 11
def wInit25 := V2.Redirect.initial25
def wAbs25 := V2.Redirect.first (joinInput demoSk0 demoDep0.salt)
def wOut25 : StateM := blockState wInit25 wAbs25 11
def wAbs26 := V2.Redirect.second (joinInput demoSk0 demoDep0.salt)
def wOut26 : StateM := blockState wOut25 wAbs26 11
def changeSalt := v2FaerieSaltSpec.changeSalt demoSk0 demoDep0.salt
def wAbs30 : StateM := fun c =>
  if c < 10 then wPk c else if h : c < 14 then changeSalt ⟨c-10,by omega⟩ else 0
def wOut30 : StateM := blockState wInit1 wAbs30 11
def wAbs31 : StateM := fun c =>
  if h : c < 6 then changeSalt ⟨c+4,by omega⟩ else if c = 6 then ((70 : ℕ) : M)
  else if c = 7 then 1 else 0
def wOut31 : StateM := blockState wOut30 wAbs31 11

theorem inputNZ : wOut2 9 ≠ 0 := V2Model.demoDep0_sentinel
theorem changeNZ : wOut31 9 ≠ 0 := V2Model.demoSpend0_change_sentinel
theorem saltAt (i : Fin 10) : changeSalt i = wOut26 (14+i.val) := rfl
#print axioms inputNZ
#print axioms changeNZ
''' + part(s,(460,530)) + '''
  else if r = 1017 then 0
  else 0
''' + part(s,(533,587),(594,594)) + end)
    body['WitnessBase'] = base.replace('private ','')
    pre = 'import WitnessBase\n' + pre + 'attribute [local irreducible] externalM fullM partialRoundM\n'
    cells = part(s,(598,678)).replace('↓reduceIte]\n  rfl','↓reduceIte]\n  exact V2.ZKOLD.P15.ringHom_eq_algebraMap _ _',1)
    body['Cells'] = pre + cells.replace('private ','') + end
    pre = pre.replace('import WitnessBase','import Cells')
    lanes = part(s,(679,1132)).replace('wAbs31 wDigestAbs','wAbs31 wDigestAbs V2.Redirect.first V2.Redirect.second')
    lanes = lanes.replace('wInit25, Payment.note', 'wInit25, V2.Redirect.initial25, Payment.note')
    lanes += part(s,(1133,1144)).replace('Payment.relation','Payment.Pin3.relation').replace('Payment.lanes','Payment.Pin3.lanes').replace('private theorem','theorem')
    lanes += '''
    have hz (r : ℕ) (h : r < 1024) (l : ℕ) :
        Payment.Pin3.payment wStmt r
          (Payment.cell (Payment.ordered V2.Sound.Geom.v2Geometry wTraceLog) r)
          (Payment.cell (Payment.ordered V2.Sound.Geom.v2Geometry wTraceLog) (r+1))
          (Payment.cell (Payment.ordered V2.Sound.Geom.v2Geometry wTraceLog) (r ^^^ 12)) l = 0 := by
      exact payment_zero _ _ h
    rw [hz _ hr, mul_zero]
#print axioms wTraceLog_lanes
'''
    body['Lanes'] = pre + lanes + end
    copies = part(s,(1147,1460)).replace('private theorem wTraceLog_copies','theorem wTraceLog_copies')
    copies = copies.replace('wAbs25, hj]', 'wAbs25, wSk, V2.Redirect.first, joinInput, hj, show j < 14 by omega]')
    copies = copies.replace('wAbs25, show','wAbs25, V2.Redirect.first, joinInput, show')
    copies = copies.replace('wAbs26, hj]', 'wAbs26, V2.Redirect.second, joinInput, hj, show ¬(14+j < 10) by omega, show 14+j-10 = j+4 by omega]')
    copies = re.sub(r'(simp \[wBlockAbs, .*joinInput.*\])',r'\1\n      rfl',copies)
    body['Copies'] = pre + copies + '#print axioms wTraceLog_copies\n' + end
    s = part(s,(1,2),(5,17),(588,593),(1465,1536)).replace('honestActOf','V2.Helper3.rustActOf')
    s = s.replace('validPayment_of_valid ', 'V2.Helper3.validPayment_of_valid_rustSkipOnPole ')
    body['NonVacuity'] = 'import priv3.Links\nimport LogUpPole\n' + s.replace('Priv.P14.Owner','Priv.P14.Inject') + '#print axioms wRealWitnesses\n' + end
    body['Example'] = ('import NonVacuity\n' + (root/'multirho/Example.lean').read_text()
                       .replace('wRustRealWitnesses','wRealWitnesses').replace('wRustWitness','wWitness'))
