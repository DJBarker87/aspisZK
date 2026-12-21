"""Specialise the D1 extraction templates in a separate Lean namespace."""
import argparse
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT/'d1sound'), str(ROOT)]
import port
from pin5.sentinel_v2_pin5 import build_copy_schedule_24_pin5


def get(name):
    base = ROOT
    if name.startswith(('P6.', 'P7.', 'P8.')):
        base /= 'lean436'
    if name in ('Permutation', 'Opening'):
        base /= 'redirect'
    return (base / (name.replace('.', '/') + '.lean')).read_text()


def cut(s, x, y, replacement):
    return s[:s.index(x)] + replacement + s[s.index(y, s.index(x)):]


def adapt(s):
    s = s.replace('V2Model.Bridge', 'V2Model.B3').replace('model.Bridge.', 'b3model.')
    s = s.replace('d1sound.', 'b3model.').replace('D1', 'B3')
    s = re.sub(r'\b(Link|domainWord|edge|edges|enabled|connected|coefficient|pattern|tag|constant|distinct|difference)\b',
               r'\1B3', s)
    s = re.sub(r'\(h\.2 [i1567]\)', '(h.2 0)', s)
    return s


def schedule():
    windows = [(0,24),(0,10),(1,10),(10,10),(10,4),(0,6)] + [(j,1) for j in (0,1,2,6,10,22)]
    src = build_copy_schedule_24_pin5()
    edges = []
    seen = set()
    for i, (tag, kind, level, r, u, x, t, v, y) in enumerate(src['links']):
        assert tag == 0x44000000+i and windows[x][1] == windows[y][1]
        for side, row, slot in [(0,r,u),(1,t,v)]:
            assert (side,row,slot) not in seen and slot < 2 and row not in (1018,1019)
            seen.add((side,row,slot))
        a, w = windows[x]
        b, _ = windows[y]
        edges.append(f'⟨{kind},{level},⟨{r},{u},{a},{w}⟩,⟨{t},{v},{b},{w}⟩⟩')
    assert len(edges) == 138 and len({e[1] for e in seen}) == 213
    return '  [' + ',\n   '.join(edges) + ']\n'


def base():
    s = get('d1sound.Base')
    p = get('P6.Payment')
    u = get('P7.Unpack')
    s = s[:s.index('open V2.SimSound')]
    s = s.replace('variable (s : Statement)', '''open Polynomial Finset
set_option maxRecDepth 4096
abbrev Link := Fin 138
def edges : List Edge :=
''' + schedule() + '''
theorem countB3 : edges.length = 138 := by decide
def edge (i : Link) : Edge := edges[i.val]'(by rw [countB3]; exact i.isLt)

variable (s : Statement)
''' + port.section(p,'def enabled','theorem constant') + '''
def difference (a : BaseTrace) (_ : Payment.Link) : F[X] :=
  if ∀ i, enabled s i = true → pattern a i (edge i).src = pattern a i (edge i).dst
  then 0 else 1

''' + port.section(u,'theorem coefficient','  simp only [difference').replace('difference s a i','difference s a 0') + '''
  unfold difference at h
  split at h
  · rename_i ok
    rw [← coefficient a i _ k hs,← coefficient a i _ k hd,ok i on]
  · exact (one_ne_zero h).elim

def occB3 (z : State) (i : ℕ) : F :=
  if i = 0 then z 0 * (z 0 - 1) else if i = 1 then z 1 * (1 - z 0) else 0

def suffixB3 (b : ℕ) (o : M) (i : ℕ) : M :=
  if i = 23 then (if b = 4 ∨ b = 33 then 0x41531006 else 0x41531005)
  else if i = 22 then o else 0

def outputBit (s : Statement) (b : ℕ) : M :=
  if b = 33 ∧ s.transfer = true then 1 else 0
''')
    s = s.replace('if 10 ≤ i ∧ i < 20 then 0 else z i - (if i = 23 then 0x41531005 else 0)',
        '''if (10 ≤ i ∧ i < 20 ∧ ¬(b = 33 ∧ s.transfer = false)) ∨ (b = 4 ∧ i = 22)
    then 0 else z i - algebraMap M F (suffixB3 b (outputBit s b) i)''')
    s = s.replace('r = 1017 ∨ r = 1018 then occupancy s r','r = 1017 then occB3')
    return adapt(s + '''
attribute [irreducible] difference

#print axioms connected
end V2.Sound.IOP.Payment
''').replace('Payment.LinkB3','Link')


def values():
    s = port.base_proofs(get)
    s = cut(s, '  have occ (j)', '  have pat (j)', '''  have occ (j) : Degree 20 (fun t => occB3 (z t) j) := by
    unfold occB3
    exact branch _ ((a 0).mul ((a 0).sub (const 1)))
      (branch _ ((a 1).mul ((const 1).sub (a 0))) (const 0))
''')
    return adapt(s)



def bridge(key):
    s = adapt(port.bridge(key, get('model.Bridge.'+key)))
    return re.sub(r'\b(61|62|63) \+ 3 \*', lambda m: str(int(m[1])-1)+' + 3 *', s)


def cells():
    s = bridge('Cells').replace('occupancy s r', 'occB3').replace('unfold occupancy; dsimp only', 'unfold occB3')
    s = cut(s, '  · exact small.sub_mem (small.mul_mem (hc _)', 'theorem initial_low', '''  · exact small.mul_mem (hc _) (small.sub_mem small.one_mem (hc _))
  · exact small.zero_mem

''')
    s = cut(s, '    by_cases h1020', '  · simp only [hn, ↓reduceIte]\n    by_cases hAct', '''    split
    · exact small.zero_mem
    · exact small.sub_mem (hc _) (alg_mem_small _)
''')
    s = s.replace('16 * b = 1017 ∨ 16 * b = 1018','16 * b = 1017')
    return s.replace('occupancy_low {s : Statement}', 'occupancy_low')


def capacity():
    s = bridge('Capacity').replace('B3AirRelation s D a', 'Valid (baseB3 s D) a')
    s = s.replace('h.1', 'h')
    fields = ('changeCarry', 'recipientCarry', 'changeHead', 'changeTail',
              'recipientHead', 'recipientTail')
    for i, field in enumerate(fields):
        e = '(on rfl)' if i == 1 else 'ht' if i > 3 else 'rfl'
        pat = r'h\.2\.'+field + (' '+re.escape(e) if e != 'rfl' else '') + r' ⟨(.*?),([^⟩]+)⟩'
        s = re.sub(pat, lambda m: f'connectedM D a h {132+i} {e} ({m[1]}) ({m[2]}) ({m[2]})', s)
    s = s.replace('(i.val-4) (by omega) (by omega)', '(i.val-4) (show i.val-4 < 6 by omega) (show i.val-4 < 6 by omega)')
    for j in (135,137):
        s = s.replace(f'exact (connectedM D a h {j}', f'rw [← Nat.zero_add (i.val-4)]; exact (connectedM D a h {j}')
    for j in (132,133):
        s = s.replace(f'exact connectedM D a h {j}', f'rw [← Nat.zero_add i]; exact connectedM D a h {j}')
    return s



def blocks():
    s = bridge('Blocks')
    s = s.replace('theorem node_block_spec', '''def compress (b : ℕ) (o : M) (left right : Digest24) : Digest24 :=
  let z : StateM := fun i =>
    if hi : i < 10 then left ⟨i,hi⟩
    else if hj : i < 20 then right ⟨i-10,by omega⟩
    else suffixB3 b o i
  fun k => blockState z (fun _ => 0) 11 k.val

def occ (s : Statement) (a : Witness M) (b : ℕ) : M :=
  if b = 4 then cellM a 64 22 else outputBit s b

theorem node_block_spec''')
    s = s.replace('modelPoseidon24Ops.nodeCompress','compress b (occ s a b)')
    s = s.replace('else if i = 23 then 0x41531005 else 0','else suffixB3 b (occ s a b) i')
    s = cut(s, '    · simp only [show ¬ (10 ≤ i', '      rw [cell_ordered_eq_lift]', '''    · simp only [show ¬ (10 ≤ i ∧ i < 20 ∧ ¬ (b = 33 ∧ s.transfer = false)) by omega,
        and_false, false_or, ↓reduceIte, suffixB3,
        show i ≠ 22 by omega, show i ≠ 23 by omega, map_zero, sub_zero] at hInit
''')
    s = s[:s.index('      · simp only [show ¬ (10 ≤ i')] + '''      · simp only [show ¬i < 14 by omega, h10, h20, ↓reduceIte, ↓reduceDIte]
        by_cases free : b = 4 ∧ i = 22
        · obtain ⟨rfl,rfl⟩ := free
          rfl
        simp only [show ¬ (10 ≤ i ∧ i < 20 ∧ ¬ (b = 33 ∧ s.transfer = false)) by omega,
          free, false_or, ↓reduceIte, cell_ordered_eq_lift] at hInit
        have eq : cellM a (16*b) i = suffixB3 b (outputBit s b) i :=
          liftM24_injective (sub_eq_zero.mp hInit)
        rw [eq]
        unfold suffixB3 occ
        by_cases h22 : i = 22
        · have ne : b ≠ 4 := fun e => free ⟨e,h22⟩
          simp only [ne, ↓reduceIte]
        · simp only [h22, ↓reduceIte]
  · simp only [x,z,hi,show ¬i < 14 by omega,show ¬i < 10 by omega,show ¬i < 20 by omega,
      suffixB3,show i ≠ 23 by omega,show i ≠ 22 by omega,↓reduceIte,↓reduceDIte]

#print axioms node_block_spec
end V2Model.B3
'''
    return s



def spend():
    s = bridge('Spend')
    u = get('funds.UtxoConservation24')
    defs = port.section(u,'structure PairLeaf24','  /-- Occupancy constraint') + '\n'
    defs += port.section(u, 'def PairLeaf24.selectedCommitment','  /-- 24-level Merkle path')
    s = cut(s, 'def vacant', 'def rowAmount', '''def readPair (a : Witness M) : PairLeaf24 :=
  ⟨rowDigest a 76 0, rowDigest a 64 10, decide (cellM a 64 22 = 1)⟩

''')
    s = cut(s, 'theorem outputSentinels','def readPair', '''
def bitWord (b : Bool) : M := if b then 1 else 0

def pairHash (o : Bool) := compress 4 (bitWord o)

def fold (o : Bool) (leaf : Digest24) :
    (d : ℕ) → (Fin d → Bool × Digest24) → Digest24
  | 0, _ => leaf
  | d+1, p =>
    let prev := fold o leaf d (fun i => p i.castSucc)
    let step := p ⟨d,by omega⟩
    merkleStep (if d = 0 then pairHash o else modelPoseidon24Ops.nodeCompress)
      prev step.1 step.2

theorem pathHash (s : Statement) (a : Witness M) (o : Bool)
    (eq : cellM a 64 22 = bitWord o) (d : ℕ) :
    compress (pathBlock d) (occ s a (pathBlock d)) =
      if d = 0 then pairHash o else modelPoseidon24Ops.nodeCompress := by
  by_cases hd : d = 0
  · subst d
    change compress 4 (cellM a 64 22) = pairHash o
    rw [eq]
    rfl
  have a4 : pathBlock d ≠ 4 := by unfold pathBlock; split <;> omega
  have a33 : pathBlock d ≠ 33 := by unfold pathBlock; split <;> omega
  rw [ite_eq_right hd]
  funext left right
  simp only [compress,occ,suffixB3,outputBit,a4,a33,false_and,false_or,↓reduceIte,ite_self]
  rfl

''' + defs + '''
  anchorEq : fold w.pair.secondOccupied (inputCommitment24 ops pub w) 24 w.path = pub.anchorRoot

def Spend (pub : PublicPayment24) (w : SpendWitness24) : Prop :=
  SpendRelation24 modelPoseidon24Ops pub w ∧
  w.changeSalt = FG.d1 false w.sk w.salt ∧
  (pub.kind = .privateTransfer → w.recipientSalt = FG.d1 true w.sk w.salt)

''')
    s = s.replace('B3AirRelation s D a', 'Valid (baseB3 s D) a')
    s = s.replace('ProfileSpendRelation (FG.profile FG.d1)', 'Spend').replace('have hValid := air.1','have hValid := air')
    s = cut(s, '  have hOcc :','  -- 3.', '''  have copyO : cellM a 64 22 = cellM a 1017 0 :=
    connectedM D a hValid 15 rfl 0 (by decide) (by decide)
  have copyS : cellM a 913 0 = cellM a 1017 1 :=
    connectedM D a hValid 16 rfl 0 (by decide) (by decide)
  have bit := payment_zero D a hValid 1017 (by decide) 0 (by decide)
  have gate := payment_zero D a hValid 1017 (by decide) 1 (by decide)
  simp [paymentB3,occB3,cell_ordered_eq_lift,← copyO,← copyS] at bit gate
  let secondOcc := decide (cellM a 64 22 = 1)
  have bitEq : cellM a 64 22 = bitWord secondOcc := by
    rcases bit with h0|h1
    · have eq : cellM a 64 22 = 0 :=
        liftM24_injective (h0.trans (map_zero liftM24Hom).symm)
      simp [bitWord,secondOcc,eq,show (0:M24) ≠ 1 by decide]; rfl
    · have eq : cellM a 64 22 = 1 :=
        liftM24_injective ((sub_eq_zero.mp h1).trans (map_one liftM24Hom).symm)
      simp [bitWord,secondOcc,eq]; rfl
''')
    s = s.replace('merklePathFold modelPoseidon24Ops.nodeCompress','fold secondOcc').replace('[merklePathFold,','[fold,')
    s = s.replace('rw [hBlockOut, hLEq, hREq]','rw [hBlockOut, hLEq, hREq, pathHash s a secondOcc bitEq]')
    s = re.sub(r'hValid (61|62|63) rfl',lambda m: 'hValid '+str(int(m[1])-1)+' rfl',s)
    s = s.replace('secondOcc\n      occupancyValid := hOccValid', 'secondOcc')
    s = cut(s,'      have h13 :=','    · -- merkleRootEq', '''      apply decide_eq_true
      apply liftM24_injective
      rw [show liftM24 1 = 1 from map_one _]
      exact (sub_eq_zero.mp (gate.resolve_left (by rw [h913,show liftM24 1 = 1 from map_one _]; exact one_ne_zero))).symm
''')
    s = cut(s, '  have pairEq :', '  have eq : readRows', '  have pairEq : readPair a = pairW := rfl\n')
    wrapper = s[s.index('theorem spendOfAir'):s.index('#print axioms outputSentinels')]
    s = s[:s.index('  obtain ⟨change,recipient')] + '''  exact ⟨(derivedSalts air).1,fun ht => (derivedSalts air).2 (trans ht)⟩

''' + wrapper + '''#print axioms pathHash
end V2Model.B3
'''
    return re.sub(r'\b(PairLeaf|SpendWitness|SpendRelation|inputCommitment|recipientCommitment|changeCommitment)24\b',
                  r'\1B3',s)



def ledger():
    u = get('model.NoDuplicateNotes')
    s = '''import d1route.Adaptive
import b3model.Pair
noncomputable section
namespace V2Model.B3
open V2.Redirect V2.Sound V2.Sound.IOP FG
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def depositOK (d : DepositNote) :=
  0 < d.value.val ∧ ValidDepositPos d.lane d.pairIdx ∧
  d.salt = v2FaerieSaltSpec.depositSalt d.lane d.pairIdx

def relation (f : Derive) (p : PublicPayment24) (w : SpendWitnessB3) :=
  SpendRelationB3 modelPoseidon24Ops p w ∧ w.changeSalt = f false w.sk w.salt ∧
    (p.kind = .privateTransfer → w.recipientSalt = f true w.sk w.salt)

''' + port.section(u,'structure SpendEntry','/-- A created note is spendable')
    s = cut(s,'/-- Validity of a','  depositsValid', '''structure LedgerValid (f : Derive) (L : CampaignLedger) : Prop where
''')
    s = s.replace('ProfileDepositValid prof','depositOK').replace('ProfileSpendRelation prof','relation f')
    s += port.section(get('fgred.Ledger'),'def spent (','#print axioms tags')
    s = s.replace(').2.2.1.symm',').2.2.symm').replace('w.2.1 hk','w.2 hk')
    s += port.section(get('fgred.Reduction'),'def repeated','/-- A nullifier claim')
    s += '''#print axioms unique
#print axioms source
#print axioms extract
end V2Model.B3
'''
    return ledger_names(s)


def ledger_names(s):
    s = re.sub(r'\b(SpendWitness|inputCommitment|changeCommitment|recipientCommitment)24\b',r'\1B3',s)
    s = re.sub(r'\b(SpendEntry|CampaignLedger|LedgerValid|createdNotes|notes|repeated|reduceSalt|lookup|extract|theft|bindingHit|consumption|Spends|History|classify|spent|source|unique|findPair|duplicate|AtOrigin|saltHit|games|extended|combinedReduction|gameCosts|Checks|Simulation|transfer|Binding|fullLoss|loss|safe|bound|fullBound|allSpends|redirect|campaign|created)\b',r'\1B3',s)
    return s.replace('LedgerValidB3 (profile f)', 'LedgerValidB3 f').replace('ProfileSpendRelation (profile f)', 'relation f')


def reductions():
    s = '''import b3model.Ledger
noncomputable section
namespace V2Model.B3
open Redirect3
''' + port.section(get('redirect3.Reduction'),'open V2.Redirect ','/-- The extraction interface') + '''
variable (R : Recovery g)
open V2.Funds.UtxoConservation24
def backed (f : Derive) (x : Keys h) (L : CampaignLedger) (a : Note h) :=
  ∃ c ∈ notes L, c.origin = a.origin ∧ c.salt = a.path.salt f x ∧ c.owner = owner (x a.key)

''' + port.section(get('redirect3.Reduction'),'structure History','theorem scanSize')
    s = s.replace('b.backed f z.1 (ledger z)', 'backed f z.1 (ledger z) b')
    s += 'variable (H : History g R)\n' if 'variable (H : History' not in s else ''
    s += port.section(get('redirect3.Consumption'),'theorem created','/-- Primitive-call log')
    s += '''#print axioms classify
#print axioms consumption
end V2Model.B3
'''
    return ledger_names(s)



def union():
    c = get('redirect3.Campaign')
    s = '''import b3model.Reductions
import b3model.Bounds
noncomputable section
namespace V2Model.B3
open Redirect3
''' + port.section(c,'open V2.Redirect ', 'def liftEvent')
    s += port.section(c,'def safe','def inRange') + port.section(c,'/-- Both collision','variable {S O')
    s = s.replace('(H : History g R) (law', '(H : History g R) (E : Spends g R) (law')
    s += port.section(get('redirect3.Consumption'),'def fullLoss','#print axioms created')
    s += 'variable {curve : ℕ → ℚ}\n' + port.section(get('redirect3.Bound'),'structure Binding','variable {S O')
    s = s.replace('Live.overhead n r','error n Q').replace('Work.error','error')
    s = cut(s, '  rw [avg_add,avg_const,Work.exactError','theorem reduce (', '''  rw [avg_add,avg_const,add_comm]

''')
    s += '''#print axioms transfer
#print axioms redirect
#print axioms allSpends
end V2Model.B3
'''
    return ledger_names(s).replace('theorem reduce (','theorem reduceB3 (').replace('(reduce g','(reduceB3 g')



def cover():
    s = get('redirect3.D1')
    s = 'import b3model.Privacy\n' + port.section(s,'noncomputable section','end D1')
    s = s.replace('namespace V2Model.Redirect3','namespace V2Model.B3\nopen Redirect3')
    s = s.replace('namespace D1','').replace('LedgerValid (profile d1)','LedgerValid d1')
    return ledger_names(s) + 'end V2Model.B3\n'


ORDER = """Base Values Opening Cells Blocks Notes Capacity Spend Pair Ledger Reductions
Bounds Union Privacy Cover Adaptive Example Instance Bridge Figures Paths Recovery
Pool Coupling Model Settlement""".split()


def sources():
    generated = dict(Base=base(), Values=values(), Opening=adapt(port.opening(get)),
                     Cells=cells(), Blocks=blocks(), Notes=bridge('Notes'), Capacity=capacity(),
                     Spend=spend(), Ledger=ledger(), Reductions=reductions(),
                     Union=union(), Cover=cover())
    for path in HERE.glob('*.lean'):
        assert path.stem not in generated
        generated[path.stem] = path.read_text()
    assert set(ORDER) == set(generated)
    for name in ORDER:
        src = generated[name]
        for dep in re.findall(r'^import b3model[.](\w+)', src, re.M):
            assert ORDER.index(dep) < ORDER.index(name)
        yield name, src


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('out', type=Path)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for name, src in sources():
        path = args.out / (name + '.lean')
        if not args.check:
            args.out.mkdir(parents=True, exist_ok=True)
            path.write_text(src)
        if path.read_text() != src:
            raise ValueError(name)
