"""Re-elaborate every descendant of PublicReads in a separate package."""
from pathlib import Path
import os
import re
from hashlib import sha256

here = Path(__file__).resolve().parent
root = Path(os.environ['MAIN']) / 'src'
out = Path('src')
prefix = 'Priv3.Priv.'
lower = (here.parent / 'coupling7/Lower7.lean').read_text()
def between(t, a, b):
    i = t.index(a)
    return t[i:t.index(b,i)]

def rename(t, words):
    return re.sub(r'\b('+'|'.join(words.split())+r')\b', r'\g<1>12', t)

def double(t, a, b, words):
    old = between(t,a,b)
    return t.replace(old,old+rename(old,words)+'\n')

def payment(t):
    # The full-span alternative is redundant, proved after importing the
    # translated trace-rank decomposition. Retain it for retry monotonicity.
    pre = """
noncomputable section
namespace V2.ZK3.StrictRank.Columns
open Sound Sound.IOP Payment ZK3.Concrete ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 450000
attribute [local irreducible] baseEntry freeMap
variable (p : Points)
""" + between(lower,'theorem every','-- The column') + between(lower,'theorem membership','theorem cleaned') + """
#print axioms membership
attribute [local irreducible] Concrete.blocks Concrete.full Honest.Trial.pointsOf
open Honest in
theorem offset12 (e : Fin RO.orderF ≃ F) (a : Trial.Pool)
    (cols : passes (Trial.pointsOf e Trial.Domain.node (Trial.remaining a)))
    (v : IOP.Witness M) (norm : normal v) :
    (Trial.model e Trial.Domain.node a).full v ∈
      LinearMap.range (Trial.model e Trial.Domain.node a).pub.trace :=
  membership _ cols v norm
end V2.ZK3.StrictRank.Columns
end

"""
    t = t.replace('noncomputable section', pre+'noncomputable section',1)
    i = t.index('theorem stopped8')
    j = t.index('    (encode :',i)
    t = t[:j] + '    (norm : Joint.normal v.val)\n' + t[j:]
    t = t.replace(between(t,'        have sub : LinearMap.range','        have eq1 :'),'''        have tr : (priv a).offset ∈ LinearMap.range (pub a).trace := by
          change (d a).full v.val ∈ LinearMap.range (d a).pub.trace
          rcases rank with full | cols
          · have sub : LinearMap.range (d a).pub.trace ≤ LinearMap.range (d a).full :=
              fun _ ⟨x,hx⟩ => ⟨(d a).free x,hx⟩
            rw [Submodule.eq_of_le_of_finrank_eq sub full]
            exact ⟨_,rfl⟩
          · exact StrictRank.Columns.offset12 e a cols v.val norm
''')
    i = t.index('theorem conditional8')
    j = t.index('end Campaign8')
    return t[:i] + rename(t[i:j],'simulate generate simulator').replace(
        '(f : Family8 a D)', '(f : Family8 a D) (norm : Joint.normal vt.val)').replace(
        'stopped8 e a.statement D (f u) vt','stopped8 e a.statement D (f u) vt norm').replace(
        '(conditional8 e render D vt f)','(conditional8 e render D vt f norm)').replace(
        '(w : ∀ i, Witness8 (input i)) (t : Strategy','(w : ∀ i, Witness8 (input i)) (norm : ∀ i, Joint.normal (w i).2.1.val) (t : Strategy').replace(
        '(w i).2.2) next','(w i).2.2 (norm i)) next') + t[j:]

def adapt(m,t):
    if m in ('P11.PublicReads','P13.Decision','P13.First','P13.Publication',
             'P14.Attempted','P14.ReplayDeep','P14.Match','P14.Hybrid','Adaptivity','LazyCoinsAndSetup'):
        t = t.replace('StrictRank.check','StrictRank.check12').replace('StrictRank.publishes','StrictRank.publishes12')
    if m == 'P11.PublicReads':
        t = 'import Guard12\n'+t
    elif m == 'P12.Report':
        t = double(t,'def generate','attribute [local irreducible] Trial.model','generate simulate')
        t = t.replace('retry μ (StrictRank.check e node)', 'retry μ (StrictRank.check12 e node)', 2)
        t = t.replace('retry μ (StrictRank.check12 e node)', 'retry μ (StrictRank.check e node)',1)
    elif m == 'P12.Campaign':
        t = double(t,'def simulator','/-- Average','simulate simulator')
    elif m == 'P12.Public':
        t = double(t,'theorem shape','#print axioms projectedPrivacy','shape simulate generate')
    elif m == 'P12.Decoder':
        t = double(t,'theorem simulatorSize','theorem projectedBound','shape simulate simulatorSize')
    elif m == 'P12.Interface':
        t = double(t,'def interact','theorem bindSame','interact simulate')
        t = double(t,'theorem consistent','#print axioms code','consistent simulator interact simulatorSize')
    elif m == 'P13.Decision':
        t = t.replace('    rw [modelEq e _ _ same a b,h]', '''    have points : Trial.pointsOf e Trial.Domain.node (Trial.remaining (challenges x)) =
        Trial.pointsOf e Trial.Domain.node (Trial.remaining (challenges y)) := by
      simp only [Trial.pointsOf,Trial.remaining,Trial.component,Trial.pairAt,a,b,same]
    unfold StrictRank.rank12
    rw [modelEq e _ _ same a b,h,points]''')
    elif m == 'P13.Publication':
        t = t.replace('comp,Trial.Four.failure e Packed.Eval.tests','comp,(StrictRank.failure12 e Trial.Domain.node μ).trans (Trial.Four.failure e Packed.Eval.tests)')
    elif m == 'P14.Attempted':
        t = payment(t)
    elif m == 'P14.Inject':
        i = t.index('theorem observable8')
        t = t[:i] + t[i:].replace('(w8 : ∀ i, Witness8 (statement (family i)))','(w8 : ∀ i, Witness8 (statement (family i))) (norm : ∀ i, Joint.normal (w8 i).2.1.val)').replace(
            '(renderPayment e) w8 (client t) start','(renderPayment e) w8 norm (client t) start')
    elif m == 'P14.Hybrid':
        t = t.replace("observable8 e family w w8' t0", "observable8 e family w w8' (fun i => (hreal i).1.1) t0")
    elif m == 'Adaptivity':
        t = t.replace('exact V2.ZK3.Pin3.failure e','exact (StrictRank.failure12 e node _).trans (V2.ZK3.Pin3.failure e)')
    elif m == 'RunningPrivacy':
        t = t.replace('(renderPayment e) v (client t) start','(renderPayment e) v (fun i => (real i).1.1) (client t) start')
    if m in ('P14.Inject','P14.Hybrid','P14.Measure','P14.Owner','Privacy','RunningPrivacy'):
        t = rename(t,'interact consistent')
    return t

done = {}
sources = []
def emit(name,t):
    p = out/(name+'.lean')
    if not p.exists() or p.read_text() != t:
        p.write_text(t)
    print(name)

def build(m):
    if m in done:
        return done[m]
    p = root / (m.replace('.','/')+'.lean')
    if not p.is_file():
        return m
    raw = p.read_text()
    text = re.sub(r'^import (\S+)',lambda h:'import '+build(h[1]),raw,flags=re.M)
    if text == raw and m != prefix+'P11.PublicReads':
        done[m] = m
    else:
        tag = m.removeprefix(prefix).removeprefix('Priv3.')
        done[m] = 'B12'+tag.replace('.','')
        sources.append(sha256(raw.encode()).hexdigest()+'  '+m.replace('.','/')+'.lean')
        emit(done[m],adapt(tag,text))
    return done[m]

emit('Guard12',(here/'Guard12.lean').read_text())
build('Priv3.RunningPrivacy')
Path('upstream.sha256').write_text('\n'.join(sources)+'\n')

# Only the logical row calculation needs to migrate from the prover package.
w = (here.parent/'coupling7/Witness7.lean').read_text()
w = 'import B12RunningPrivacy\n' + w[w.index('noncomputable section'):w.index('variable (e : Fin orderF')]
w = w.replace(' ProverRefine2 ProverRefine3','').replace(
    'open AspisV2Prover aspis_statement.pool_v1.f5w24_trace','').replace(
    'Priv3.Priv.P15.FreeDisjoint','B12P15FreeDisjoint')
w = w.replace(between(w,'def raw','def logical'),'''def isFreeCell (r c : ℕ) : Bool :=
  decide (r < 1023 ∧ c < 27 ∧ 27 - ZK3.Concrete.width (r / 16) (r % 16) ≤ c)
''')
w += '''
#print axioms validity
#print axioms normalised
end V2.Coupling.R3.Witness
'''
emit('Normal12',w)
emit('Model12',(here/'Model12.lean').read_text())
