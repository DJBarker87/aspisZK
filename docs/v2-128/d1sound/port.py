"""D1 specialisations of the Bridge and running privacy modules."""
import re
from pathlib import Path
from layout import links
HERE=Path(__file__).parent

def names(text,words):
    return re.sub(r'\b('+'|'.join(words.split())+r')\b',r'\1D1',text)

def section(text,start,end):
    i=text.index(start)
    return text[i:text.index(end,i)]

def base_proofs(get):
    s=get('P7.Values')
    vals='import d1sound.Base\nattribute [local irreducible] V2.Sound.IOP.Payment.allZeroD1\n'+section(s,'noncomputable section','def low')+section(s,'variable (D :','theorem smallCells')+section(s,'theorem packed','#print axioms')
    vals+=get('P7.Spend').split('local notation "v" => cell (ordered D a)')[1]
    vals=vals.replace('local notation "t" => ordered D a','variable {s : Statement}').replace('cell t\n','cell (ordered D a)\n')
    vals=names(vals,'payment lanes packed extract valueAt equations linksAt payout spend').replace('relation','baseD1')
    old_links_at = '''  have e (i : Link) (on : enabled s i = true) (hs : 0 < (edge i).src.width)
      (hd : 0 < (edge i).dst.width) := connected s (ordered D a) i (h.2 i) on 0 hs hd
  exact ⟨e 8 rfl (by decide) (by decide),fun t => e 9 t (by decide) (by decide),
    e 10 rfl (by decide) (by decide),e 11 rfl (by decide) (by decide),
    e 12 rfl (by decide) (by decide),e 13 rfl (by decide) (by decide),e 14 rfl (by decide) (by decide)⟩'''
    new_links_at = '''  have e (i : LinkD1) (ed : Edge) (he : edgeD1 i = ed)
      (on : enabledD1 s i = true)
      (hs : 0 < ed.src.width) (hd : 0 < ed.dst.width) :
      v ed.src.r (ed.src.start + 0) = v ed.dst.r (ed.dst.start + 0) := by
    have c := connectedD1 s (ordered D a) i (h.2 0) on 0 (by rwa [he]) (by rwa [he])
    rwa [he] at c
  have h8 : edgeD1 8 = ⟨0,0,⟨44,1,6,1⟩,⟨1008,0,10,1⟩⟩ := by
    simp only [edgeD1, edgesD1]; rfl
  have h9 : edgeD1 9 = ⟨1,0,⟨460,0,6,1⟩,⟨1010,0,10,1⟩⟩ := by
    simp only [edgeD1, edgesD1]; rfl
  have h10 : edgeD1 10 = ⟨0,0,⟨508,0,6,1⟩,⟨1012,0,10,1⟩⟩ := by
    simp only [edgeD1, edgesD1]; rfl
  have h11 : edgeD1 11 = ⟨0,0,⟨1008,0,10,1⟩,⟨1014,0,0,1⟩⟩ := by
    simp only [edgeD1, edgesD1]; rfl
  have h12 : edgeD1 12 = ⟨0,0,⟨1010,0,10,1⟩,⟨1014,1,1,1⟩⟩ := by
    simp only [edgeD1, edgesD1]; rfl
  have h13 : edgeD1 13 = ⟨0,0,⟨1012,0,10,1⟩,⟨1015,0,1,1⟩⟩ := by
    simp only [edgeD1, edgesD1]; rfl
  have h14 : edgeD1 14 = ⟨0,0,⟨1014,0,2,1⟩,⟨1015,1,0,1⟩⟩ := by
    simp only [edgeD1, edgesD1]; rfl
  exact ⟨e 8 _ h8 (by unfold enabledD1; rw [h8]; rfl) (by decide) (by decide),
    fun t => e 9 _ h9 (by unfold enabledD1; rw [h9]; exact t) (by decide) (by decide),
    e 10 _ h10 (by unfold enabledD1; rw [h10]; rfl) (by decide) (by decide),
    e 11 _ h11 (by unfold enabledD1; rw [h11]; rfl) (by decide) (by decide),
    e 12 _ h12 (by unfold enabledD1; rw [h12]; rfl) (by decide) (by decide),
    e 13 _ h13 (by unfold enabledD1; rw [h13]; rfl) (by decide) (by decide),
    e 14 _ h14 (by unfold enabledD1; rw [h14]; rfl) (by decide) (by decide)⟩'''
    assert old_links_at in vals
    vals = vals.replace(old_links_at, new_links_at)
    d=get('P8.PaymentDegree')
    d=section(d,'noncomputable section','theorem branch')+d[d.index('theorem paymentD'):]
    d=names(d,'paymentD payment initial').replace('branch _ (aa _) (branch _ (pat','branch _ ((aa _).sub (const _)) (branch _ (pat')
    d=d.replace('  have init (j) : Degree 20 (fun t => initialD1 s (r/16) (z t) j) := by\n    unfold initialD1\n    exact branch _ (branch _ (const 0) ((aa j).sub (const _)))\n      (branch _ ((aa j).sub (const _)) (const 0))',
                '  have occB3 (j) : Degree 20 (fun t => occupancyB3 (z t) j) := by\n    unfold occupancyB3\n    exact branch _ ((a 0).mul ((a 0).sub (const 1)))\n      (branch _ ((a 1).mul ((const 1).sub (a 0))) (const 0))\n  have init (j) : Degree 20 (fun t => initialD1 s (r/16) (z t) j) := by\n    unfold initialD1\n    repeat first | apply branch | apply sub | exact aa _ | exact const _')
    d=d.replace('· exact branch _ (occ _) (branch _ (init _) (const 0))',
                '· exact branch _ (occB3 _) (branch _ (init _) (const 0))')
    return vals+'\n'+d

def opening(get):
    p=get('Permutation')
    q=get('Opening')
    s='import d1sound.Values\n'+p[p.index('noncomputable section'):]
    s=s[:s.index('theorem unpackSame')]+s[s.index('variable {s : Statement}'):]
    s=re.sub(r'^#print axioms unpackSame\n','',s,flags=re.M)
    s+=section(q,'noncomputable section','/-- A nullifier')+section(q,'variable {s :','theorem word_eq')+q[q.index('theorem key_words'):]
    s=s.replace('    simp\n  have z := Payment.unpack','    simp [domainWord]\n  have z := Payment.unpack')
    s=s.replace('import d1sound.Values\n',
                'import d1sound.Values\nattribute [local irreducible] V2.Sound.IOP.Payment.allZeroD1\n')
    op_helpers = '''private theorem edgeD1_1 : Payment.edgeD1 1 = ⟨0,0,⟨411,0,0,24⟩,⟨416,0,0,24⟩⟩ := by
  simp only [Payment.edgeD1, Payment.edgesD1]; rfl
private theorem edgeD1_5 : Payment.edgeD1 5 = ⟨0,0,⟨12,0,0,10⟩,⟨412,0,0,10⟩⟩ := by
  simp only [Payment.edgeD1, Payment.edgesD1]; rfl
private theorem edgeD1_6 : Payment.edgeD1 6 = ⟨0,0,⟨28,0,10,4⟩,⟨412,1,10,4⟩⟩ := by
  simp only [Payment.edgeD1, Payment.edgesD1]; rfl
private theorem edgeD1_7 : Payment.edgeD1 7 = ⟨0,0,⟨44,0,0,6⟩,⟨428,0,0,6⟩⟩ := by
  simp only [Payment.edgeD1, Payment.edgesD1]; rfl
private theorem conn_edgeD1 {s : Payment.Statement} {D : Geometry M F G} {a : Witness M}
    (h : Valid (Payment.baseD1 s D) a) (i : Payment.LinkD1) (ed : Edge)
    (he : Payment.edgeD1 i = ed) (on : Payment.enabledD1 s i = true)
    (k : ℕ) (hs : k < ed.src.width) (hd : k < ed.dst.width) :
    cell (ordered D a) ed.src.r (ed.src.start + k) =
    cell (ordered D a) ed.dst.r (ed.dst.start + k) := by
  have c := Payment.connectedD1 s (ordered D a) i (h.2 0) on k (by rwa [he]) (by rwa [he])
  rwa [he] at c
'''
    s=s.replace('theorem key_words', op_helpers + 'theorem key_words')
    s=s.replace('connected s (ordered D a) 5 (h.2 5) rfl i.val i.isLt i.isLt',
                'conn_edgeD1 h 5 _ edgeD1_5 (by unfold Payment.enabledD1; rw [edgeD1_5]; rfl) i.val i.isLt i.isLt')
    s=s.replace('connected s (ordered D a) 6 (h.2 6) rfl i.val lt lt',
                'conn_edgeD1 h 6 _ edgeD1_6 (by unfold Payment.enabledD1; rw [edgeD1_6]; rfl) i.val lt lt')
    s=s.replace('connected s (ordered D a) 7 (h.2 7) rfl _ hi hi',
                'conn_edgeD1 h 7 _ edgeD1_7 (by unfold Payment.enabledD1; rw [edgeD1_7]; rfl) _ hi hi')
    s=s.replace('connected s (ordered D a) 1 (h.2 1) rfl c hc hc',
                'conn_edgeD1 h 1 _ edgeD1_1 (by unfold Payment.enabledD1; rw [edgeD1_1]; rfl) c hc hc')
    return names(s,'block lanes packed payment initial key_words salt_words opened').replace('relation','baseD1')

def extract(get):
    s=get('model.Bridge.Extract')
    s=s[:s.index('  obtain ⟨a,b⟩')]+'''  refine ⟨prior h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have e := linked h 132 rfl k.val k.isLt k.isLt
    change algebraMap M F (traceCellM w 427 (0+k.val)) = algebraMap M F (traceCellM w 464 (0+k.val)) at e
    apply (algebraMap M F).injective
    simpa only [Nat.zero_add] using e
  · intro ht k
    have e := linked h 133 (show s.transfer = true from ht) k.val k.isLt k.isLt
    change algebraMap M F (traceCellM w 427 (0+k.val)) = algebraMap M F (traceCellM w 512 (0+k.val)) at e
    apply (algebraMap M F).injective
    simpa only [Nat.zero_add] using e
  · intro k
    have e := linked h 134 rfl k.val k.isLt k.isLt
    change algebraMap M F (traceCellM w 475 (10+k.val)) = algebraMap M F (traceCellM w 492 (10+k.val)) at e
    exact (algebraMap M F).injective e
  · intro k
    have e := linked h 135 rfl k.val k.isLt k.isLt
    change algebraMap M F (traceCellM w 475 (0+k.val)) = algebraMap M F (traceCellM w 508 (0+k.val)) at e
    apply (algebraMap M F).injective
    simpa only [Nat.zero_add] using e
  · intro ht k
    have e := linked h 136 (show s.transfer = true from ht) k.val k.isLt k.isLt
    change algebraMap M F (traceCellM w 523 (10+k.val)) = algebraMap M F (traceCellM w 444 (10+k.val)) at e
    exact (algebraMap M F).injective e
  · intro ht k
    have e := linked h 137 (show s.transfer = true from ht) k.val k.isLt k.isLt
    change algebraMap M F (traceCellM w 523 (0+k.val)) = algebraMap M F (traceCellM w 460 (0+k.val)) at e
    apply (algebraMap M F).injective
    simpa only [Nat.zero_add] using e
  · have e := linked h 15 rfl 0 (by decide) (by decide)
    change algebraMap M F (traceCellM w 64 (22+0)) = algebraMap M F (traceCellM w 1017 (0+0)) at e
    apply (algebraMap M F).injective
    simpa only [Nat.add_zero] using e
  · have e := linked h 16 rfl 0 (by decide) (by decide)
    change algebraMap M F (traceCellM w 913 (0+0)) = algebraMap M F (traceCellM w 1017 (1+0)) at e
    apply (algebraMap M F).injective
    simpa only [Nat.add_zero] using e
  · exact occBool_of_valid h
  · exact occImplies_of_valid h
'''
    return s+'#print axioms extractTrace\nend V2.Sound.IOP.Payment.Pin3\n'

def bridge(key,s):
    if key in ('Air','LogUp'): s=s.replace('139','138')
    if key=='Air':
        s=s.replace('import model.SpendRelation','import d1sound.Values')
        s=s[:s.index('def edges :')]+'def edges : List Edge :=\n'+links()+s[s.index('\n\ntheorem length_edges'):]
        s=s.replace('theorem length_edges : edges.length = 138 := by\n  rw [edges, List.length_append, Payment.length_edges]\n  rfl',
                    'theorem length_edges : edges.length = 138 := by decide +kernel')
        s=s[:s.index('def offset')]+s[s.index('variable (s : Statement)'):]
        s=s.replace(' + offset i e k','').replace('Payment.payment ','Payment.paymentD1 ')
        s=s.replace('V2.ZK.Concrete.inactive j && !(r == 427 || r == 444 || r == 492 || r == 1019)',
                    '(V2.ZK.Concrete.inactive j || r == 1018 || r == 1019) && !(r == 427 || r == 444 || r == 464 || r == 475 || r == 492 || r == 512 || r == 523)')
        s=s.replace('def payment (r : ℕ) (z y x : State) (k : ℕ) : F :=\n  if r = 1019 then sentinel z k else Payment.paymentD1 s r z y x k',
                    'def payment (r : ℕ) (z y x : State) (k : ℕ) : F :=\n  Payment.paymentD1 s r z y x k')
    if key=='Schedule':
        dims={119:118,118:117,2856:2832,516:512,279:277,278:276,237:235}
        s=re.sub(r'\b\d+\b',lambda a:str(dims.get(int(a[0]),a[0])),s)
        s=s.replace('21 + 2*j.val','20 + 2*j.val').replace('21+2*j.val','20+2*j.val').replace('21 + 2*k.val','20 + 2*k.val')
        s+='\n'
        s=s.replace('#print axioms trial','#print axioms compareBound\n#print axioms numeratorBound\n#print axioms trial')
    if key=='Degree':
        s=s.replace('(paymentD s','(paymentDD1 s').replace('((h _).add (const _)).right','(h _).right')
        s=s.replace('''  fun k => branch _ ((sentinelD a k).weaken (by decide))
    (paymentDD1 s r (widen a (by decide)) b (widen c (by decide)) k)''',
                    '  paymentDD1 s r (widen a (by decide)) b (widen c (by decide))')
    if key=='Projection':
        s='''import model.Bridge.Air

noncomputable section
namespace V2.Sound.IOP.Payment.Pin3
open Polynomial Finset
open scoped Classical V2.Sound.Concrete
set_option maxRecDepth 4096

open V2Model
open V2.Redirect (word_eq)
attribute [local irreducible] perm cell links edge pattern Payment.edgeD1 Payment.patternD1 Payment.enabledD1
set_option maxHeartbeats 200000

variable {D : Geometry M F G} {s : Statement} {w : Witness M}

private theorem ofFlag (p : Prop) [Decidable p] (e : (if p then (0 : F[X]) else 1) = 0) : p := by
  by_contra hn
  rw [ite_eq_right hn] at e
  exact one_ne_zero e

private theorem unflag (s : Statement) (a : BaseTrace) (e : allZero s a 0 = 0) :
    ∀ i ∈ (links s a).enabled, (links s a).src i = (links s a).dst i := by
  unfold allZero at e
  exact ofFlag _ e

attribute [local irreducible] allZero Payment.allZeroD1
theorem linkEquations (h : Valid (relation s D) w) :
    ∀ i ∈ (links s (ordered D w)).enabled,
      (links s (ordered D w)).src i = (links s (ordered D w)).dst i :=
  unflag s (ordered D w) (h.2 0)

theorem edge_eq_edgeD1 (i : Link3) : edge i = Payment.edgeD1 i := by
  unfold edge Payment.edgeD1
  have h : edges = Payment.edgesD1 := rfl
  simp only [h]

theorem enabled_eq_enabledD1 (s : Statement) (i : Link3) :
    enabled s i = Payment.enabledD1 s i := by
  unfold enabled Payment.enabledD1
  rw [edge_eq_edgeD1]
  dsimp only
  cases (Payment.edgeD1 i).kind <;> rfl

theorem pattern_eq_patternD1 (a : BaseTrace) (i : Link3) (e : Endpoint) :
    pattern a i e = Payment.patternD1 a i e := by
  unfold pattern Payment.patternD1
  rfl

theorem prior (h : Valid (relation s D) w) : Valid (Payment.baseD1 s D) w := by
  constructor
  · intro i j
    have u := h.1 i j
    have hp : ∀ r z y x, Pin3.payment s r z y x = Payment.paymentD1 s r z y x := fun _ _ _ _ => rfl
    simpa only [relation, lanes, hp, Payment.baseD1, Payment.lanesD1] using u
  · intro l
    change Payment.allZeroD1 s (ordered D w) l = 0
    unfold Payment.allZeroD1
    apply ite_eq_left
    intro i hi
    have en : enabled s i = true := by rwa [enabled_eq_enabledD1]
    have e := linkEquations h i (by simp [links, en])
    simp only [links, edge_eq_edgeD1, pattern_eq_patternD1] at e
    exact e

theorem coefficient (a : BaseTrace) (i : Link3) (e : Endpoint) (k : ℕ) (hk : k < e.width) :
    (pattern a i e).coeff (k+1) = cell a e.r (e.start+k) := by
  rw [pattern,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,finsetSum_coeff,sum_eq_single k]
  · rw [coeff_C_mul_X_pow]; simp
  · intro j _ ne
    rw [coeff_C_mul_X_pow]; simp [Ne.symm ne]
  · exact fun hn => (hn (mem_range.mpr hk)).elim

theorem linked (h : Valid (relation s D) w) (i : Link3) (on : enabled s i = true)
    (k : ℕ) (hs : k < (edge i).src.width) (hd : k < (edge i).dst.width) :
    algebraMap M F (traceCellM w (edge i).src.r ((edge i).src.start+k)) =
    algebraMap M F (traceCellM w (edge i).dst.r ((edge i).dst.start+k)) := by
  have e := linkEquations h i (by simp [links,on])
  have u := congrArg (fun p : F[X] => p.coeff (k+1)) e
  simp only [links] at u
  change (pattern (ordered D w) i (edge i).src).coeff (k+1) = (pattern (ordered D w) i (edge i).dst).coeff (k+1) at u
  rw [coefficient _ _ _ _ hs, coefficient _ _ _ _ hd,word_eq,word_eq] at u
  exact u

private theorem occB3_unpack (h : Valid (relation s D) w) (k : Fin 4) :
    Payment.occupancyB3 (cell (ordered D w) 1017) k.val = 0 := by
  have p : pack (Payment.occupancyB3 (cell (ordered D w) 1017)) 0 = 0 := by
    have e := h.1 (number.symm ⟨1017, by decide⟩) 7
    have he : ∀ j < 4, Payment.paymentD1 s 1017 (cell (ordered D w) 1017)
        (cell (ordered D w) 1018) (cell (ordered D w) (1017 ^^^ 12)) j =
        Payment.occupancyB3 (cell (ordered D w) 1017) j := by
      intro j hj
      simp [Payment.paymentD1, show j < 24 by omega]
    have hp : ∀ r z y x, Pin3.payment s r z y x = Payment.paymentD1 s r z y x := fun _ _ _ _ => rfl
    simp only [relation, lanes, hp, Equiv.apply_symm_apply] at e
    change pack (Payment.paymentD1 s 1017 (cell (ordered D w) 1017)
        (cell (ordered D w) 1018) (cell (ordered D w) (1017 ^^^ 12))) 0 = 0 at e
    rw [show pack (Payment.paymentD1 s 1017 (cell (ordered D w) 1017)
        (cell (ordered D w) 1018) (cell (ordered D w) (1017 ^^^ 12))) 0 =
        pack (Payment.occupancyB3 (cell (ordered D w) 1017)) 0 from by
      unfold pack; apply Finset.sum_congr rfl; intro j _
      rw [Nat.mul_zero, Nat.zero_add, he j.val j.isLt]] at e
    exact e
  have low (i : Fin 4) : Payment.occupancyB3 (cell (ordered D w) 1017) (4*0+i.val) ∈ small := by
    simp only [Nat.mul_zero, Nat.zero_add]
    unfold Payment.occupancyB3
    split_ifs
    · exact small.mul_mem (smallCells D w _ _) (small.sub_mem (smallCells D w _ _) small.one_mem)
    · exact small.mul_mem (smallCells D w _ _) (small.sub_mem small.one_mem (smallCells D w _ _))
    · exact small.zero_mem
  have u := Payment.unpack _ 0 low p k
  simpa only [Nat.mul_zero, Nat.zero_add] using u

theorem occBool_of_valid (h : Valid (relation s D) w) :
    traceCellM w 1017 0 * (traceCellM w 1017 0 - 1) = 0 := by
  have e := occB3_unpack h 0
  simp only [Payment.occupancyB3, Fin.val_zero, ↓reduceIte, word_eq] at e
  apply (algebraMap M F).injective
  rw [map_mul, map_sub, map_one, map_zero]
  exact e

theorem occImplies_of_valid (h : Valid (relation s D) w) :
    traceCellM w 1017 1 * (1 - traceCellM w 1017 0) = 0 := by
  have e := occB3_unpack h 1
  simp only [Payment.occupancyB3, Fin.val_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, word_eq] at e
  apply (algebraMap M F).injective
  rw [map_mul, map_sub, map_one, map_zero]
  exact e

#print axioms prior
#print axioms occBool_of_valid
#print axioms occImplies_of_valid
end V2.Sound.IOP.Payment.Pin3
'''
    if key=='Spend':
        s='''import model.Bridge.Notes
import model.Bridge.Capacity

noncomputable section
namespace V2Model.Bridge
open Finset
open scoped Classical V2.Sound.Concrete
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem path_edges_match_d1 (l : Fin 24) :
    let eCur := edgeD1 ⟨60 + 3 * l.val, by omega⟩
    let eL := edgeD1 ⟨61 + 3 * l.val, by omega⟩
    let eR := edgeD1 ⟨62 + 3 * l.val, by omega⟩
    let b := pathBlock l.val
    let prevRow := if l.val = 0 then 43 else 16 * pathBlock (l.val - 1) + 11
    eCur = ⟨0, 0, ⟨prevRow, 0, 0, 10⟩, ⟨913 + 4 * l.val, 0, 1, 10⟩⟩ ∧
    eL = ⟨0, 0, ⟨914 + 4 * l.val, 0, 0, 10⟩, ⟨16 * b + 12, 0, 0, 10⟩⟩ ∧
    eR = ⟨0, 0, ⟨914 + 4 * l.val, 1, 10, 10⟩, ⟨16 * b, 0, 10, 10⟩⟩ := by
  fin_cases l <;> exact ⟨rfl, rfl, rfl⟩

def readPair (y : Witness M) : PairLeaf24 :=
  ⟨rowDigest y 76 0, rowDigest y 64 10, decide (cellM y 1017 0 = 1), trivial⟩

def rowAmount (x : M24) : Fin (2 ^ 30) :=
  ⟨x.val % 2 ^ 30, Nat.mod_lt _ (by decide)⟩

/-- Option B3 (`V2-PIN-5`) deterministic trace-reading witness extractor matching
`model.Bridge.Entry.extractEntry` (no `Classical.choose` on `spendOfAir`). -/
def readRows (s : Statement) (y : Witness M) : SpendWitness24 where
  sk := rowDigest y 12 0
  salt := noteSalt y 28
  inputValue := rowAmount (cellM y 44 6)
  outputValue := rowAmount (if s.transfer then cellM y 460 6 else s.amount)
  changeValue := rowAmount (cellM y 508 6)
  recipientOwner := rowDigest y 444 0
  recipientSalt := noteSalt y 444
  changeOwner := rowDigest y 492 0
  changeSalt := noteSalt y 492
  pair := readPair y
  path i :=
    let bit := decide (cellM y (913 + 4 * i.val) 0 = 1)
    (bit, if bit then rowDigest y (914 + 4 * i.val) 0 else rowDigest y (914 + 4 * i.val) 10)

/-- Option B3 (`V2-PIN-5`) spend extraction from a valid `D1AirRelation` trace:
uses row `1017` `occupancyB3` (no rows `1018`/`1019` sentinels), `pairLeaf_block_spec_4`
(tweak `0x41531006`) at level `0`, `node_block_spec` (tweak `0x41531005`) at levels `1..23`,
and `pairLeafFold24`. -/
theorem readRows_valid (D : Geometry M F G)
    (u : Public) (s : Statement) (a : Witness M)
    (hVal : validate u = some s)
    (air : D1AirRelation s D a) :
    let w := readRows s a
    ProfileSpendRelation (FG.profile FG.d1)
        (publicPaymentOfValidated u s hVal) w ∧
      w.sk = rowDigest a 12 0 ∧ w.salt = noteSalt a 28 ∧
      w.changeSalt = noteSalt a 492 ∧ w.recipientSalt = noteSalt a 444 := by
  dsimp only
  have hValid := air.1
  -- 1. Value conservation and range bounds from `P7/Spend.spendD1`
  obtain ⟨inputM, paidM, changeM, hInLt, hPaidLt, hChgLt, hInCell, hChgCell,
      hPaidTrans, hPaidWdr, hBalEq⟩ := spendD1 D a u hVal hValid
  have hIn44 : cellM a 44 6 = inputM := by
    rw [cell_ordered_eq_lift] at hInCell; exact liftM24_injective hInCell
  have hChg508 : cellM a 508 6 = changeM := by
    rw [cell_ordered_eq_lift] at hChgCell; exact liftM24_injective hChgCell
  -- 2. Option B3 occupancy at row 1017 (no rows 1018/1019 sentinels)
  obtain ⟨hBit1017, hSelImp⟩ := d1Occupancy air.2
  let secondOcc : Bool := decide (cellM a 1017 0 = 1)
  have hOcc64 : cellM a 64 22 = 0 ∨ cellM a 64 22 = 1 := by
    have hEq : cellM a 64 22 = cellM a 1017 0 := air.2.inputOcc
    rw [hEq]; exact hBit1017
  have hOcc64Eq : decide (cellM a 64 22 = 1) = secondOcc :=
    congrArg (fun x => decide (x = 1)) air.2.inputOcc
  -- 3. 24-level Merkle path extraction
  have hPathStep : ∀ l : Fin 24,
      (cellM a (913 + 4 * l.val) 0 = 0 ∨ cellM a (913 + 4 * l.val) 0 = 1) ∧
      (cellM a (913 + 4 * l.val) 0 = 0 →
        rowDigest a (914 + 4 * l.val) 0 = rowDigest a (913 + 4 * l.val) 1) ∧
      (cellM a (913 + 4 * l.val) 0 = 1 →
        rowDigest a (914 + 4 * l.val) 10 = rowDigest a (913 + 4 * l.val) 1) := by
    intro l
    have hPRow : ∀ i < 21, path (cell (ordered D a) (913 + 4 * l.val))
        (cell (ordered D a) (914 + 4 * l.val)) i = 0 := by
      intro i hi
      have hz := payment_zero D a hValid (913 + 4 * l.val) (by omega) (24 + i) (by omega)
      simp only [paymentD1, show ¬ (24 + i < 24) by omega, show 24 + i < 48 by omega,
        show ¬ ((913 + 4 * l.val) / 16 < 57) by omega,
        show 57 ≤ (913 + 4 * l.val) / 16 by omega,
        show (913 + 4 * l.val) / 16 < 63 by omega,
        show (913 + 4 * l.val) % 4 = 1 by omega,
        show 913 + 4 * l.val + 1 = 914 + 4 * l.val by omega,
        show 24 + i - 24 = i by omega,
        ↓reduceIte, false_and, and_self] at hz
      exact hz
    have hBit : cellM a (913 + 4 * l.val) 0 = 0 ∨ cellM a (913 + 4 * l.val) 0 = 1 := by
      have h0 := hPRow 0 (by decide)
      simp only [path, ↓reduceIte] at h0
      rw [cell_ordered_eq_lift] at h0
      rcases mul_eq_zero.mp h0 with hZ | hO
      · exact Or.inl (liftM24_injective (by rw [hZ]; exact (map_zero _).symm))
      · exact Or.inr (liftM24_injective (by rw [sub_eq_zero.mp hO]; exact (map_one _).symm))
    refine ⟨hBit, ?_, ?_⟩
    · intro h0
      funext k
      have hk := hPRow (k.val + 1) (by omega)
      simp only [path, show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ 10 by omega,
        show k.val + 1 - 1 = k.val by omega, ↓reduceIte] at hk
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, cell_ordered_eq_lift, h0,
          show liftM24 0 = 0 from map_zero _, sub_zero, one_mul] at hk
      unfold rowDigest
      rw [Nat.zero_add, show 1 + k.val = k.val + 1 by omega]
      exact liftM24_injective (sub_eq_zero.mp hk)
    · intro h1
      funext k
      have hk := hPRow (k.val + 11) (by omega)
      simp only [path, show k.val + 11 ≠ 0 by omega, show ¬ (k.val + 11 ≤ 10) by omega,
        show k.val + 11 ≤ 20 by omega, show k.val + 11 - 1 = 10 + k.val by omega,
        show k.val + 11 - 10 = 1 + k.val by omega, ↓reduceIte] at hk
      rw [cell_ordered_eq_lift, cell_ordered_eq_lift, cell_ordered_eq_lift, h1,
          show liftM24 1 = 1 from map_one _, one_mul] at hk
      exact liftM24_injective (sub_eq_zero.mp hk)
  let pathWitness : Fin 24 → Bool × Digest24 := fun l =>
    let bit := decide (cellM a (913 + 4 * l.val) 0 = 1)
    let sib := if bit then rowDigest a (914 + 4 * l.val) 0 else rowDigest a (914 + 4 * l.val) 10
    (bit, sib)
  -- Option B3 path fold: level 0 uses `pairLeaf_block_spec_4`, levels 1..23 use `node_block_spec`
  have hFold : ∀ d (hd : d ≤ 24),
      pairLeafFold24 modelPoseidon24Ops secondOcc (rowDigest a 43 0) d (fun i => pathWitness ⟨i.val, by omega⟩) =
        if d = 0 then rowDigest a 43 0
        else rowDigest a (16 * pathBlock (d - 1) + 11) 0 := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have hPrev := ih (by omega)
      simp only [pairLeafFold24, show d + 1 ≠ 0 by omega, ↓reduceIte, show d + 1 - 1 = d by omega]
      obtain ⟨heCur, heL, heR⟩ := path_edges_match_d1 ⟨d, by omega⟩
      have hCurEq : rowDigest a (913 + 4 * d) 1 =
          (if d = 0 then rowDigest a 43 0 else rowDigest a (16 * pathBlock (d - 1) + 11) 0) := by
        funext k
        have hc := connectedM D a hValid ⟨60 + 3 * d, by omega⟩ (by
          unfold enabledD1; rw [heCur]; rfl) k.val (by rw [heCur]; exact k.isLt) (by rw [heCur]; exact k.isLt)
        rw [heCur] at hc
        dsimp only at hc
        split_ifs with hd0
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hd0)] at hc; exact hc.symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at hc; exact hc.symm
      have hLEq : rowDigest a (16 * pathBlock d + 12) 0 = rowDigest a (914 + 4 * d) 0 := by
        funext k
        have hc := connectedM D a hValid ⟨61 + 3 * d, by omega⟩ (by
          unfold enabledD1; rw [heL]; rfl) k.val (by rw [heL]; exact k.isLt) (by rw [heL]; exact k.isLt)
        rw [heL] at hc; exact hc.symm
      have hREq : rowDigest a (16 * pathBlock d) 10 = rowDigest a (914 + 4 * d) 10 := by
        funext k
        have hc := connectedM D a hValid ⟨62 + 3 * d, by omega⟩ (by
          unfold enabledD1; rw [heR]; rfl) k.val (by rw [heR]; exact k.isLt) (by rw [heR]; exact k.isLt)
        rw [heR] at hc; exact hc.symm
      obtain ⟨hBitD, hCase0, hCase1⟩ := hPathStep ⟨d, by omega⟩
      have hPrevEq : pairLeafFold24 modelPoseidon24Ops secondOcc (rowDigest a 43 0) d
          (fun i => pathWitness ⟨i.castSucc.val, by omega⟩) = rowDigest a (913 + 4 * d) 1 := by
        change pairLeafFold24 modelPoseidon24Ops secondOcc (rowDigest a 43 0) d
          (fun i => pathWitness ⟨i.val, by omega⟩) = _
        rw [hPrev, hCurEq]
      rw [hPrevEq]
      have h01 : (0 : M24) ≠ 1 := by decide
      by_cases hd0 : d = 0
      · subst d
        simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero]
        have hPL := pairLeaf_block_spec_4 D a hValid hOcc64
        change rowDigest a 75 0 = pairLeafCompress24 modelPoseidon24Ops
          (rowDigest a 76 0) (rowDigest a 64 10) (decide (cellM a 64 22 = 1)) at hPL
        rw [hOcc64Eq] at hPL
        simp only [pathBlock, show (0 : Nat) < 21 by decide, ↓reduceIte, Nat.add_zero,
          show 16 * 4 + 11 = 75 by decide]
        rw [hPL]
        have hL0 : rowDigest a 76 0 = rowDigest a 914 0 := by simpa [pathBlock] using hLEq
        have hR0 : rowDigest a 64 10 = rowDigest a 914 10 := by simpa [pathBlock] using hREq
        rw [hL0, hR0]
        unfold merkleStep pathWitness
        dsimp only
        simp only [Nat.mul_zero, Nat.add_zero] at hBitD hCase0 hCase1 ⊢
        rcases hBitD with h0 | h1
        · have hFalse : decide (cellM a 913 0 = 1) = false := by simp [h0, h01]
          simp only [hFalse, Bool.false_eq_true, ↓reduceIte, hCase0 h0]
        · have hTrue : decide (cellM a 913 0 = 1) = true := by simp [h1]
          simp only [hTrue, ↓reduceIte, hCase1 h1]
      · simp only [hd0, ↓reduceIte]
        have hNodeB : node (pathBlock d) := by unfold node pathBlock; split_ifs <;> omega
        have hBLt : pathBlock d < 57 := by unfold pathBlock; split_ifs <;> omega
        have hb4 : pathBlock d ≠ 4 := by unfold pathBlock; split_ifs <;> omega
        have hb33 : pathBlock d ≠ 33 := by unfold pathBlock; split_ifs <;> omega
        have hBlockOut := node_block_spec D a hValid (pathBlock d) hBLt hNodeB hb4 hb33
        rw [hBlockOut, hLEq, hREq]
        unfold merkleStep pathWitness
        dsimp only
        rcases hBitD with h0 | h1
        · have hFalse : decide (cellM a (913 + 4 * d) 0 = 1) = false := by simp [h0, h01]
          simp only [hFalse, Bool.false_eq_true, ↓reduceIte, hCase0 h0]
        · have hTrue : decide (cellM a (913 + 4 * d) 0 = 1) = true := by simp [h1]
          simp only [hTrue, ↓reduceIte, hCase1 h1]
  -- 4. Assemble `SpendWitness24` and prove every field of `SpendRelation24`
  have hOwnLink : rowDigest a 28 0 = rowDigest a 11 0 := by
    funext k; exact (connectedM D a hValid 4 rfl k.val k.isLt k.isLt).symm
  let saltIn : Digest24 := fun i =>
    if i.val < 4 then cellM a 28 (10 + i.val) else cellM a 44 (i.val - 4)
  have hNullEq : s.nullifier = modelPoseidon24Ops.nullifierHash (rowDigest a 12 0) saltIn := by
    have hn := V2.Redirect.openedD1 hValid
    rw [openedWords hValid] at hn
    exact hn.symm
  have hInputNote : rowDigest a 43 0 =
      modelPoseidon24Ops.noteCommitment (modelPoseidon24Ops.ownerKey (rowDigest a 12 0)) inputM s.asset saltIn := by
    have hC0 : rowState a 32 = rowState a 27 := by
      funext i
      have hc : cellM a 32 (0 + i.val) = cellM a 27 (0 + i.val) :=
        (connectedM D a hValid 0 rfl i.val i.isLt i.isLt).symm
      rwa [Nat.zero_add] at hc
    have hNote := note_pair_spec D a hValid 1 (Or.inl rfl) hC0
    dsimp only at hNote
    rw [hNote, hOwnLink, block0_ownerKey D a hValid, hIn44, pin_asset_44 D a hValid]
  have hChangeNote : s.change =
      modelPoseidon24Ops.noteCommitment (rowDigest a 492 0) changeM s.asset
        (fun i => if i.val < 4 then cellM a 492 (10 + i.val) else cellM a 508 (i.val - 4)) := by
    have hC3 : rowState a 496 = rowState a 491 := by
      funext i
      have hc : cellM a 496 (0 + i.val) = cellM a 491 (0 + i.val) :=
        (connectedM D a hValid 3 rfl i.val i.isLt i.isLt).symm
      rwa [Nat.zero_add] at hc
    have hNote := note_pair_spec D a hValid 30 (Or.inr (Or.inl rfl)) hC3
    dsimp only at hNote
    rw [← pin_change D a hValid, hNote, hChg508, pin_asset_508 D a hValid]
  have hPairLeft : rowDigest a 914 0 = rowDigest a 76 0 := by
    funext k; exact connectedM D a hValid 61 rfl k.val k.isLt k.isLt
  have hPairRight : rowDigest a 914 10 = rowDigest a 64 10 := by
    funext k; exact connectedM D a hValid 62 rfl k.val k.isLt k.isLt
  have hCur0 : rowDigest a 913 1 = rowDigest a 43 0 := by
    funext k; exact (connectedM D a hValid 60 rfl k.val k.isLt k.isLt).symm
  let pairW : PairLeaf24 :=
    { firstCommitment := rowDigest a 76 0
      secondCommitment := rowDigest a 64 10
      secondOccupied := secondOcc
      occupancyValid := trivial }
  let w : SpendWitness24 := {
      sk := rowDigest a 12 0
      salt := saltIn
      inputValue := ⟨inputM.val, hInLt⟩
      outputValue := ⟨paidM.val, hPaidLt⟩
      changeValue := ⟨changeM.val, hChgLt⟩
      recipientOwner := rowDigest a 444 0
      recipientSalt := fun i => if i.val < 4 then cellM a 444 (10 + i.val) else cellM a 460 (i.val - 4)
      changeOwner := rowDigest a 492 0
      changeSalt := fun i => if i.val < 4 then cellM a 492 (10 + i.val) else cellM a 508 (i.val - 4)
      pair := pairW
      path := pathWitness
    }
  have hInputCast : ((inputM.val : Nat) : M24) = inputM := ZMod.natCast_zmod_val inputM
  have hPaidCast : ((paidM.val : Nat) : M24) = paidM := ZMod.natCast_zmod_val paidM
  have hChgCast : ((changeM.val : Nat) : M24) = changeM := ZMod.natCast_zmod_val changeM
  have core : SpendRelation24 modelPoseidon24Ops (publicPaymentOfValidated u s hVal) w := by
    unfold w
    constructor
    · exact hNullEq
    · exact hBalEq
    · unfold changeCommitment24 publicPaymentOfValidated
      dsimp only
      rw [hChgCast]
      exact hChangeNote
    · unfold publicPaymentOfValidated recipientCommitment24
      dsimp only
      by_cases ht : s.transfer = true
      · simp only [ht, ↓reduceIte]
        have hPaid460 : cellM a 460 6 = paidM := by
          have hF := hPaidTrans ht
          rw [cell_ordered_eq_lift] at hF
          exact liftM24_injective hF
        have hC2 : rowState a 448 = rowState a 443 := by
          funext i
          have hc : cellM a 448 (0 + i.val) = cellM a 443 (0 + i.val) :=
            (connectedM D a hValid 2 (by simp [enabledD1, edgeD1, edgesD1, ht]) i.val i.isLt i.isLt).symm
          rwa [Nat.zero_add] at hc
        have hRec := note_pair_spec D a hValid 27 (Or.inr (Or.inr ⟨ht, rfl⟩)) hC2
        dsimp only at hRec
        rw [hPaidCast, ← pin_recipient D a hValid ht, hRec, hPaid460, pin_asset_460 D a hValid ht]
      · have hf : s.transfer = false := Bool.eq_false_iff.mpr ht
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact congrArg ZMod.val (hPaidWdr hf).1.symm
    · -- pairSelectedEq
      unfold PairLeaf24.selectedCommitment inputCommitment24 publicPaymentOfValidated pairW pathWitness
      dsimp only
      rw [hInputCast, ← hInputNote, ← hCur0]
      obtain ⟨hBit0, hC0, hC1⟩ := hPathStep ⟨0, by decide⟩
      simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] at hBit0 hC0 hC1 ⊢
      have h01 : (0 : M24) ≠ 1 := by decide
      rcases hBit0 with h0 | h1
      · simp only [h0, h01, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [← hPairLeft, hC0 h0]
      · simp only [h1, decide_true, ↓reduceIte]
        rw [← hPairRight, hC1 h1]
    · -- pairSiblingEq
      unfold pairW pathWitness
      dsimp only
      simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
      rw [hPairLeft, hPairRight]
    · -- slotSpendable (Option B3 row 1017 implication)
      intro hPath0
      have h913 : cellM a 913 0 = 1 := of_decide_eq_true hPath0
      have h64 : cellM a 64 22 = 1 := hSelImp h913
      have h1017 : cellM a 1017 0 = 1 := air.2.inputOcc.symm.trans h64
      simp [pairW, secondOcc, h1017]
    · -- anchorEq (Option B3: level 0 uses pairLeafCompress24, levels 1..23 use nodeCompress)
      unfold publicPaymentOfValidated
      dsimp only
      rw [inputCommitment24, hInputCast, ← hInputNote]
      have h24 := hFold 24 (le_refl 24)
      simp only [show (24 : Nat) ≠ 0 by decide, ↓reduceIte, show pathBlock (24 - 1) = 56 by rfl] at h24
      rw [h24, pin_anchor D a hValid]
  have paidCell : (if s.transfer then cellM a 460 6 else s.amount) = paidM := by
    cases ht : s.transfer with
    | true =>
      have hF := hPaidTrans ht
      rw [cell_ordered_eq_lift] at hF
      exact liftM24_injective hF
    | false =>
      exact (hPaidWdr ht).1.symm
  have eqW : readRows s a = w := by
    have hIn : rowAmount (cellM a 44 6) = ⟨inputM.val, hInLt⟩ :=
      Fin.ext (by change (cellM a 44 6).val % 2 ^ 30 = inputM.val; rw [hIn44]; exact Nat.mod_eq_of_lt hInLt)
    have hOut : rowAmount (if s.transfer then cellM a 460 6 else s.amount) = ⟨paidM.val, hPaidLt⟩ :=
      Fin.ext (by change (if s.transfer then cellM a 460 6 else s.amount).val % 2 ^ 30 = paidM.val; rw [paidCell]; exact Nat.mod_eq_of_lt hPaidLt)
    have hChg : rowAmount (cellM a 508 6) = ⟨changeM.val, hChgLt⟩ :=
      Fin.ext (by change (cellM a 508 6).val % 2 ^ 30 = changeM.val; rw [hChg508]; exact Nat.mod_eq_of_lt hChgLt)
    unfold readRows readPair w pairW pathWitness saltIn
    simp only [hIn, hOut, hChg, secondOcc]
    rfl
  rw [eqW]
  have trans : (publicPaymentOfValidated u s hVal).kind = .privateTransfer → s.transfer = true := by
    cases ht : s.transfer <;> simp [publicPaymentOfValidated, ht]
  exact ⟨⟨core, ⟨(derivedSalts air).1, fun ht => (derivedSalts air).2 (trans ht)⟩⟩, rfl, rfl, rfl, rfl⟩

theorem spendOfAir (D : Geometry M F G)
    (u : Public) (s : Statement) (a : Witness M)
    (hVal : validate u = some s)
    (air : D1AirRelation s D a) :
    ∃ w : SpendWitness24,
      ProfileSpendRelation (FG.profile FG.d1)
        (publicPaymentOfValidated u s hVal) w ∧
      w.sk = rowDigest a 12 0 ∧ w.salt = noteSalt a 28 ∧
      w.changeSalt = noteSalt a 492 ∧ w.recipientSalt = noteSalt a 444 :=
  ⟨readRows s a, readRows_valid D u s a hVal air⟩

#print axioms readRows_valid
#print axioms spendOfAir
end V2Model.Bridge
'''
    if key=='Entry':
        s=s.replace('import model.Bridge.Simulation','import model.Bridge.Batch')
        s=s.replace('⟨zeroDigest24, zeroDigest24, false, fun _ => rfl, by simp⟩',
                    '⟨zeroDigest24, zeroDigest24, false, trivial⟩')
    if key=='Book': s=s.replace('V2.SimSound.payment_normStmt','Payment.normPayment')
    if key in ('Cells','Blocks','Notes','Spend','Capacity'):
        s=names(s,'payment initial packed spend key_words salt_words').replace('relation s D','baseD1 s D').replace('V2.Redirect.block ','V2.Redirect.blockD1 ')
        if key=='Cells':
            s='import d1sound.Opening\n'+s.replace('noncomputable section\n', 'noncomputable section\nattribute [local irreducible] V2.Sound.IOP.Payment.allZeroD1\n')
            s=s.replace('(h : Valid (baseD1 s D) a) (i : Link) (on : enabled s i = true)',
                        '(h : Valid (baseD1 s D) a) (i : LinkD1) (on : enabledD1 s i = true)')
            s=s.replace('(k : Nat) (hs : k < (edge i).src.width) (hd : k < (edge i).dst.width) :',
                        '(k : Nat) (hs : k < (edgeD1 i).src.width) (hd : k < (edgeD1 i).dst.width) :')
            s=s.replace('cellM a (edge i).src.r ((edge i).src.start + k) =',
                        'cellM a (edgeD1 i).src.r ((edgeD1 i).src.start + k) =')
            s=s.replace('cellM a (edge i).dst.r ((edge i).dst.start + k) := by',
                        'cellM a (edgeD1 i).dst.r ((edgeD1 i).dst.start + k) := by')
            s=s.replace('have hF := connected s (ordered D a) i (h.2 i) on k hs hd',
                        'have hF := connectedD1 s (ordered D a) i (h.2 0) on k hs hd')
            s=s.replace('· exact hc _ _\n  · unfold path','· exact small.sub_mem (hc _ _) (alg_mem_small _)\n  · unfold path')
            s=s.replace('fixed s (r / 16)','fixedD1 s (r / 16)')
            s=s.replace('theorem chunk_zero_tail','theorem chunk_value').replace('cellM a (16 * b + 12) j = 0','cellM a (16 * b + 12) j = domainWord s b j')
            i=s.index('  exact liftM24_injective',s.index('theorem chunk_value'))
            s=s[:i]+'''  exact liftM24_injective (sub_eq_zero.mp hz)

theorem chunk_zero_tail {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseD1 s D) a) (b : Nat) (hb : b < 57) (j : Nat)
    (hjLo : chunk s b ≤ j) (hjHi : j < 24) (hne : j ≠ 0) :
    cellM a (16 * b + 12) j = 0 := by
  rw [chunk_value D a h b hb j hjLo hjHi]
  simp only [domainWord, hne, ↓reduceIte, ite_self]; rfl

'''+s[s.index('theorem initial_zero_eq'):]
            s=s.replace('¬ (16 * b = 1017 ∨ 16 * b = 1018)','¬ (16 * b = 1017)')
            s=s.replace('  · exact occupancy_low D a r i',
                        '''  · unfold occupancyB3
    split_ifs
    · exact small.mul_mem (hc _ _) (small.sub_mem (hc _ _) small.one_mem)
    · exact small.mul_mem (hc _ _) (small.sub_mem small.one_mem (hc _ _))
    · exact small.zero_mem''')
            old_init_low = '''  by_cases hn : node (r / 16)
  · simp only [hn, ↓reduceIte]
    by_cases h1020 : 10 ≤ i ∧ i < 20
    · simp only [h1020]; exact small.zero_mem
    · simp only [h1020, ↓reduceIte]
      apply small.sub_mem (hc _)
      by_cases h23 : i = 23
      · simp only [h23, ↓reduceIte]; exact nat_mem_small 0x41531005
      · simp only [h23, ↓reduceIte]; exact small.zero_mem'''
            new_init_low = '''  by_cases hn : node (r / 16)
  · simp only [hn, ↓reduceIte]
    split_ifs <;> first | exact small.zero_mem | exact hc _ | exact small.sub_mem (hc _) (by first | exact nat_mem_small _ | exact small.zero_mem)'''
            s=s.replace(old_init_low, new_init_low)
        if key=='Blocks':
            s=s.replace('omega) hi\n          simp only [h14','omega) hi (by omega)\n          simp only [h14')
            s=s.replace('(hNode : node b) :','(hNode : node b) (hb4 : b ≠ 4) (hb33 : b ≠ 33) :')
            s=s.replace('simp only [initialD1,hNode,↓reduceIte] at hInit',
                        'simp only [initialD1,hNode,hb4,hb33,↓reduceIte] at hInit')
            extra_blocks = '''
theorem pairLeaf_block_spec_4 {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseD1 s D) a)
    (hOcc : cellM a 64 22 = 0 ∨ cellM a 64 22 = 1) :
    rowDigest a 75 0 =
      FG.modelPairLeafCompress24 (rowDigest a 76 0) (rowDigest a 64 10)
        (decide (cellM a 64 22 = 1)) := by
  let x : StateM := fun i => if i < 24 then cellM a 64 i else 0
  let y := cellM a 76
  let occ : Bool := decide (cellM a 64 22 = 1)
  let z := FG.pairLeafState (rowDigest a 76 0) (rowDigest a 64 10) occ
  funext k
  change cellM a (16*4+11) (0+k.val) = blockState z (fun _ => 0) 11 k.val
  rw [Nat.zero_add, readBlock D a h 4 (by decide) x y (fun _ hi => ite_eq_left hi |>.symm) (fun _ _ => rfl) _ (by omega)]
  suffices blockState x y 11 = blockState z (fun _ => 0) 11 by rw [this]
  apply absorbed
  funext i
  by_cases hi : i < 24
  · simp only [x,y,z,FG.pairLeafState,FG.pairLeafTweak,rowDigest,hi,↓reduceIte,Nat.zero_add]
    have hInit := initial_zero_eq D a h 4 (by decide) i hi
    have hn4 : node 4 := by unfold node; omega
    simp only [initialD1, hn4, ↓reduceIte] at hInit
    have hChunk : chunk s 4 = 10 := by
      unfold chunk
      simp only [show ¬ fixed s 4 by unfold fixed; omega,
        show ¬ ((4 : ℕ) = 26) by decide,
        show ¬ ((4 : ℕ) = 2 ∨ 4 = 31 ∨ 4 = 28) by decide,
        show (4 : ℕ) = 0 ∨ node 4 from Or.inr hn4, ↓reduceIte]
    by_cases h10 : i < 10
    · simp only [show ¬(10 ≤ i ∧ i < 20) by omega, show i ≠ 22 by omega, show i ≠ 23 by omega, ↓reduceIte, sub_zero] at hInit
      rw [cell_ordered_eq_lift] at hInit
      have hx0 : cellM a 64 i = 0 := liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
      simp only [show i < 14 by omega, h10, ↓reduceIte, ↓reduceDIte, hx0]
      exact zero_add _
    · by_cases h20 : i < 20
      · by_cases h14 : i < 14
        · have hT := chunk_zero_tail D a h 4 (by decide) i (by rw [hChunk]; omega) hi (by omega)
          simp only [h14, h10, h20, ↓reduceIte, ↓reduceDIte, hT]
          rw [show 10+(i-10) = i by omega]
          exact add_zero _
        · simp only [h14, h10, h20, ↓reduceIte, ↓reduceDIte]
          congr 1; omega
      · by_cases h22 : i = 22
        · subst i
          simp only [show ¬ (22 < 14) by decide, show ¬ (22 < 10) by decide, show ¬ (22 < 20) by decide,
            ↓reduceIte, ↓reduceDIte, occ]
          rcases hOcc with h0 | h1
          · simp [h0, show (0 : M24) ≠ 1 by decide]; rfl
          · simp [h1]; rfl
        · simp only [show ¬(10 ≤ i ∧ i < 20) by omega, h22, ↓reduceIte] at hInit
          rw [cell_ordered_eq_lift] at hInit
          simp only [show ¬ (i < 14) by omega, h10, h20, h22, ↓reduceIte, ↓reduceDIte]
          by_cases h23 : i = 23
          · simp only [h23, ↓reduceIte] at hInit ⊢
            exact liftM24_injective (by rw [sub_eq_zero.mp hInit]; exact (map_ofNat liftM24Hom _).symm)
          · simp only [h23, ↓reduceIte, sub_zero] at hInit ⊢
            exact liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
  · simp only [x,z,FG.pairLeafState,hi,show ¬i < 14 by omega,show ¬i < 10 by omega,
      show ¬i < 20 by omega,show i ≠ 22 by omega,show i ≠ 23 by omega,↓reduceIte,↓reduceDIte]

theorem pairLeaf_block_spec_33 {s : Statement} (D : Geometry M F G) (a : Witness M)
    (h : Valid (baseD1 s D) a) :
    rowDigest a 539 0 =
      FG.modelPairLeafCompress24 (rowDigest a 540 0) (rowDigest a 528 10) s.transfer := by
  let x : StateM := fun i => if i < 24 then cellM a 528 i else 0
  let y := cellM a 540
  let z := FG.pairLeafState (rowDigest a 540 0) (rowDigest a 528 10) s.transfer
  funext k
  change cellM a (16*33+11) (0+k.val) = blockState z (fun _ => 0) 11 k.val
  rw [Nat.zero_add, readBlock D a h 33 (by decide) x y (fun _ hi => ite_eq_left hi |>.symm) (fun _ _ => rfl) _ (by omega)]
  suffices blockState x y 11 = blockState z (fun _ => 0) 11 by rw [this]
  apply absorbed
  funext i
  by_cases hi : i < 24
  · simp only [x,y,z,FG.pairLeafState,FG.pairLeafTweak,rowDigest,hi,↓reduceIte,Nat.zero_add]
    have hInit := initial_zero_eq D a h 33 (by decide) i hi
    have hn33 : node 33 := by unfold node; omega
    simp only [initialD1, hn33, show (33 : ℕ) ≠ 4 by decide, ↓reduceIte] at hInit
    have hChunk : chunk s 33 = 10 := by
      unfold chunk
      simp only [show ¬ fixed s 33 by unfold fixed; omega,
        show ¬ ((33 : ℕ) = 26) by decide,
        show ¬ ((33 : ℕ) = 2 ∨ 33 = 31 ∨ 33 = 28) by decide,
        show (33 : ℕ) = 0 ∨ node 33 from Or.inr hn33, ↓reduceIte]
    by_cases h10 : i < 10
    · simp only [show ¬(10 ≤ i ∧ i < 20) by omega, show i ≠ 22 by omega, show i ≠ 23 by omega, ↓reduceIte, sub_zero] at hInit
      rw [cell_ordered_eq_lift] at hInit
      have hx0 : cellM a 528 i = 0 := liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
      simp only [show i < 14 by omega, h10, ↓reduceIte, ↓reduceDIte, hx0]
      exact zero_add _
    · by_cases h20 : i < 20
      · by_cases h14 : i < 14
        · have hT := chunk_zero_tail D a h 33 (by decide) i (by rw [hChunk]; omega) hi (by omega)
          simp only [h14, h10, h20, ↓reduceIte, ↓reduceDIte, hT]
          rw [show 10+(i-10) = i by omega]
          exact add_zero _
        · simp only [h14, h10, h20, ↓reduceIte, ↓reduceDIte]
          congr 1; omega
      · simp only [show ¬(10 ≤ i ∧ i < 20) by omega, ↓reduceIte] at hInit
        rw [cell_ordered_eq_lift] at hInit
        simp only [show ¬ (i < 14) by omega, h10, h20, ↓reduceIte, ↓reduceDIte]
        by_cases h22 : i = 22
        · subst i
          simp only [↓reduceIte] at hInit ⊢
          cases ht : s.transfer <;> simp only [ht, ↓reduceIte, Bool.false_eq_true] at hInit ⊢
          · exact liftM24_injective (by rw [sub_zero] at hInit; rw [hInit]; exact (map_zero _).symm)
          · exact liftM24_injective (by rw [sub_eq_zero.mp hInit]; exact (map_one _).symm)
        · simp only [h22, ↓reduceIte] at hInit ⊢
          by_cases h23 : i = 23
          · simp only [h23, ↓reduceIte] at hInit ⊢
            exact liftM24_injective (by rw [sub_eq_zero.mp hInit]; exact (map_ofNat liftM24Hom _).symm)
          · simp only [h23, ↓reduceIte, sub_zero] at hInit ⊢
            exact liftM24_injective (by rw [hInit]; exact (map_zero _).symm)
  · simp only [x,z,FG.pairLeafState,hi,show ¬i < 14 by omega,show ¬i < 10 by omega,
      show ¬i < 20 by omega,show i ≠ 22 by omega,show i ≠ 23 by omega,↓reduceIte,↓reduceDIte]

#print axioms pairLeaf_block_spec_4
#print axioms pairLeaf_block_spec_33
'''
            s=s.replace('end V2Model.Bridge', extra_blocks + '\nend V2Model.Bridge')
        if key=='Notes':
            s=s.replace('¬ fixed s b','¬ fixedD1 s b').replace('unfold fixed\n','unfold fixedD1\n')
            s=s.replace('omega) (by omega)\n','omega) (by omega) (by omega)\n')
        if key=='Capacity':
            s=s.replace('    simp\n  have z := Payment.unpack','    simp [domainWord]\n  have z := Payment.unpack')
            s=s.replace(':= block h',':= blockD1 h')
            s=s.replace('connected s (ordered D a) 1 (h.2 1) rfl c hc hc',
                        '''by
            have he1 : edgeD1 1 = ⟨0,0,⟨411,0,0,24⟩,⟨416,0,0,24⟩⟩ := by simp only [edgeD1, edgesD1]; rfl
            have eq := connectedD1 s (ordered D a) 1 (h.2 0) (by unfold enabledD1; rw [he1]; rfl) c (by rw [he1]; exact hc) (by rw [he1]; exact hc)
            rwa [he1] at eq''')
            s='attribute [local irreducible] V2.Sound.IOP.Payment.allZeroD1\n' + s if False else s.replace('noncomputable section\n', 'noncomputable section\nattribute [local irreducible] V2.Sound.IOP.Payment.allZeroD1\n')
            s=s[:s.index('theorem capacity')]+(HERE/'Squeezes.lean.in').read_text()
    return s.replace('Pin3AirRelation','D1AirRelation').replace('pin3Trace_sentinels_nonzero','d1Sentinels').replace('pin3Profile modelPoseidon24Ops v2FaerieSaltSpec','FG.profile FG.d1')

def port(body,get):
    body['d1sound.Base']=(HERE/'Base.lean').read_text()
    body['d1sound.Values']=base_proofs(get)
    body['d1sound.Opening']=opening(get)
    for key in 'LogUp Air Projection Extract Schedule Terminal Degree Copy Total Tables Ordered Book Cells Blocks Notes Capacity Spend Entry'.split():
        m='model.Bridge.'+key
        body[m]=bridge(key,extract(get) if key=='Extract' else get(m))
    body['priv3.Payment']=get('priv3.Payment')
    m='Priv3.Priv.P15.FreeDisjoint'
    fd_s=re.sub(r'Payment\.(payment|fixed|initial)\b',r'Payment.\1D1',body[m]).replace('139 copy edges','138 copy edges').replace('        exact hcell r (i - 24)','        apply congrArg (· - _)\n        exact hcell r (i - 24)')
    fd_s=fd_s.replace('''  split
  · subst r
    simp only [hcell 1017 0 (by decide) (by decide) (by decide),
      hcell 1017 1 (by decide) (by decide) (by decide)]
''', '')
    fd_start = fd_s.index('    by_cases hocc : r = 1017 ∨ r = 1018')
    fd_end = fd_s.index('      by_cases hm0 : r % 16 = 0')
    fd_mid = '''    by_cases hocc : r = 1017
    · rw [if_pos hocc, if_pos hocc]
      subst r
      unfold Payment.occupancyB3
      have hw : Concrete.width (1017 / 16) (1017 % 16) = 14 := by decide
      have hz0 : Payment.cell a₁ 1017 0 = Payment.cell a₂ 1017 0 :=
        hcell 1017 0 (by decide) (by decide) (by rw [hw]; decide)
      have hz1 : Payment.cell a₁ 1017 1 = Payment.cell a₂ 1017 1 :=
        hcell 1017 1 (by decide) (by decide) (by rw [hw]; decide)
      split_ifs <;> simp only [hz0, hz1]
    · rw [if_neg hocc, if_neg hocc]
'''
    fd_body = fd_s[:fd_start] + fd_mid + fd_s[fd_end:]
    old_hmid = '''          by_cases hmid : 10 ≤ i ∧ i < 20
          · rw [if_pos hmid, if_pos hmid]
          · rw [if_neg hmid, if_neg hmid, hz]'''
    new_hmid = '          split_ifs <;> simp only [hz]'
    assert old_hmid in fd_body
    body[m] = fd_body.replace(old_hmid, new_hmid)
    extractor(body,get)
    m='Priv3.Simulation'
    s=body[m].replace('Pin3TraceExtra','D1TraceExtra').replace('Pin3AirRelation','D1AirRelation')
    s=s.replace('Payment.relation','Payment.baseD1').replace('relation_normStmt','Payment.normBase')
    body[m]=s[:s.index('  obtain ⟨u,v,w,x,y,z,i,j⟩')]+"""  obtain ⟨u,v,w,x,y,z,i,j,p,q⟩ := h
  exact ⟨u,fun ht => v (eq.symm.trans ht),w,x,fun ht => y (eq.symm.trans ht),
    fun ht => z (eq.symm.trans ht),i,j,p,q⟩

"""+s[s.index('variable {I V : Type} {n Q k'):]
    from wire import specialise
    body['model4.Wire']=specialise('model4.Wire',get('model4.Wire')).replace('headerBytes = "ASPIS5BG"','headerBytes = "ASPIS5F5"',1)
    from campaign import adaptive
    adaptive(body,get)
    return ['d1sound.Adaptive','model.Bridge.Entry','d1sound.Solver','Priv3.Pin3.Ranks','Priv3.Pin3.Layout','model.Bridge.Book','model.Bridge.Spend','Priv3.RunningPrivacy','Priv3.Simulation']

def extractor(body,get):
    # Raw recovery is an off-chain operation. Under the solution hypothesis
    # the recovered base trace already satisfies every D1 equation.
    dense=section(get('P5.Dense'),'def run (d :','theorem run_cost')
    dense=dense.replace('def run','def readSolved').replace('if d.check (read d N) then some (read d N) else none','some (read d N)')
    c=get('Cost2.Extractor')
    s='''import Batch

namespace V2.Dense
open Sound Sound.IOP Eliminate
variable {B K : Type} [Field K] [DecidableEq K]
'''+dense+'''end V2.Dense

namespace V2.Cost2
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.Geom V2.Cost V2.Cost.CostM
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
'''+section(c,'def extractCoreM2','def coreCost2')+section(c,'theorem extractCoreM2_cost_le','/-! ### Shared-trie')
    s=s.replace('Dense.run','Dense.readSolved').replace('extractCoreM2','recoverD1M')
    s=re.sub(r'let ok ← checkWitnessFullM s w\s+CostM.pure \(if ok then some w else none\)','CostM.pure (some w)',s)
    s=s.replace('exact OpCost.add_le_add (OpCost.le_refl _) (checkWitnessFullM_cost_le s _)','''have e := OpCost.add_le_add (OpCost.le_refl Cost.readWitnessCost) (OpCost.zero_le checkWitnessFullCost)
          rw [OpCost.add_zero] at e
          exact e''')
    s=s[:s.index('      have hchk')]+s[s.index('  · rfl\n\ntheorem recoverD1M_eq'):]
    s=s.replace('(inp : ConcreteInput) (s : Payment.Statement)','(inp : ConcreteInput) (_s : Payment.Statement)',1)
    c=get('Cost3.ByteExtractor')
    s+='''#print axioms recoverD1M_cost_le
#print axioms recoverD1M_eq_dense_run
end V2.Cost2

'''+section(c,'namespace V2.Cost3','/-! ### Part 1')+section(c,'noncomputable def extractFromByteIndexV3M','/-- Per-acceptance')+section(c,'theorem extractFromByteIndexV3M_cost_le','/-- **Self-contained shared-index')
    s=s.replace('extractCoreM2','recoverD1M').replace('extractFromByteIndexV3M','readD1M')
    s+='#print axioms readD1M_cost_le\nend V2.Cost3\n'
    body['d1sound.Solver']=s
    s=get('model.Bridge.Batch')
    s=s[:s.index('/- The dense')]+'import d1sound.Solver\n'+s[s.index('open Polynomial'):]
    s=s.replace('extract_stronger','extract_d1').replace(' (subrel : ∀ a, Valid R\' a → Valid R a)','')
    s=s.replace('(run d scan)','(readSolved d scan)').replace('unfold run\n','unfold readSolved\n')
    s=s.replace(',ite_eq_left ((h.check _).mpr (subrel _ valid))','')
    s=s.replace('Dense.run','Dense.readSolved').replace('extractCoreM2','recoverD1M').replace('extractFromByteIndexV3M','readD1M')
    s=s.replace('    (fun _ => Payment.Pin3.prior)\n','')
    s=s.replace('scaledRecover D L v2Scan (sub i)','''(Dense.readSolved
      (Dense.Metered.data D (scaledFill L (sub i).messages lv) (sub i).w
        Payment.perm (Payment.relation (b i).pay.toStatement D)) v2Scan).1''')
    s=s.replace('Payment.spend D','Payment.spendD1 D').replace('Pin3AirRelation','D1AirRelation')
    b=section(get('Batch'),'def runBatch','def recovered').replace('extractFromByteIndexV3M','readD1M')
    s=s.replace('def recovered',b+'#print axioms runCost\n\ndef recovered')
    body['model.Bridge.Batch']=s
