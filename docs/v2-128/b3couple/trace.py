"""Construct a withdrawal for each key, specialising the symbolic Poseidon lemmas."""
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
TEMPLATE=HERE.parent/'lean436/Priv/P15/NonVacuity.lean'
def part(a,b):
    return ''.join(TEMPLATE.read_text().splitlines(keepends=True)[a-1:b])

pre="""noncomputable section
namespace V2Model.B3.Build
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK5 V2.ZK5.Concrete
open V2.ZK.P15 (StateM externalM fullM partialRoundM quadFill quadNext pairNext blockState blockRowM)
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
variable (K : Payment.Digest)
"""
end="\nend V2Model.B3.Build\n"
def adapt(s):
    s=s.replace("V2.Referee.Sound.probeGeometry","V2.Sound.Geom.v2Geometry").replace("private ","")
    s=re.sub(r'\b(187|50|87)\b',lambda a:{"187":"137","50":"0","87":"37"}[a[0]],s)
    return re.sub(r'Payment\.(payment|initial|lanes|relation|edge|edges|enabled|pattern)\b',
        lambda a:"Payment."+("base" if a[1]=="relation" else a[1])+"B3",s)

def keyed(s):
    # Apply the symbolic key in expressions, leaving rewrite lists and
    # unfolding names referring to the declarations themselves.
    names="wSk wPk wAbs1 wOut1 wOut2 wAbs25 wOut25 wOut26 wOut29 wAbs30 wOut30 wAbs31 wOut31 wMerkleHash wAfter0 wAppHash wBlockInit wBlockAbs wTraceRaw wTraceLog wData wStmt"
    pat=r'\b('+'|'.join(names.split())+r')\b'
    def line(t):
        if 'unfold ' in t or 'irreducible]' in t: return t
        t=re.sub(pat,lambda a:a[0] if t[:a.start()].endswith(('def ','abbrev ')) or
            t[a.end():].startswith((',',']')) and ('simp' in t or t[:a.start()].strip().endswith(',')) else '('+a[0]+' K)',t)
        return t
    return '\n'.join(map(line,s.split('\n')))

def files():
    yield "Poseidon", "import Couple.Payment\n"+pre+adapt(part(49,100)+part(138,139)+part(147,435))+"""
#print axioms blockRowM_poseidon
#print axioms poseidon_state_congr
"""+end
    s="""def inputSalt := V2Model.v2FaerieSaltSpec.depositSalt 0 0
def wSk : StateM := fun c => if h : c < 10 then K ⟨c,h⟩ else 0
"""+part(438,441)+"""
def wAbs1 : StateM := fun c =>
  if c < 10 then wPk c else if h : c < 14 then inputSalt ⟨c-10,by omega⟩ else 0
def wOut1 : StateM := blockState wInit1 wAbs1 11
def wAbs2 : StateM := fun c =>
  if h : c < 6 then inputSalt ⟨c+4,by omega⟩ else if c = 6 then 137 else if c = 7 then 1 else 0
def wOut2 : StateM := blockState wOut1 wAbs2 11
def wInit25 := V2.Redirect.initial25
def wAbs25 := fun (c : ℕ) => if c < 10 then wSk c else if h : c < 14 then inputSalt ⟨c-10,by omega⟩ else 0
def wOut25 : StateM := blockState wInit25 wAbs25 11
def wAbs26 : StateM := fun c => if h : c < 6 then inputSalt ⟨c+4,by omega⟩ else 0
def wOut26 : StateM := blockState wOut25 wAbs26 11
def wAbs29 : StateM := fun c => if c = 0 then FG.domain false else 0
def wOut29 : StateM := blockState wOut26 wAbs29 11
def wAbs30 : StateM := fun c => if c < 10 then wPk c else if c < 14 then wOut29 c else 0
def wOut30 : StateM := blockState wInit1 wAbs30 11
def wAbs31 : StateM := fun c =>
  if c < 6 then wOut29 c else if c = 7 then 1 else 0
def wOut31 : StateM := blockState wOut30 wAbs31 11
def pairInit : StateM := fun c => if c = 23 then 0x41531006 else 0
"""+part(460,587)+part(594,594)
    s=s.replace('blockState (wNodeInit 0) (wDigestAbs (wMerkleHash m))','blockState (if m = 0 then pairInit else wNodeInit 0) (wDigestAbs (wMerkleHash m))')
    s=s.replace('blockState (wNodeInit 0) (wDigestAbs wOut31)','blockState pairInit (wDigestAbs wOut31)')
    s=s.replace('b < 25 then wNodeInit 0','b < 25 then (if b = 4 then pairInit else wNodeInit 0)').replace('b = 33 then wNodeInit 0','b = 33 then pairInit')
    s=s.replace('b - 33))\n  else 0','b - 33))\n  else if b = 29 then wAbs29 else 0').replace('b < 57 then wNodeInit 0\n  else 0','b < 57 then wNodeInit 0\n  else if b = 29 then wOut26 else 0')
    s=keyed(adapt(s)).replace('(wMerkleHash K) m)','wMerkleHash m)').replace('(wAppHash K) level)','wAppHash level)')
    s=s.replace('unfold Payment.carry wData; decide','change ((List.range 20).find? fun j => !(Nat.testBit 0 j)).getD 20 = 0; decide')
    s=s.replace("by decide","by first | decide | (simp only [wData]; decide)")
    yield "Trace","import Couple.Poseidon\n"+pre+s+"\n#print axioms wData_validPublic\n"+end
    s=adapt(part(598,678)).replace('↓reduceIte]'+ '\n  rfl','↓reduceIte]\n  exact V2.ZK.P15.ringHom_eq_algebraMap _ _',1)
    s=keyed(s).replace('rw [wCell_eq ','rw [wCell_eq K ').replace(', wCell_block_eq ',', wCell_block_eq K ')
    yield "Cells","import Couple.Trace\n"+pre+"attribute [local irreducible] externalM fullM partialRoundM\n"+s+"\n#print axioms poseidon_zero\n"+end
    s=part(679,687).replace('by unfold Payment.carry wStmt wData; decide','by change ((List.range 20).find? fun j => !(Nat.testBit 0 j)).getD 20 = 0; decide')+"""
    by_cases hocc : r = 1017
    · subst r
      simp only [ite_true, Payment.occB3, wCell_eq K 1017 0 (by decide) (by decide),
        wCell_eq K 1017 1 (by decide) (by decide)]
      simp [wTraceRaw]
    · rw [if_neg hocc]
      by_cases hm0 : r % 16 = 0
      · rw [if_pos hm0]
        unfold Payment.initial
        by_cases hnode : Payment.node (r / 16)
        · rw [if_pos hnode]
          split
          · rfl
          · rename_i he
            have hb57 : r / 16 < 57 := by unfold Payment.node at hnode; omega
            have hr_eq : r = 16 * (r / 16) + 0 := by omega
            rw [hr_eq, wCell_block_eq K _ _ _ hb57 (by decide) (by omega),
              blockRowM_lt24 _ _ 0 (by decide) i hi24, blockState_zero,
              show (16 * (r / 16) + 0) / 16 = r / 16 by omega]
            apply sub_eq_zero.mpr
            apply congrArg (algebraMap M F)
            have hf : wStmt.transfer = false := rfl
            rw [hf] at he
            unfold Payment.node at hnode
            simp only [Payment.outputBit, hf, Bool.false_eq_true, and_false, ↓reduceIte]
            exact node_init K _ _ hnode he
"""+part(746,801)
    s=s[:s.index('        have habs')] + """
        have habs : wBlockAbs (r / 16) (i - 24) = Payment.domainWordB3 wStmt (r/16) (i-24) := by
          exact absorb K _ _ hb57 hge
        rw [habs, show (16 * (r / 16) + 12) / 16 = r / 16 by omega, sub_self]
""" + part(848,1145)
    s=s.replace('          by_cases hfn','        · rw [if_neg hnode]\n          by_cases hfn',1)
    s=s.replace('Payment.fixed','Payment.fixedB3',2).replace('unfold Payment.fixed Payment.note wStmt','unfold Payment.fixedB3 Payment.note wStmt')
    s=s.replace('r / 16 = 29 ∨ ','').replace('h | h | h | h | h | h | h | h | h','h | h | h | h | h | h | h | h')
    s=s.replace('simp only [wBlockInit, wInit0,','simp only [wBlockInit, V2.Redirect.initial25, wInit0,')
    s=s.replace('show (3 : ℕ) ≠ 25','show (3 : ℕ) ≠ 29 by decide, show (27 : ℕ) ≠ 29 by decide, show (28 : ℕ) ≠ 29 by decide, show (32 : ℕ) ≠ 29 by decide, show (3 : ℕ) ≠ 25')
    s=re.sub(r'\b(wCell_eq|wCell_block_eq|poseidon_zero|payment_zero) (?!K|\()',r'\1 K ',s)
    s=s.replace('wCell_eq (r +','wCell_eq K (r +').replace('wCell_block_eq (r /','wCell_block_eq K (r /').replace('payment_zero (Payment','payment_zero K (Payment').replace('poseidon_zero (Payment','poseidon_zero K (Payment')
    s=keyed(adapt(s))
    yield "Sparse",(HERE/"Sparse.lean").read_text()
    yield "Lanes","import Couple.Sparse\n"+pre+"attribute [local irreducible] externalM fullM partialRoundM\n"+s+"\n#print axioms wTraceLog_lanes\n"+end
    s=part(1147,1228)
    s=s.replace("wBlockInit (4 + m') = wNodeInit 0","wBlockInit (4 + m') = (if m' = 0 then pairInit else wNodeInit 0)")
    s=s.replace("      have hba : wBlockAbs (4", "        simp\n      have hba : wBlockAbs (4")
    s=s.replace("      rw [hbi, hba]; rfl\n\n","      rw [hbi, hba, wMerkleHash, if_neg (show m' ≠ 0 by omega)]\n\n")
    s+=part(1229,1236)+"""
    Payment.pattern (Payment.ordered V2.Sound.Geom.v2Geometry wTraceLog) k (Payment.edge k).src =
    Payment.pattern (Payment.ordered V2.Sound.Geom.v2Geometry wTraceLog) k (Payment.edge k).dst := by
  obtain ⟨hw, hsr, hdr, hcells⟩ := h
  unfold Payment.pattern
  rw [hw]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < (Payment.edge k).src.width := by rw [hw]; exact Finset.mem_range.mp hj
  obtain ⟨hs27, hd27, hraw⟩ := hcells j hjlt
  rw [wCell_eq K _ _ hsr hs27, wCell_eq K _ _ hdr hd27, hraw]

"""
    s=s.replace("(h : Payment.enabled wStmt k = true →","(h :")
    s+=part(1257,1282).replace("= 133","= 138").replace("wBlockInit (merkleBlk m) = wNodeInit 0","wBlockInit (merkleBlk m) = if m = 0 then pairInit else wNodeInit 0").replace("  · unfold wBlockInit\n    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg","    simp\n  · rw [if_neg (show m ≠ 0 by omega)]\n    unfold wBlockInit\n    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg")
    s+="""
theorem copies (k : Link) (hen : Payment.enabled wStmt k = true) :
    Payment.pattern (Payment.ordered V2.Sound.Geom.v2Geometry wTraceLog) k (Payment.edge k).src =
    Payment.pattern (Payment.ordered V2.Sound.Geom.v2Geometry wTraceLog) k (Payment.edge k).dst := by
  apply difference_zero_of_cells
  by_cases endLinks : 132 ≤ k.val
  · obtain ⟨kf, rfl⟩ : ∃ j : Fin 6, k = ⟨132+j.val, by omega⟩ :=
      ⟨⟨k.val-132,by omega⟩, Fin.ext (by dsimp; omega)⟩
    fin_cases kf <;> simp only [Payment.edge, Payment.edges, List.getElem_cons_zero, List.getElem_cons_succ] at hen ⊢
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      change wTraceRaw (16*26+11) (0+j) = wTraceRaw (16*29) (0+j)
      rw [zero_add,wTraceRaw_block_out 26 j (by decide) hj,wTraceRaw_block_init 29 j (by decide) hj]
      rfl
    · exact absurd hen (by change false = true → False; decide)
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      change wTraceRaw (16*29+11) (10+j) = wTraceRaw (16*30+12) (10+j)
      rw [wTraceRaw_block_out 29 (10+j) (by decide) (by omega),wTraceRaw_block_abs 30 (10+j) (by decide) (by omega)]
      simp [wBlockInit,wBlockAbs,wAbs30,wOut29,show 10+j < 14 by omega]
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      change wTraceRaw (16*29+11) (0+j) = wTraceRaw (16*31+12) (0+j)
      rw [zero_add,wTraceRaw_block_out 29 j (by decide) (by omega),wTraceRaw_block_abs 31 j (by decide) (by omega)]
      simp [wBlockInit,wBlockAbs,wAbs31,wOut29,hj]
    · exact absurd hen (by change false = true → False; decide)
    · exact absurd hen (by change false = true → False; decide)
"""+part(1287,1345).replace('k.val < 21','k.val < 20').replace('Fin 21','Fin 20')+"""
    · refine ⟨trivial, by decide, by decide, fun j hj => ⟨by omega, by omega, ?_⟩⟩
      have hj0 : j = 0 := by omega
      subst hj0
      change wTraceRaw (16*4) 22 = wTraceRaw 1017 0
      rw [wTraceRaw_block_init 4 22 (by decide) (by decide)]
      rfl
"""+part(1350,1353)+part(1355,1358)+part(1354,1354)+part(1363,1460)
    s=s.replace('absurd hen (by decide)','absurd hen (by change false = true → False; decide)').replace('k.val < 61','k.val < 60')
    s=re.sub(r'\b(61|62|63)(?= (?:\+ 3|\)))',lambda a:str(int(a[0])-1),s)
    s=re.sub(r'\b(21|22)(?= (?:\+ 2))',lambda a:str(int(a[0])-1),s).replace('k.val - 21','k.val - 20').replace('k.val - 61','k.val - 60')
    s=s.replace('rw [hsrc]; simp [wNodeInit,','rw [hsrc]; split <;> simp [pairInit,wNodeInit, show 10+j ≠ 23 by omega,')
    s=re.sub(r'\b(wTraceRaw_block_\w+|wTraceRaw_prevBlk_out|wBlockInit_merkleBlk|wBlockAbs_merkleBlk) (?!\(\w+ [c:]|\(m :)',r'\1 K ',s)
    s=s.replace('Link)', 'LinkB3)').replace('apply difference_zero_of_cells','apply difference_zero_of_cells K')
    s=keyed(adapt(s))
    s=s.replace("132+j.val, by omega","132+j.val, Nat.add_lt_add_left j.isLt 132")
    s=s.replace("  split_ifs with h21\n  · unfold wBlockInit","  by_cases h21 : m < 21\n  · rw [if_pos h21]\n    unfold wBlockInit",1)
    s=s.replace("  · rw [if_neg (show m ≠ 0", "  · rw [if_neg h21, if_neg (show m ≠ 0")
    s=s.replace("show 10 + j < 14 by omega]","show 10 + j < 14 by omega]\n      rfl").replace("wAbs26, hj]","wAbs26, hj]\n      rfl")
    yield "Copies","import Couple.Cells\n"+pre+"attribute [local irreducible] externalM fullM partialRoundM\n"+s+"\n#print axioms copies\n"+end
    yield "Total",(HERE/"Total.lean").read_text()
    yield "Normal","import Couple.Total\nimport Couple.Priv.P15.FreeDisjoint\n"+pre+"""
open V2.ZK5.P15 V2.ZK5.Campaign.Seeded.Online.Wire.Attempted
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint
"""+keyed(part(1465,1508))+"\n#print axioms wTraceCoeff_normal\n"+end
