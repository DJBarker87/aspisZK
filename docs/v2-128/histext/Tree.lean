import joint.Limits

noncomputable section
namespace V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open V2.Funds.MerkleForest24

abbrev Bits (d : ℕ) := Fin d → Bool
def extend {d : ℕ} (b : Bits d) (top : Bool) : Bits (d+1) :=
  Fin.lastCases top b

def root : (d : ℕ) → (Bits d → Option Child) → Digest24
  | 0, f => historical (f Fin.elim0)
  | d+1, f => nodeHash (root d fun b => f (extend b false))
      (root d fun b => f (extend b true))

/-- Derive the siblings from the checkpoint, reading the high bit first. -/
def branch : (d : ℕ) → (Bits d → Option Child) → Bits d → B3.Path d
  | 0, _, _ => Fin.elim0
  | d+1, f, b =>
    let side := b (Fin.last d)
    let sibling := root d (fun w => f (extend w (!side)))
    Fin.lastCases (side,sibling)
      (branch d (fun w => f (extend w side)) (fun i => b i.castSucc))

theorem walk (d : ℕ) (f : Bits d → Option Child) (b : Bits d) :
    (∀ i, (branch d f b i).1 = b i) ∧
    merklePathFold nodeHash (historical (f b)) d (branch d f b) = root d f := by
  induction d with
  | zero => rw [Subsingleton.elim b (Fin.elim0 : Bits 0)]; exact ⟨fun i => i.elim0,rfl⟩
  | succ d ih =>
    let lo : Bits d := fun i => b i.castSucc
    let top := b (Fin.last d)
    have back : extend lo top = b := by
      funext i
      cases i using Fin.lastCases <;> simp [extend,lo,top]
    obtain ⟨dir,folded⟩ := ih (fun w => f (extend w top)) lo
    rw [back] at folded
    constructor
    · intro i
      cases i using Fin.lastCases
      · simp [branch]
      · simp only [branch,Fin.lastCases_castSucc]
        exact dir _
    · rw [merklePathFold,root]
      simp only [branch,Fin.lastCases_castSucc]
      rw [folded]
      unfold top
      rw [show (⟨d,Nat.lt_succ_self d⟩ : Fin (d+1)) = Fin.last d from rfl,Fin.lastCases_last]
      cases b (Fin.last d) <;> rfl

def number {d : ℕ} (b : Bits d) : ℕ := ∑ i, if b i then 2^i.val else 0

def lane (b : Bits 23) : Fin 8 :=
  ⟨number (d := 3) (fun i => b ⟨20+i.val,by omega⟩) % 8, Nat.mod_lt _ (by decide)⟩
def index (b : Bits 23) : Fin (2^20) :=
  ⟨number (d := 20) (fun i => b ⟨i.val,by omega⟩) % 2^20,Nat.mod_lt _ (by decide)⟩

abbrev Forest := Fin 8 → List Child
def leaves (F : Forest) (b : Bits 23) := (F (lane b))[(index b).val]?
def directions (e : SpendEntryB3) : Bits 23 := fun i => (e.wit.path i.succ).1

def authentic (e : SpendEntryB3) (F : Forest) :=
  ∃ c, leaves F (directions e) = some c ∧ e.wit.pair = c.pair ∧
    ((e.wit.path 0).1 = true → c.pair.secondOccupied = true) ∧
    c.pair.selectedCommitment (e.wit.path 0).1 =
      inputCommitmentB3 modelPoseidon24Ops e.pub e.wit

/-- Both sides have a computed child. An empty position has digest zero. -/
structure Comparison where
  current : Child
  earlier : Option Child
  submitted : B3.Path 23
  stored : B3.Path 23

def Comparison.node (a : Comparison) :=
  (∀ i, (a.submitted i).1 = (a.stored i).1) ∧
  merklePathFold nodeHash a.current.pair.hash 23 a.submitted =
    merklePathFold nodeHash (historical a.earlier) 23 a.stored ∧
  a.current.pair.hash ≠ historical a.earlier

theorem nodeCollision {a : Comparison} (h : a.node) :
    NodeCollision (some a.current) a.earlier :=
  (B3.compare (some a.current) a.earlier (d := 23) le_rfl a.submitted a.stored h.1 h.2.1).resolve_right h.2.2

def examine (e : SpendEntryB3) (h : Spend e.pub e.wit) (F : Forest) : Comparison :=
  ⟨extracted h,leaves F (directions e),fun i => e.wit.path i.succ,
    branch 23 (leaves F) (directions e)⟩

def Comparison.pair (a : Comparison) := a.earlier.map fun c => (a.current,c)

theorem check (e : SpendEntryB3) (h : Spend e.pub e.wit) (F : Forest)
    (anchor : e.pub.anchorRoot = root 23 (leaves F)) :
    let a := examine e h F
    authentic e F ∨ a.node ∨ PairLeafZeroPreimage a.current ∨
      ∃ p, a.pair = some p ∧ PairLeafCR p := by
  intro a
  obtain ⟨dir,path⟩ := walk 23 (leaves F) (directions e)
  have eq := h.1.anchorEq.trans (anchor.trans path.symm)
  rw [shift _ _ 23,pairLevel h] at eq
  by_cases same : a.current.pair.hash = historical a.earlier
  · rcases identify h a.earlier same with zero | ⟨c,hc,bad|good⟩
    · exact .inr (.inr (.inl zero))
    · exact .inr (.inr (.inr ⟨(a.current,c),by simp [Comparison.pair,hc],bad⟩))
    · exact .inl ⟨c,hc,good⟩
  · exact .inr (.inl ⟨fun i => (dir i).symm,eq,same⟩)

#print axioms walk
#print axioms nodeCollision
#print axioms check
end V2Model.B3.Hist
