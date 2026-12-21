import d1inst.Blocks
noncomputable section
namespace V2Model.D1Inst.Chain
open V2.Redirect V2.Redirect2 V2.Sound V2.ZK.P15
open V2.Funds.BoundedCollision
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

def dig (a : List ℕ) : Digest24 := fun i => (a.getD i.val 0 : ℕ)

def start (d n : ℕ) : StateM :=
  fun i => if i = 14 then d else if i = 15 then n else 0

def tag (d n : ℕ) := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,d,n]

theorem initial (d n : ℕ) : StateMatches (start d n) (tag d n) := by
  suffices ∀ i : Fin 24, start d n i.val = ((tag d n).getD i.val 0 : ℕ) by
    exact fun i hi => this ⟨i,hi⟩
  intro i
  fin_cases i <;> simp [start,tag]

def reads (f : StateM) (a : List ℕ) :=
  ∀ i : Fin 14, f i.val = ((a.getD i.val 0 : ℕ) : M)

instance (f : StateM) (a : List ℕ) : Decidable (reads f a) := by
  unfold reads
  infer_instance

theorem step {s : StateM} {a m t : List ℕ} (f : StateM)
    (h : StateMatches s a) (u : reads f m) (b : poseidonBlockNat a m = t) :
    StateMatches (blockState s f 11) t := by
  rw [← b]
  exact blockState_eq_poseidonBlockNat h (fun i hi => u ⟨i,hi⟩)

theorem low {s : StateM} {a : List ℕ} (h : StateMatches s a) :
    (fun i : Fin 10 => s i.val) = dig a := by
  funext i
  exact h i.val (by omega)

def ownerMsg (k : Digest24) : StateM := fun i => if h : i < 10 then k ⟨i,h⟩ else 0
def depositMsg (l p : ℕ) : StateM := fun i => if i = 0 then l else if i = 1 then p else 0
def headMsg (pk salt : Digest24) : StateM := fun i =>
  if h : i < 10 then pk ⟨i,h⟩ else if j : i < 14 then salt ⟨i-10,by omega⟩ else 0
def tailMsg (v : ℕ) (salt : Digest24) : StateM := fun i =>
  if h : i < 6 then salt ⟨i+4,by omega⟩ else if i = 6 then v else if i = 7 then 77 else 0

theorem note (pk salt : Digest24) (v : ℕ) {a b m t : List ℕ}
    (x : reads (headMsg pk salt) a) (y : reads (tailMsg v salt) b)
    (u : poseidonBlockNat (tag 0x41530003 22) a = m)
    (w : poseidonBlockNat m b = t) :
    modelPoseidon24Ops.noteCommitment pk (v : M) 77 salt = dig t :=
  low (step _ (step _ (initial _ _) x u) y w)

theorem serial (sk salt : Digest24) {a b m t : List ℕ}
    (x : reads (first (joinInput sk salt)) a) (y : reads (second (joinInput sk salt)) b)
    (u : poseidonBlockNat (tag 0x41530002 20) a = m)
    (w : poseidonBlockNat m b = t) :
    StateMatches (nullifierFinalState sk salt) t :=
  step _ (step _ (initial _ _) x u) y w

def packed (a : List ℕ) : Digest24 :=
  FG.packed fun i => (a.getD i 0 : ℕ)

theorem salt {sk input : Digest24} {s a t : List ℕ} (r : Bool)
    (h : StateMatches (nullifierFinalState sk input) s)
    (x : reads (fun j => if j = 0 then FG.domain r else 0) a)
    (u : poseidonBlockNat s a = t) :
    FG.d1 r sk input = packed t := by
  funext i
  exact step _ h x u (if i.val < 4 then 10+i.val else i.val-4) (by split <;> omega)

#print axioms note
#print axioms serial
#print axioms salt
end V2Model.D1Inst.Chain
