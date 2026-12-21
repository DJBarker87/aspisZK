import fgred.Game

noncomputable section
namespace V2Model.FG
open V2.Redirect V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Chain
open Capacity

abbrev Tail := Fin 6 → M
abbrev Head := Fin 4 → M
/-- Lane groups 0..5, 14..19, 6..9, 10..13, 20..23. -/
abbrev Rest := Head × Head × Head
abbrev W := Tail × Tail × Rest
abbrev Visible := Tail × Rest

inductive Stage where
  | owner | mid | serial | change | recipient | commit
  deriving DecidableEq

instance : Fintype Stage := ⟨{.owner,.mid,.serial,.change,.recipient,.commit}, by
  intro t; cases t <;> simp⟩
open Stage

abbrev Index (n : ℕ) := Fin n × Stage
abbrev Slot (n : ℕ) := Fin n ⊕ Index n
abbrev Tape (n : ℕ) := Slot n → Tail
abbrev View (n : ℕ) := Index n → Visible
abbrev Key (n : ℕ) := Fin n → Tail
abbrev Oracle := Equiv.Perm W

variable {n : ℕ}

def answer (v : View n) (h : Tape n) (j : Index n) : W :=
  if j.2 = change then (h (.inr j), v j) else ((v j).1,h (.inr j),(v j).2)

def recover (j : Index n) (w : W) : Tail × Visible :=
  if j.2 = change then w else (w.2.1,w.1,w.2.2)

theorem read (v : View n) (h : Tape n) (j : Index n) :
    recover j (answer v h j) = (h (.inr j), v j) := by
  simp only [answer,recover]
  split <;> rfl

def keys (h : Tape n) : Key n := fun i => h (.inl i)

theorem decode (v w : View n) (h g : Tape n) (e : keys h = keys g)
    (b : answer v h = answer w g) : v = w ∧ h = g := by
  have both (i : Index n) := Prod.mk.inj
    ((read v h i).symm.trans ((congrArg (recover i) (congrFun b i)).trans (read w g i)))
  exact ⟨funext fun i => (both i).2,funext fun i => by
    cases i with
    | inl j => exact congrFun e j
    | inr j => exact (both j).1⟩

def tag (d len : M) : Tail := fun i => if i = 0 then d else if i = 1 then len else 0
def addTag (a : Tail) (d : M) : Tail := fun i => if i = 0 then a i + d else a i
def note (pk : Visible) (head : Head) : W :=
  (pk.1,tag 0x41530003 22,pk.2.1,head,0)

structure Setup (n : ℕ) where
  lane : Fin 8
  index : Fin (2^20)
  asset : M
  suffix : Fin n → Head
  finalOwner : Visible

def as2d (s : Setup n) : W :=
  (tag s.lane.val s.index.val,tag 0x41530006 2,0)

/-- The wallet spends the previous change with the next independent key. -/
def nextOwner (s : Setup n) (v : View n) (i : Fin n) : Visible :=
  if h : i.val+1 < n then v (⟨i.val+1,h⟩,owner) else s.finalOwner

def firstNote (s : Setup n) (v : View n) (i : Fin n) : W :=
  note (nextOwner s v i) (v (i,change)).2.2.1

def depositSalt (w : W) : Head × Tail :=
  (fun j => w.1 ⟨j.val,j.isLt.trans (by decide)⟩,
   fun j => if l : j.val < 2 then w.1 ⟨j.val+4,by omega⟩ else w.2.2.1 ⟨j.val-2,by omega⟩)

structure Public (n : ℕ) where
  dep : W
  base : Fin n → W
  amount : Fin n → M
  target : Fin n
  guess : Tail
  calls : List (Row W)

def prior (p : Public n) (v : View n) (h : Tape n) (i : Fin n) : Head × Tail :=
  if a : i.val = 0 then depositSalt p.dep else
    let j : Index n := (⟨i.val-1,by omega⟩,change)
    ((v j).2.2.1,h (.inr j))

def absorb (w : W) (value asset : M) : Rest :=
  (fun j => w.2.2.1 j + (if j = 0 then value else if j = 1 then asset else 0),
    w.2.2.2)

/-- Public data include the nullifier, both output commitments, the entire
recipient salt and even the first four limbs of each change salt. -/
def request (s : Setup n) (v : View n) (p : Public n) (h : Tape n) : Index n → W
  | (i,owner) => (keys h i,tag 0x41530001 10,s.suffix i,0,0)
  | (i,mid) => (keys h i,tag 0x41530002 20,s.suffix i,(prior p v h i).1,0)
  | (i,serial) => ((v (i,mid)).1 + (prior p v h i).2,h (.inr (i,mid)),(v (i,mid)).2)
  | (i,change) => (addTag (v (i,serial)).1 (domain false),h (.inr (i,serial)),(v (i,serial)).2)
  | (i,recipient) => (addTag (v (i,serial)).1 (domain true),h (.inr (i,serial)),(v (i,serial)).2)
  | (i,commit) => ((p.base i).1 + h (.inr (i,change)),(p.base i).2.1,
      absorb (p.base i) (p.amount i) s.asset)

def win (p : Public n) (h : Tape n) := h (.inr (p.target,change)) = p.guess

def order : Index n → ℕ
  | (_,owner) => 0
  | (i,mid) => 5*i.val+1
  | (i,serial) => 5*i.val+2
  | (i,change) => 5*i.val+3
  | (i,recipient) => 5*i.val+4
  | (i,commit) => 5*i.val+5

/-- Only the amount needs a timing condition. The final target and guess
may depend on every reply. All public permutation reads must be logged. -/
structure Client (s : Setup n) where
  play : View n → Oracle → Public n
  deposit : ∀ v π, (play v π).dep = π (as2d s)
  first : ∀ v π i, (play v π).base i = π (firstNote s v i)
  recorded : ∀ v π e, e ∈ (play v π).calls → agrees π e
  stable : ∀ v π ρ, (∀ e ∈ (play v π).calls, agrees ρ e) → play v ρ = play v π
  amounts : ∀ v w π i, (∀ j, order j < order (i,commit) → v j = w j) →
    (play v π).amount i = (play w π).amount i

variable (s : Setup n) (c : Client s)

theorem causal (π : Oracle) (v w : View n) (h g : Tape n) (j : Index n)
    (e : keys h = keys g) (old : ∀ k, order k < order j → answer v h k = answer w g k) :
    request s v (c.play v π) h j = request s w (c.play w π) g j := by
  have prev (k) (l : order k < order j) := Prod.mk.inj
    ((read v h k).symm.trans ((congrArg (recover k) (old k l)).trans (read w g k)))
  have chain (i : Fin n) (b : 5*i.val+1 ≤ order j) :
      prior (c.play v π) v h i = prior (c.play w π) w g i := by
    unfold prior
    split
    · rw [c.deposit,c.deposit]
    · dsimp only
      obtain ⟨a,d⟩ := prev (⟨i.val-1,by omega⟩,change) (by change 5*(i.val-1)+3 < order j; omega)
      rw [a,d]
  rcases j with ⟨i,t⟩
  cases t with
  | owner => simp only [request,e]
  | mid => rw [request,request,e,chain i (by simp [order])]
  | serial =>
    obtain ⟨a,d⟩ := prev (i,mid) (by simp [order])
    rw [request,request,chain i (by simp [order]),a,d]
  | change | recipient =>
    obtain ⟨a,d⟩ := prev (i,serial) (by simp [order])
    rw [request,request,a,d]
  | commit =>
    obtain ⟨a,d⟩ := prev (i,change) (by simp [order])
    have pk : nextOwner s v i = nextOwner s w i := by
      unfold nextOwner
      split
      · exact (prev (_,owner) (by simp [order])).2
      · rfl
    have m := c.amounts v w π i (fun k l => (prev k l).2)
    simp only [request,c.first,firstNote,m,pk,a,d]

def game : Game W (Index n) (Slot n) Tail (View n) (Key n) (Public n) where
  play := c.play
  log := Public.calls
  keys := keys
  x := request s
  y := answer
  win _ := win
  rank := order
  recorded := c.recorded
  stable := c.stable
  causal := causal s c
  decode := decode

#print axioms read
#print axioms decode
#print axioms causal
end Chain
end V2Model.FG
