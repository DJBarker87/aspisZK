import Priv.P11.Leaves

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

abbrev Log := Event → Option (Bytes × Digest)
def answer (l : Log) (j : Event) := ((l j).map Prod.snd).getD 0
def replies (l : Log) (i : Fin 8) : Prefix := fun j => answer l (.inr (i,j))
def root (l : Log) (i : Fin 8) (t : Fin 3) :=
  answer l (.inl ((i,t),⟨0,by decide⟩))
def challenges (x : Prefix) := (parts (x ∘ number)).1

def earliest {n : ℕ} (p : Fin (n+1) → Prop) :=
  let s := Finset.univ.filter p
  if h : s.Nonempty then s.min' h else Fin.last n

variable (e : Fin orderF ≃ F)
def stops (x : Prefix) : Exchange.Strict.Sequential.Stops where
  outside j := earliest fun k => reduce e (x (number (.inl (j,k)))) ∉ Record.excluded
  -- The loop tests completion before each word. If the eighth
  -- word completes the sample, it consumes one more block if available.
  scan := earliest fun k =>
    let s := Finset.univ.filter (fun j : Fin 64 => j.val < 8*k.val+7)
    21 ≤ (s.image (challenges x).1.2).card

structure Coins where
  expansion : Fin 8 → Observer.Expansion
  ok : Fin 8 → Bool
  salt : Forest.Tree → Leaf → Digest

structure Request where
  publicInput : Forest.Derivation.Public
  arithmetic : Arithmetic

variable (c : Request) (w : Coins) (l : Log)

def treeKey (t : Forest.Tree) (v : Vertex) : Bytes :=
  match Forest.Derivation.Extended.vertex.symm v with
  | .inl u => [0x10,tag t] ++ List.ofFn
      (leafBytes c.arithmetic (w.expansion t.1) (replies l t.1) t u) ++ octets (w.salt t u)
  | .inr j => branch (answer l (.inl (t,left j))) (answer l (.inl (t,right j)))

def words (i : Fin 8) (r n : ℕ) : Bytes :=
  (List.ofFn fun j : Fin n => le32
    (c.arithmetic.body (w.expansion i) (replies l i) r j.val).val).flatten

def body (i : Fin 8) (r n : ℕ) : Bytes :=
  if r = 4 then octets (root l i 1)
  else if r = 31 then List.replicate 40 0
  else if r = 33 then octets (root l i 2) ++ words c w l i r 60
  else words c w l i r (n/4)

def transcript (i : Fin 8) (j : Fin 245) : Option Bytes :=
  let x := replies l i
  let s := stops e x
  let v := if h : j.val = 0 then root l i 0 else
    x ⟨parentAt s j.val,(backwards s _ h).trans j.isLt⟩
  match operation s j.val with
  | .start => some (initialKey c.publicInput ++ octets v)
  | .reseedAt => some (reseed ++ octets v)
  | .readAt tail => some (octets v ++ tail)
  | .absorb r => (shape r).map fun (tag,n) =>
      octets v ++ [0,(160+r).toUInt8] ++ tag ++ le32 n ++ body c w l i r n
  | .skip => none

def verdict (i : Fin 8) := StrictRank.check e Trial.Domain.node (challenges (replies l i))

def live (i : Fin 8) :=
  (w.ok i = true) ∧ ∀ j < i, w.ok j = true ∧ (verdict e l j).isLeft

def needed (i : Fin 8) (t : ℕ) :=
  live e w l i ∧
    (∀ j : Fin 3, 99+16*j.val ≤ t → ∃ k : Fin 16,
      reduce e (replies l i (number (.inl (j,k)))) ∉ Record.excluded) ∧
    (131 ≤ t → circles e (challenges (replies l i)).1.1 ≠ none) ∧
    (221 ≤ t → chooseSet (challenges (replies l i)).1.2 ≠ none) ∧
    (224 ≤ t → verdict e l i = .inr (some (challenges (replies l i))))

def next : Event → Option Bytes
  | .inl (t,v) => if needed e w l t.1 (if t.2 = 2 then 200 else 0)
      then some (treeKey c w l t v) else none
  | .inr (i,j) => if needed e w l i j.val then transcript e c w l i j else none

def record (j : Event) (k : Option Bytes) (v : Digest) : Log :=
  Function.update l j (k.map fun b => (b,v))

theorem parent (t : Forest.Tree) (j : Parent) :
    treeKey c w l t (Forest.Derivation.Extended.vertex (.inr j)) =
      branch (answer l (.inl (t,left j))) (answer l (.inl (t,right j))) := by
  rw [treeKey,Equiv.symm_apply_apply]

#print axioms stops
#print axioms transcript
#print axioms parent
#print axioms next
end V2.ZK.Campaign.Seeded.Online
