import b3model.Bridge

noncomputable section
namespace V2Model.B3Replay.Check
open V2.Sound V2.Sound.IOP V2.ZK.P15 V2Model.B3
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

-- Two rounds per checkpoint keep the kernel work local to one short list.
theorem rounds
    {init abs s0 s1 s2 s3a s3b s4a s4b s5a s5b s6a s6b s7 s8 s9 s10 s11 : List ℕ}
    (h0 : externalNat (List.ofFn fun i : Fin 24 =>
      if i.val < 14 then (init.getD i.val 0 + abs.getD i.val 0) % pNat
      else init.getD i.val 0 % pNat) = s0)
    (h1 : fullNat 1 (fullNat 0 s0) = s1)
    (h2 : fullNat 3 (fullNat 2 s1) = s2)
    (h3a : partialNat 1 (partialNat 0 s2) = s3a)
    (h3b : partialNat 3 (partialNat 2 s3a) = s3b)
    (h4a : partialNat 5 (partialNat 4 s3b) = s4a)
    (h4b : partialNat 7 (partialNat 6 s4a) = s4b)
    (h5a : partialNat 9 (partialNat 8 s4b) = s5a)
    (h5b : partialNat 11 (partialNat 10 s5a) = s5b)
    (h6a : partialNat 13 (partialNat 12 s5b) = s6a)
    (h6b : partialNat 15 (partialNat 14 s6a) = s6b)
    (h7 : partialNat 17 (partialNat 16 s6b) = s7)
    (h8 : partialNat 19 (partialNat 18 s7) = s8)
    (h9 : partialNat 21 (partialNat 20 s8) = s9)
    (h10 : fullNat 5 (fullNat 4 s9) = s10)
    (h11 : fullNat 7 (fullNat 6 s10) = s11) :
    poseidonBlockNat init abs = s11 := by
  unfold poseidonBlockNat
  dsimp only
  rw [h0, h1, h2, h3a, h3b, h4a, h4b, h5a, h5b, h6a, h6b, h7, h8, h9, h10, h11]

def dig (l : List ℕ) : Digest24 := fun i => (l.getD i.val 0 : M)

theorem checked {s a : StateM} {x y z : List ℕ}
    (init : ∀ i : Fin 24, s i.val = (x.getD i.val 0 : M))
    (msg : ∀ i : Fin 14, a i.val = (y.getD i.val 0 : M))
    (eq : poseidonBlockNat x y = z) : StateMatches (blockState s a 11) z :=
  eq ▸ blockState_eq_poseidonBlockNat (fun i h => init ⟨i,h⟩) (fun i h => msg ⟨i,h⟩)

theorem nextBlock {s a : StateM} {x y z : List ℕ}
    (init : StateMatches s x)
    (msg : ∀ i : Fin 14, a i.val = (y.getD i.val 0 : M))
    (eq : poseidonBlockNat x y = z) : StateMatches (blockState s a 11) z :=
  checked (fun i => init _ i.isLt) msg eq

theorem headEq {s : StateM} {x : List ℕ} (h : StateMatches s x) :
    (fun i : Fin 10 => s i.val) = dig x :=
  funext fun i => h i.val (by omega)

def initNote : StateM := fun i => if i = 14 then 0x41530003 else if i = 15 then 22 else 0
def firstNote (pk salt : Digest24) : StateM := fun i =>
  if h : i < 10 then pk ⟨i,h⟩ else if h : i < 14 then salt ⟨i-10,by omega⟩ else 0
def lastNote (v asset : M) (salt : Digest24) : StateM := fun i =>
  if h : i < 6 then salt ⟨i+4,by omega⟩ else if i = 6 then v else if i = 7 then asset else 0

def nodeInit (o : Option Bool) (l r : Digest24) : StateM := fun i =>
  if h : i < 10 then l ⟨i,h⟩ else if h : i < 20 then r ⟨i-10,by omega⟩ else
    match o with
    | some bit => Payment.suffixB3 4 (bitWord bit) i
    | none => if i = 23 then 0x41531005 else 0

theorem step {o : Bool} {d : ℕ} {w : Fin (d+1) → Bool × Digest24}
    {l prev : Digest24} {out : List ℕ}
    (prior : B3.fold o l d (fun i => w i.castSucc) = prev)
    (hash : StateMatches (blockState (nodeInit (if d = 0 then some o else none)
      (if (w (Fin.last d)).1 then (w (Fin.last d)).2 else prev)
      (if (w (Fin.last d)).1 then prev else (w (Fin.last d)).2)) (fun _ => 0) 11) out) :
    B3.fold o l (d+1) w = dig out := by
  rw [B3.fold]
  rw [prior]
  by_cases hd : d = 0 <;> cases hb : (w (Fin.last d)).1 <;>
    simp only [Fin.last] at hb hash ⊢ <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, merkleStep] at hash ⊢ <;> simp only [hd, ↓reduceIte] at hash ⊢ <;>
    exact headEq hash

#print axioms rounds
#print axioms checked
#print axioms step
end V2Model.B3Replay.Check
