import Priv.P9.Sequence
import Priv.P11.Online
import P10.Merkle

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open Sound Sound.RO Sound.RO.Exchange Sound.RO.Exchange.Strict.Run
open Hybrid Hybrid.Lazy Honest
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048

local instance : NeZero (2*N-1) := ⟨by decide⟩
variable (l : Log) (i : Fin 8)
def keyAt (j : Event) : Bytes := ((l j).map Prod.fst).getD []

/-- The scan stores each newly seen index at the far end of the
remaining vector. Reverse the vector for serialisation. -/
def indices (j : Fin 21) : Line₁ := Trial.Lines.sequence (challenges (replies l i)) j.rev

theorem covers (s : Sample) (hs : chooseSet (challenges (replies l i)).1.2 = some s)
    (u : Line₁) : u ∈ s.val ↔ ∃ j, indices l i j = u := by
  rw [Trial.Lines.exactSet _ s hs]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j.rev,by rw [indices,Fin.rev_rev]⟩
  · rintro ⟨j,rfl⟩
    exact ⟨j.rev,rfl⟩

def heap (t : Fin 3) (k : ℕ) :=
  keyAt l (.inl ((i,t),Fin.ofNat (2*N-1) (k-1)))

def dataAt (j : Fin 21) (t : Fin 3) :=
  (heap l i t (N + location t (indices l i j))).drop 2

def opening (j : Fin 21) : Bytes :=
  let a := dataAt l i j 0
  let b := dataAt l i j 1
  a.take 512 ++ b.take 160 ++ a.drop 512 ++ b.drop 160 ++ dataAt l i j 2

/-- A disclosed parent key contains the missing child at offset 2 or 34. -/
def layer (t : Fin 3) : Layers := fun n j =>
  let parent := N / 2^(n+1) + j/2
  digest (heap l i t parent) (2+32*(j%2))

def missing (t : Fin 3) :=
  siblings (fun j => location t (indices l i j)) (layer l i t)

def pad (t : Fin 3) (n : ℕ) :=
  let u := missing l i t
  u ++ List.replicate (32*n-u.length) 0

def hintsAt (j : Fin 21) :=
  (List.ofFn fun k : Fin 5 => le32 ((divisor (indices l i j) k)⁻¹).val).flatten

def frame (j offset : ℕ) :=
  (keyAt l (.inr (i,Fin.ofNat 245 j))).drop offset

def semantic := (List.range 28).flatMap fun r => frame l i (1+3*r) 34
def folding := [133,193,196,200,204].flatMap fun j => frame l i j 38
def certificate := (List.range 6).flatMap fun r => frame l i (227+3*r) 38

def headerBytes := "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0

def encode := headerBytes ++ octets (root l i 0) ++ semantic l i ++ folding l i ++
  (List.ofFn (opening l i)).flatten ++ pad l i 0 347 ++ pad l i 1 347 ++ pad l i 2 307 ++
  certificate l i ++ (List.ofFn (hintsAt l i)).flatten

theorem lengthOf {n : ℕ} (f : Fin n → Bytes) (d : ℕ) (h : ∀ j, (f j).length = d) :
    (List.ofFn f).flatten.length = n*d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,h,ih _ (fun j => h j.succ)]
    rw [Nat.succ_mul,add_comm]

theorem padding (t : Fin 3) (n : ℕ) (h : (missing l i t).length ≤ 32*n) :
    (pad l i t n).length = 32*n := by
  rw [pad,List.length_append,List.length_replicate]
  omega

theorem size (sem : (semantic l i).length = 7992) (fold : (folding l i).length = 4912)
    (cert : (certificate l i).length = 480)
    (a : ∀ j, (dataAt l i j 0).length = 544)
    (b : ∀ j, (dataAt l i j 1).length = 192)
    (c : ∀ j, (dataAt l i j 2).length = 192)
    (m : (missing l i 0).length ≤ 32*347) (n : (missing l i 1).length ≤ 32*347)
    (p : (missing l i 2).length ≤ 32*307) : (encode l i).length = 65372 := by
  have leaf (j) : (opening l i j).length = 928 := by
    simp only [opening,List.length_append,List.length_take,List.length_drop,a,b,c]
    decide
  have hint (j) : (hintsAt l i j).length = 20 :=
    by unfold hintsAt; apply lengthOf _ 4; intro; rfl
  have hd : headerBytes.length = 16 := by decide
  simp only [encode,List.length_append,hd,octets,List.length_ofFn,sem,fold,cert,
    lengthOf _ _ leaf,lengthOf _ _ hint,padding _ _ _ _ m,padding _ _ _ _ n,padding _ _ _ _ p]

inductive Result where
  | failedSeed | failedScan | exhausted
  | proof (attempt : Fin 8) (bytes : Bytes)

def serialise : Outcome → Result
  | .failedSeed => .failedSeed
  | .failedScan => .failedScan
  | .exhausted => .exhausted
  | .published j _ paths => .proof j (encode paths j)

#print axioms covers
#print axioms layer
#print axioms encode
#print axioms lengthOf
#print axioms padding
#print axioms size
#print axioms serialise
end V2.ZK.Campaign.Seeded.Online.Wire
