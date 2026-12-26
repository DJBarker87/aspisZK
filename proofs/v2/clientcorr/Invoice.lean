import Formats

namespace V2.WalletWire
open KeysProof.R13.Identity Codec

/-- Decode exactly two ASCII characters per byte and return the unread suffix. -/
def pairs : Nat → Bytes → Option (Bytes × Bytes)
  | 0,b => some ([],b)
  | n+1,a::b::tail => do
    let x ← normalisePair a b
    let (ys,r) ← pairs n tail
    some (x ++ ys,r)
  | _+1,_ => none

theorem canonicalPairs (n : Nat) (x : Fin n → Octet) (r : Bytes) :
    pairs n ((many hexByte n).put x ++ r) = some ((many hexByte n).put x,r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let y := fun i : Fin n => x i.succ
    let p := (finProdFinEquiv (m := 16) (n := 16)).symm (x 0)
    let zs := (many hexByte n).put y
    change pairs (n+1) (hex p.1 :: hex p.2 :: (zs ++ r)) =
      some (hex p.1 :: hex p.2 :: zs,r)
    rw [pairs,normaliseHex]
    have e : pairs n (zs ++ r) = some (zs,r) := ih y
    rw [e]
    rfl

def header (binding : Seed) : Bytes := [97,110,49,46] ++ (many hexByte 32).put binding ++ [46]

def normalise (binding : Seed) (input : Bytes) : Option Bytes := do
  let (_,a) ← (literal (header binding)).get input
  let (h,b) ← pairs 32 a
  let (_,c) ← (literal [46]).get b
  let (pk,d) ← pairs 1216 c
  if d = [] then some (header binding ++ (h ++ (46 :: pk))) else none

variable (binding : Seed) (ok : PublicKey → Prop) [DecidablePred ok]

def readInvoice (b : Bytes) :=
  (normalise binding b).bind (invoice binding ok).parse

theorem invoiceAccept (b : Bytes) (v) : readInvoice binding ok b = some v ↔
    normalise binding b = some ((invoice binding ok).put v) := by
  rw [readInvoice,Option.bind_eq_some_iff]
  simp only [invoiceWire,exists_eq_right]

theorem invoiceReject (b : Bytes) : readInvoice binding ok b = none ↔
    ∀ v, normalise binding b ≠ some ((invoice binding ok).put v) := by
  simp only [← invoiceAccept,ne_eq]
  cases readInvoice binding ok b <;> simp

private theorem fixedPut {A : Type} (c : Codec A) (l : Bytes) (x : A) :
    (fixed l c).put x = l ++ c.put x := rfl

private theorem pairPut {A B : Type} (c : Codec A) (d : Codec B) (x : A × B) :
    (c.pair d).put x = c.put x.1 ++ d.put x.2 := rfl

private theorem checkedPut {A : Type} (c : Codec A) (P : A → Prop) [DecidablePred P] (x) :
    (c.check P).put x = c.put x.val := rfl

private theorem frame (h pk : Bytes)
    (eh : pairs 32 (h ++ (46 :: pk)) = some (h,46 :: pk))
    (ep : pairs 1216 pk = some (pk,[])) :
    normalise binding (header binding ++ (h ++ (46 :: pk))) =
      some (header binding ++ (h ++ (46 :: pk))) := by
  have start : (literal (header binding)).get (header binding ++ (h ++ (46 :: pk))) =
      some ((),h ++ (46 :: pk)) := ((literal _).law _ _ _).mpr rfl
  have dot : (literal [46]).get (46 :: pk) = some ((),pk) := ((literal _).law _ _ _).mpr rfl
  simp only [normalise,start,bind,Option.bind,eh,dot,ep,↓reduceIte]

private theorem dotAppend (l : Bytes) : [46] ++ l = 46 :: l := rfl

private theorem assembled (handles : Codec (Fin 32 → Octet)) (keys : Codec (Fin 1216 → Octet))
    (he : ∀ x r, pairs 32 (handles.put x ++ r) = some (handles.put x,r))
    (ke : ∀ x r, pairs 1216 (keys.put x ++ r) = some (keys.put x,r))
    (v : Seed × ValidKey ok) (c : Codec (Seed × ValidKey ok))
    (eq : c = fixed ([97,110,49,46] ++ (many hexByte 32).put binding ++ [46]) (handles.pair (fixed [46] (keys.check ok)))) :
    normalise binding (c.put v) = some (c.put v) := by
  rw [eq]
  have ep := ke v.2.val []
  rw [List.append_nil] at ep
  simp only [fixedPut,pairPut,checkedPut,dotAppend]
  exact frame binding _ _ (he v.1 _) ep

theorem invoiceRoundTrip (v) :
    readInvoice binding ok ((invoice binding ok).put v) = some v :=
  (invoiceAccept binding ok _ v).mpr
    (assembled binding ok (many hexByte 32) (many hexByte 1216)
      (canonicalPairs 32) (canonicalPairs 1216) v (invoice binding ok) rfl)

theorem alternateHex :
    normalisePair 43 65 = normalisePair 48 97 ∧ normalisePair 43 65 = some [48,97] := by
  decide

#print axioms invoiceAccept
#print axioms invoiceReject
#print axioms invoiceRoundTrip
#print axioms alternateHex
end V2.WalletWire
