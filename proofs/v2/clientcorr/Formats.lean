import Codec

namespace V2.WalletWire
open KeysProof.R13.Identity Codec
abbrev Word := Fin 4294967296
abbrev Limited (n : Nat) := {x : Word // x.val < n}
abbrev Digest := Fin 10 → Limited 2147483647
abbrev Opening := Digest × Limited 1073741824 × Limited 2147483647 × Digest

def word32 : Codec Word := (many byte 4).via little
def limited (n : Nat) := word32.check fun x => x.val < n
def digest : Codec Digest := many (limited 2147483647) 10
def note : Codec Opening :=
  fixed [65,83,80,78,2,24,0,0]
    (digest.pair ((limited 1073741824).pair ((limited 2147483647).pair digest)))

theorem noteWire (b : Bytes) (x : Opening) :
    note.parse b = some x ↔ b = note.put x := note.exactBytes b x

theorem noteReject (b : Bytes) : note.parse b = none ↔ ∀ x, b ≠ note.put x :=
  note.rejects b

abbrev Seed := Fin 32 → Octet
abbrev Count := Fin 65536
abbrev Owners := Σ n : Count, Fin n.val → Digest
abbrev Checksum := Bytes → Fin 4 → Octet
def count : Codec Count := (byte.pair byte).via ((Equiv.prodComm _ _).trans finProdFinEquiv)
def owners : Codec Owners := count.counted (fun n => many digest n.val)

def seed := many byte 32
def fields (full : Bool) : Codec (Seed × Seed × (if full then Seed else Unit) × Owners × Owners) :=
  let tag : Codec (if full then Seed else Unit) := by
    cases full
    · exact literal []
    · exact seed
  fixed [2, if full then 1 else 0] (seed.pair (seed.pair (tag.pair (owners.pair owners))))

def legacy := fixed [1] (seed.pair (seed.pair owners))

/-- Compute the four check bytes from the preceding frame. -/
def checked {A : Type} (c : Codec A) (sum : Checksum) : Codec A where
  put x := c.put x ++ (many byte 4).put (sum (c.put x))
  get b := do
    let (x,t) ← c.get b
    let (_,r) ← (literal ((many byte 4).put (sum (c.put x)))).get t
    some (x,r)
  law b x r := by
    rw [List.append_assoc]
    constructor
    · intro e
      obtain ⟨⟨a,t⟩,h,h'⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨⟨_,u⟩,ha,he⟩ := Option.bind_eq_some_iff.mp h'
      cases Option.some.inj he
      rw [(c.law _ _ _).mp h, ((literal _).law _ _ _).mp ha]
      rfl
    · rintro rfl
      let l := (many byte 4).put (sum (c.put x))
      have e : (literal l).get (l ++ r) = some ((),r) := ((literal l).law _ _ _).mpr rfl
      dsimp only [l] at e
      simp only [(c.law _ x ((many byte 4).put (sum (c.put x)) ++ r)).mpr rfl,bind,Option.bind,e]

theorem viewingWire (sum : Checksum) (full : Bool) (b : Bytes) (v) :
    (checked (fields full) sum).parse b = some v ↔ b = (checked (fields full) sum).put v :=
  exactBytes _ b v

theorem viewingReject (sum : Checksum) (full : Bool) (b : Bytes) :
    (checked (fields full) sum).parse b = none ↔
      ∀ v, b ≠ (checked (fields full) sum).put v := rejects _ b

theorem legacyWire (sum : Checksum) (b : Bytes) (v) :
    (checked legacy sum).parse b = some v ↔ b = (checked legacy sum).put v :=
  exactBytes _ b v

/-- Lower-case hexadecimal output. The Rust reader also accepts upper-case
digits and a plus sign in the first position of a byte. -/
abbrev Digit := Fin 16
def hex (x : Digit) : Octet :=
  if h : x.val < 10 then ⟨48+x.val,by omega⟩ else ⟨87+x.val,by omega⟩

def digit (x : Octet) : Option Digit :=
  if h : 48 ≤ x.val ∧ x.val ≤ 57 then some ⟨x.val-48,by omega⟩
  else if h : 97 ≤ x.val ∧ x.val ≤ 102 then some ⟨x.val-87,by omega⟩
  else if h : 65 ≤ x.val ∧ x.val ≤ 70 then some ⟨x.val-55,by omega⟩
  else none

theorem hexDigit (x : Digit) : digit (hex x) = some x := by
  unfold hex digit
  split <;> dsimp <;> split_ifs <;> first | omega | exact congrArg some (Fin.ext (by dsimp; omega))

def lowercase : Codec Digit :=
  ((byte.check (fun b => ∃ x : Digit, hex x = b))).via
    { toFun := fun b => (digit b.val).getD 0
      invFun := fun x => ⟨hex x,x,rfl⟩
      left_inv := by rintro ⟨_,x,rfl⟩; apply Subtype.ext; simp [hexDigit]
      right_inv := by intro x; simp [hexDigit] }

def hexByte : Codec Octet := (lowercase.pair lowercase).via finProdFinEquiv
abbrev PublicKey := Fin 1216 → Octet
abbrev ValidKey (ok : PublicKey → Prop) := {pk // ok pk}
def invoice (binding : Seed) (ok : PublicKey → Prop) [DecidablePred ok] :
    Codec (Seed × ValidKey ok) :=
  fixed ([97,110,49,46] ++ (many hexByte 32).put binding ++ [46])
    ((many hexByte 32).pair (fixed [46] ((many hexByte 1216).check ok)))

theorem invoiceWire (binding : Seed) (ok : PublicKey → Prop) [DecidablePred ok] (b : Bytes) (v) :
    (invoice binding ok).parse b = some v ↔ b = (invoice binding ok).put v :=
  exactBytes _ b v

/-- Normalise only the pairs encoding the handle and public key.
The context digest is compared literally by the wallet. -/
def normalisePair (a b : Octet) : Option Bytes := do
  let hi ← if a = 43 then some (0 : Digit) else digit a
  let lo ← digit b
  some [hex hi,hex lo]

theorem normaliseHex (x y : Digit) : normalisePair (hex x) (hex y) = some [hex x,hex y] := by
  have ne : hex x ≠ 43 := by unfold hex; split <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
  simp [normalisePair,ne,hexDigit]

#print axioms noteWire
#print axioms noteReject
#print axioms viewingWire
#print axioms viewingReject
#print axioms legacyWire
#print axioms invoiceWire
#print axioms normaliseHex
end V2.WalletWire
