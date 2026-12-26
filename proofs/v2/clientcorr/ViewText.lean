import Formats

namespace V2.WalletWire
open Codec

/-- The two library operations on the unpadded URL-safe alphabet. -/
structure Base64 where
  encode : Bytes → Bytes
  decode : Bytes → Option Bytes
  strict : ∀ text data, decode text = some data ↔ text = encode data

def marker (full : Bool) : Bytes :=
  if full then [97,115,112,105,115,102,118,107,49,58] else [97,115,112,105,115,105,118,107,49,58]

def render {A : Type} (lib : Base64) (full : Bool) (c : Codec A) (x : A) :=
  marker full ++ lib.encode (c.put x)

/-- Prefix and version select the binary codec. The argument text is the
UTF-8 byte string after Rust's trim operation. -/
def fromText {A : Type} (lib : Base64) (full : Bool) (c : Codec A) (text : Bytes) : Option A := do
  let (_,b) ← (literal (marker full)).get text
  let data ← lib.decode b
  c.parse data

theorem textLaw {A : Type} (lib : Base64) (full : Bool) (c : Codec A) (text : Bytes) (x : A) :
    fromText lib full c text = some x ↔ text = render lib full c x := by
  constructor
  · intro e
    obtain ⟨⟨_,b⟩,h,k⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨data,d,p⟩ := Option.bind_eq_some_iff.mp k
    have ok := (c.exactBytes data x).mp p
    subst data
    have eq := (lib.strict _ _).mp d
    subst b
    exact ((literal _).law _ _ _).mp h
  · rintro rfl
    have head : (literal (marker full)).get (render lib full c x) =
        some ((),lib.encode (c.put x)) := ((literal _).law _ _ _).mpr rfl
    exact Option.bind_eq_some_iff.mpr ⟨_,head,Option.bind_eq_some_iff.mpr
      ⟨_,(lib.strict _ _).mpr rfl,(c.exactBytes _ _).mpr rfl⟩⟩

theorem exportText (lib : Base64) (sum : Checksum) (full : Bool) (text : Bytes) (v) :
    fromText lib full (checked (fields full) sum) text = some v ↔
      text = render lib full (checked (fields full) sum) v := textLaw _ _ _ _ _

theorem legacyText (lib : Base64) (sum : Checksum) (text : Bytes) (v) :
    fromText lib false (checked legacy sum) text = some v ↔
      text = render lib false (checked legacy sum) v := textLaw _ _ _ _ _

#print axioms exportText
#print axioms legacyText
end V2.WalletWire
