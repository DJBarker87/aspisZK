/-
F2 fidelity harness (test-only, not a proof): byte-level primitives used by the realisations of the Pool
emission's external declarations. Nothing here is imported by the emitted modules except through the two
external modules of this package (AspisX2/TypesExternal.lean, AspisX2/FunsExternal.lean).

Sources realised here (each cited where it is used):
- SHA-256: FIPS 180-4 (the function solana_sha256_hasher 2.3.0 `hashv` computes, lib.rs 32-50, off chain by the
  sha2 crate and on chain by the sol_sha256 syscall).
- base58 (bitcoin alphabet): used by solana_pubkey 2.4.0 `from_str_const` (lib.rs 476-480, five8_const).
- the ed25519 "is a curve point" test: solana_pubkey 2.4.0 `bytes_are_curve_point` (lib.rs 456-468), which is
  `CompressedEdwardsY::decompress().is_some()` of curve25519-dalek: y = the low 255 bits read little endian
  (not checked canonical), u = y^2 - 1, v = d*y^2 + 1, a point iff u = 0 or u/v is a square mod p.
- program derived addresses: solana_pubkey 2.4.0 `create_program_address` (lib.rs 911-958) and
  `try_find_program_address` (lib.rs 823-862; bumps 255 down to 1, at most 255 tries).
- `create_with_seed`: solana_pubkey 2.4.0 lib.rs 522-540.
-/
module
@[expose] public section

namespace F2

/-! ## bytes -/

def hexDigit (c : UInt8) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)
  else none

/-- Decode a hexadecimal string; `none` on an odd length or a non-hex character. (Strings are read through
their UTF-8 bytes: `String.toList` is noncomputable in Lean 4.36.) -/
def unhex (s : String) : Option ByteArray := Id.run do
  let cs := s.toUTF8.toList
  if cs.length % 2 != 0 then return none
  let mut out := ByteArray.empty
  let mut rest := cs
  while true do
    match rest with
    | a :: b :: tl =>
      match hexDigit a, hexDigit b with
      | some x, some y => out := out.push (UInt8.ofNat (16 * x + y)); rest := tl
      | _, _ => return none
    | _ => break
  return some out

def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

def hex (b : ByteArray) : String := Id.run do
  let mut s := ""
  for x in b.toList do
    s := s.push (hexChar (x.toNat / 16))
    s := s.push (hexChar (x.toNat % 16))
  return s

def bytesEq (a b : ByteArray) : Bool := a.toList == b.toList

/-- little-endian unsigned value of a byte string -/
def leNat (b : ByteArray) : Nat := Id.run do
  let mut n := 0
  for x in b.toList.reverse do
    n := n * 256 + x.toNat
  return n

/-- `k` little-endian bytes of `n mod 256^k` -/
def natLE (n k : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut m := n
  for _ in List.range k do
    out := out.push (UInt8.ofNat (m % 256))
    m := m / 256
  return out

def natBE (n k : Nat) : ByteArray := ByteArray.mk (natLE n k).toList.reverse.toArray

def concatAll (l : List ByteArray) : ByteArray := l.foldl (· ++ ·) ByteArray.empty

/-! ## SHA-256 (FIPS 180-4) -/

def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def sha256 (msg : ByteArray) : ByteArray := Id.run do
  let ml := msg.size
  let mut m := msg.push 0x80
  while m.size % 64 != 56 do
    m := m.push 0
  m := m ++ natBE (ml * 8) 8
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                                0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for blk in List.range (m.size / 64) do
    let mut w : Array UInt32 := #[]
    for t in List.range 16 do
      let b := blk * 64 + t * 4
      w := w.push ((m[b]!).toUInt32 <<< 24 ||| (m[b+1]!).toUInt32 <<< 16 |||
                   (m[b+2]!).toUInt32 <<< 8 ||| (m[b+3]!).toUInt32)
    for t in (List.range 64).drop 16 do
      let x15 := w[t-15]!
      let x2 := w[t-2]!
      let s0 := rotr x15 7 ^^^ rotr x15 18 ^^^ (x15 >>> 3)
      let s1 := rotr x2 17 ^^^ rotr x2 19 ^^^ (x2 >>> 10)
      w := w.push (w[t-16]! + s0 + w[t-7]! + s1)
    let mut a := h[0]!
    let mut b := h[1]!
    let mut c := h[2]!
    let mut d := h[3]!
    let mut e := h[4]!
    let mut f := h[5]!
    let mut g := h[6]!
    let mut hh := h[7]!
    for t in List.range 64 do
      let bs1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := hh + bs1 + ch + sha256K[t]! + w[t]!
      let bs0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let t2 := bs0 + maj
      hh := g
      g := f
      f := e
      e := d + t1
      d := c
      c := b
      b := a
      a := t1 + t2
    h := #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]
  let mut out := ByteArray.empty
  for x in h.toList do
    out := out.push (x >>> 24).toUInt8
    out := out.push (x >>> 16).toUInt8
    out := out.push (x >>> 8).toUInt8
    out := out.push x.toUInt8
  return out

/-! ## base58 (bitcoin alphabet) -/

def b58Alphabet : List UInt8 := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toUTF8.toList

def b58Index (c : UInt8) : Option Nat := Id.run do
  let mut i := 0
  for a in b58Alphabet do
    if a == c then return some i
    i := i + 1
  return none

/-- base58 decode to exactly `k` bytes (`none` if a character is outside the alphabet or the value does not
fit). The value is read as one big-endian number; for k = 32 this is the decoding `from_str_const` accepts. -/
def b58Decode (s : String) (k : Nat) : Option ByteArray := Id.run do
  let mut n := 0
  for c in s.toUTF8.toList do
    match b58Index c with
    | some i => n := n * 58 + i
    | none => return none
  if n ≥ 256 ^ k then return none
  return some (natBE n k)

/-! ## ed25519 curve test (curve25519-dalek decompression) -/

def edP : Nat := 2 ^ 255 - 19
def edD : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

def powMod (b e m : Nat) : Nat := Id.run do
  let mut result := 1 % m
  let mut base := b % m
  let mut ex := e
  while ex > 0 do
    if ex % 2 == 1 then result := result * base % m
    base := base * base % m
    ex := ex / 2
  return result

/-- `CompressedEdwardsY(bytes).decompress().is_some()` for a 32-byte string. -/
def isCurvePoint (bytes : ByteArray) : Bool :=
  if bytes.size != 32 then false else
  let y := (leNat bytes % 2 ^ 255) % edP
  let yy := y * y % edP
  let u := (yy + edP - 1) % edP
  let v := (edD * yy + 1) % edP
  if u == 0 then true
  else if v == 0 then false
  else
    let ratio := u * powMod v (edP - 2) edP % edP
    powMod ratio ((edP - 1) / 2) edP == 1

/-! ## program derived addresses -/

def pdaMarker : ByteArray := "ProgramDerivedAddress".toUTF8

inductive PubkeyErr where
  | maxSeedLengthExceeded
  | invalidSeeds
  | illegalOwner
deriving BEq, Repr

/-- solana_pubkey 2.4.0 `create_program_address` (lib.rs 911-940): at most 16 seeds of at most 32 bytes,
sha256(seeds || program_id || "ProgramDerivedAddress"), rejected if the digest is a curve point. -/
def createProgramAddress (seeds : List ByteArray) (programId : ByteArray) : Except PubkeyErr ByteArray :=
  if seeds.length > 16 then .error .maxSeedLengthExceeded
  else if seeds.any (fun s => s.size > 32) then .error .maxSeedLengthExceeded
  else
    let h := sha256 (concatAll seeds ++ programId ++ pdaMarker)
    if isCurvePoint h then .error .invalidSeeds else .ok h

/-- solana_pubkey 2.4.0 `try_find_program_address` (lib.rs 823-842): bump 255, 254, ..., 1; a seed error
other than InvalidSeeds stops the search. -/
def findProgramAddress (seeds : List ByteArray) (programId : ByteArray) : Option (ByteArray × Nat) := Id.run do
  let mut bump := 255
  for _ in List.range 255 do
    match createProgramAddress (seeds ++ [ByteArray.mk #[UInt8.ofNat bump]]) programId with
    | .ok a => return some (a, bump)
    | .error .invalidSeeds => pure ()
    | .error _ => return none
    bump := bump - 1
  return none

/-- solana_pubkey 2.4.0 `create_with_seed` (lib.rs 522-540). -/
def createWithSeed (base : ByteArray) (seed : ByteArray) (owner : ByteArray) : Except PubkeyErr ByteArray :=
  if seed.size > 32 then .error .maxSeedLengthExceeded
  else if owner.size ≥ pdaMarker.size ∧
      bytesEq (owner.extract (owner.size - pdaMarker.size) owner.size) pdaMarker then .error .illegalOwner
  else .ok (sha256 (base ++ seed ++ owner))

/-! ## UTF-8 validation (core::str::from_utf8, the rules of `run_utf8_validation`) -/

def utf8Cont (c : Nat) : Bool := c / 64 == 2

/-- true iff the bytes are well-formed UTF-8: no overlong forms, no surrogates, at most U+10FFFF. -/
def validUtf8 (bytes : List UInt8) : Bool := Id.run do
  let b : Array Nat := (bytes.map (·.toNat)).toArray
  let mut i := 0
  while i < b.size do
    let n := b[i]!
    if n < 0x80 then
      i := i + 1
    else if 0xC2 ≤ n ∧ n ≤ 0xDF then
      if i + 1 < b.size ∧ utf8Cont b[i+1]! then i := i + 2 else return false
    else if 0xE0 ≤ n ∧ n ≤ 0xEF then
      if i + 2 < b.size then
        let m := b[i+1]!
        let okSecond : Bool :=
          if n == 0xE0 then decide (0xA0 ≤ m ∧ m ≤ 0xBF)
          else if n == 0xED then decide (0x80 ≤ m ∧ m ≤ 0x9F)
          else decide (0x80 ≤ m ∧ m ≤ 0xBF)
        if okSecond && utf8Cont b[i+2]! then i := i + 3 else return false
      else return false
    else if 0xF0 ≤ n ∧ n ≤ 0xF4 then
      if i + 3 < b.size then
        let m := b[i+1]!
        let okSecond : Bool :=
          if n == 0xF0 then decide (0x90 ≤ m ∧ m ≤ 0xBF)
          else if n == 0xF4 then decide (0x80 ≤ m ∧ m ≤ 0x8F)
          else decide (0x80 ≤ m ∧ m ≤ 0xBF)
        if okSecond && utf8Cont b[i+2]! && utf8Cont b[i+3]! then i := i + 4 else return false
      else return false
    else
      return false
  return true

end F2
