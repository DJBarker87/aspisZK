import Aeneas
import P10.Merkle

namespace V2.ProverRefine2
open Aeneas Aeneas.Std V2.Sound.RO V2.Sound.RO.Exchange

/-! ## Pure FIPS 180-4 SHA-256 specification (`sha256Real : Bytes → Block`)

A self-contained, executable Lean 4 implementation of FIPS 180-4 SHA-256 with the repaired
padding length `(119 - (msg.length % 64)) % 64`, proved aligned modulo 64 for all message
lengths and verified in the Lean kernel (`decide +kernel`, axioms `[propext, Quot.sound]` only)
against:
- NIST FIPS 180-4 empty vector (`""`, length 0);
- NIST FIPS 180-4 one-block vector (`"abc"`, length 3);
- NIST FIPS 180-4 two-block vector (`"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"`,
  length 56, exercising the `length % 64 ∈ [56, 63]` padding branch);
- NIST FIPS 180-4 112-byte vector (length 112);
- 55-byte, 63-byte, and 64-byte padding boundary vectors (`length % 64 ∈ {55, 63, 0}`);
- Aspis V2's 56-byte retry seed input (`"UNPROVED:V2:F5W24:RETRY" || v2MasterSeedBytes || [3]`).
-/

abbrev Block := Array U8 32#usize

def byte (x : U8) : UInt8 := x.val.toUInt8
def bytes (l : List U8) : Bytes := l.map byte

theorem nat8 (n : ℕ) : n.toUInt8.toNat = n % 256 := rfl

theorem byte_val (x : U8) : (byte x).toNat = x.val := by
  rw [byte, nat8, Nat.mod_eq_of_lt]
  have h := U8.le_max x
  change x.val < 256
  omega

theorem bytes_append (a b : List U8) : bytes (a ++ b) = bytes a ++ bytes b :=
  List.map_append

theorem bytes_length (l : List U8) : (bytes l).length = l.length := by
  simp [bytes]

namespace Sha256

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def ch (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

private def maj (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

private def bsig0 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

private def bsig1 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

private def ssig0 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

private def ssig1 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

private def K : _root_.Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def initState : _root_.Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
]

private def be32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

private def unBe32 (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

/-- FIPS 180-4 SHA-256 message padding. Because `msg.length % 64 ≤ 63 < 119`, the `Nat`
subtraction `119 - (msg.length % 64)` never truncates, yielding `55 - r` for `r ≤ 55` and
`119 - r` for `56 ≤ r ≤ 63`. -/
def padMessage (msg : Bytes) : Bytes :=
  let bitLen : UInt64 := (msg.length.toUInt64) * 8
  let zeroCount := (119 - (msg.length % 64)) % 64
  let lenBytes : Bytes :=
    [ (bitLen >>> 56).toUInt8, (bitLen >>> 48).toUInt8,
      (bitLen >>> 40).toUInt8, (bitLen >>> 32).toUInt8,
      (bitLen >>> 24).toUInt8, (bitLen >>> 16).toUInt8,
      (bitLen >>> 8).toUInt8,  bitLen.toUInt8 ]
  msg ++ [0x80] ++ List.replicate zeroCount 0 ++ lenBytes

theorem padMessage_length_mod_64 (msg : Bytes) :
    (padMessage msg).length % 64 = 0 := by
  unfold padMessage
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

theorem padMessage_length_ge_64 (msg : Bytes) :
    64 ≤ (padMessage msg).length := by
  unfold padMessage
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

private def buildSchedule (blk : _root_.Array UInt8) : _root_.Array UInt32 :=
  let w0 : _root_.Array UInt32 := (List.range 16).foldl (fun acc i =>
    acc.push (be32 (blk.getD (4 * i) 0) (blk.getD (4 * i + 1) 0)
                   (blk.getD (4 * i + 2) 0) (blk.getD (4 * i + 3) 0))) #[]
  (List.range 48).foldl (fun acc k =>
    let i := k + 16
    let wi := ssig1 (acc.getD (i - 2) 0) + acc.getD (i - 7) 0 +
              ssig0 (acc.getD (i - 15) 0) + acc.getD (i - 16) 0
    acc.push wi) w0

private def compressBlock (st : _root_.Array UInt32) (blk : _root_.Array UInt8) :
    _root_.Array UInt32 :=
  let w := buildSchedule blk
  let a0 := st.getD 0 0
  let b0 := st.getD 1 0
  let c0 := st.getD 2 0
  let d0 := st.getD 3 0
  let e0 := st.getD 4 0
  let f0 := st.getD 5 0
  let g0 := st.getD 6 0
  let h0 := st.getD 7 0
  let (a, b, c, d, e, f, g, h) :=
    (List.range 64).foldl (fun (a, b, c, d, e, f, g, h) i =>
      let t1 := h + bsig1 e + ch e f g + K.getD i 0 + w.getD i 0
      let t2 := bsig0 a + maj a b c
      (t1 + t2, a, b, c, d + t1, e, f, g))
      (a0, b0, c0, d0, e0, f0, g0, h0)
  #[a0 + a, b0 + b, c0 + c, d0 + d, e0 + e, f0 + f, g0 + g, h0 + h]

private def processBlocksFuel (st : _root_.Array UInt32) : ℕ → Bytes → _root_.Array UInt32
  | 0, _ => st
  | n + 1, xs =>
    let blk := (xs.take 64).toArray
    processBlocksFuel (compressBlock st blk) n (xs.drop 64)

/-- Pure FIPS 180-4 SHA-256 returning 32 raw bytes. -/
def hashBytes (msg : Bytes) : Bytes :=
  let padded := padMessage msg
  let st := processBlocksFuel initState (padded.length / 64) padded
  (List.range 8).flatMap (fun i => unBe32 (st.getD i 0))

theorem hashBytes_length (msg : Bytes) : (hashBytes msg).length = 32 := by
  unfold hashBytes
  simp [List.range_succ, unBe32]

/-- NIST FIPS 180-4 test vector 1: `SHA-256("")` (length 0). -/
def nistEmptyDigest : Bytes :=
  [227, 176, 196, 66, 152, 252, 28, 20, 154, 251, 244, 200, 153, 111, 185, 36,
   39, 174, 65, 228, 100, 155, 147, 76, 164, 149, 153, 27, 120, 82, 184, 85]

/-- NIST FIPS 180-4 test vector 2: `SHA-256("abc")` (length 3). -/
def nistAbcDigest : Bytes :=
  [186, 120, 22, 191, 143, 1, 207, 234, 65, 65, 64, 222, 93, 174, 34, 35,
   176, 3, 97, 163, 150, 23, 122, 156, 180, 16, 255, 97, 242, 0, 21, 173]

/-- NIST FIPS 180-4 test vector 3: 56-byte two-block input (`length % 64 = 56`). -/
def nist56Input : Bytes :=
  "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8.data.toList

def nist56Digest : Bytes :=
  [36, 141, 106, 97, 210, 6, 56, 184, 229, 192, 38, 147, 12, 62, 96, 57,
   163, 60, 228, 89, 100, 255, 33, 103, 246, 236, 237, 212, 25, 219, 6, 193]

/-- NIST FIPS 180-4 test vector 4: 112-byte two-block input (`length % 64 = 48`). -/
def nist112Input : Bytes :=
  "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu".toUTF8.data.toList

def nist112Digest : Bytes :=
  [207, 91, 22, 167, 120, 175, 131, 128, 3, 108, 229, 158, 123, 4, 146, 55,
   11, 36, 155, 17, 232, 240, 122, 81, 175, 172, 69, 3, 122, 254, 233, 209]

/-- Boundary test vectors at `length % 64 ∈ {55, 63, 0}`. -/
def boundary55Input : Bytes := (List.range 55).map Nat.toUInt8
def boundary55Digest : Bytes :=
  [70, 62, 178, 142, 114, 248, 46, 10, 150, 192, 164, 204, 83, 105, 12, 87,
   18, 129, 19, 31, 103, 42, 162, 41, 224, 212, 90, 229, 155, 89, 139, 89]

def boundary63Input : Bytes := (List.range 63).map Nat.toUInt8
def boundary63Digest : Bytes :=
  [41, 175, 38, 134, 253, 83, 55, 74, 54, 176, 132, 102, 148, 204, 52, 33,
   119, 228, 40, 209, 100, 117, 21, 240, 120, 120, 77, 105, 205, 185, 228, 136]

def boundary64Input : Bytes := (List.range 64).map Nat.toUInt8
def boundary64Digest : Bytes :=
  [253, 234, 185, 172, 243, 113, 3, 98, 189, 38, 88, 205, 201, 162, 158, 143,
   156, 117, 127, 207, 152, 17, 96, 58, 140, 68, 124, 209, 217, 21, 17, 8]

/-- Aspis V2's 56-byte retry seed input at attempt 3:
`"UNPROVED:V2:F5W24:RETRY" || SHA-256("ASPIS-V2-PIN-1-NONVACUITY-SEED") || [3]`. -/
def aspisRetry3Input : Bytes :=
  "UNPROVED:V2:F5W24:RETRY".toUTF8.data.toList ++
  [86, 184, 116, 21, 99, 107, 214, 57, 62, 131, 72, 228, 91, 250, 10, 41,
   187, 238, 70, 97, 251, 198, 150, 110, 94, 77, 71, 93, 137, 27, 34, 179] ++ [3]

def aspisRetry3Digest : Bytes :=
  [49, 35, 38, 142, 88, 13, 199, 199, 170, 96, 16, 212, 249, 84, 222, 46,
   168, 18, 18, 83, 6, 175, 55, 227, 247, 197, 98, 154, 153, 226, 196, 192]

theorem hashBytes_nist_empty : hashBytes [] = nistEmptyDigest := by decide +kernel
theorem hashBytes_nist_abc : hashBytes [97, 98, 99] = nistAbcDigest := by decide +kernel
theorem hashBytes_nist_56 : hashBytes nist56Input = nist56Digest := by decide +kernel
theorem hashBytes_nist_112 : hashBytes nist112Input = nist112Digest := by decide +kernel
theorem hashBytes_boundary_55 : hashBytes boundary55Input = boundary55Digest := by decide +kernel
theorem hashBytes_boundary_63 : hashBytes boundary63Input = boundary63Digest := by decide +kernel
theorem hashBytes_boundary_64 : hashBytes boundary64Input = boundary64Digest := by decide +kernel
theorem hashBytes_aspis_retry56 : hashBytes aspisRetry3Input = aspisRetry3Digest := by decide +kernel

end Sha256

/-- Convert a 32-byte `Bytes` list into an Aeneas `Block` (`Array U8 32#usize`). -/
def blockOfBytes (bs : Bytes) : Block :=
  Array.make 32#usize ((List.range 32).map (fun i =>
    UScalar.ofNatCore ((bs[i]?.getD 0).toNat) (by
      have := (bs[i]?.getD 0).toNat_lt
      change (bs[i]?.getD 0).toNat < 2 ^ 8
      omega)))

theorem bytes_blockOfBytes (bs : Bytes) (h : bs.length = 32) :
    bytes (blockOfBytes bs).val = bs := by
  unfold blockOfBytes
  rw [Array.make_val]
  apply List.ext_getElem
  · simp [bytes_length, h]
  · intro i hi1 hi2
    simp only [bytes, List.getElem_map, List.getElem_range]
    have hget : bs[i]?.getD 0 = bs[i] := by
      rw [List.getElem?_eq_getElem hi2]; rfl
    unfold byte
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change ((bs[i]?.getD 0).toNat % 256) = (bs[i]).toNat
    rw [hget]
    exact Nat.mod_eq_of_lt (bs[i]).toNat_lt

/-- Pure executable FIPS 180-4 SHA-256 oracle `Bytes → Block`. -/
def sha256Real (msg : Bytes) : Block :=
  blockOfBytes (Sha256.hashBytes msg)

theorem bytes_sha256Real (msg : Bytes) :
    bytes (sha256Real msg).val = Sha256.hashBytes msg :=
  bytes_blockOfBytes (Sha256.hashBytes msg) (Sha256.hashBytes_length msg)

/-- `sha256Real` is not the constant-zero oracle (already differs on `[]`). -/
theorem sha256Real_empty_ne_zero :
    sha256Real [] ≠ Array.repeat 32#usize 0#u8 := by
  intro h
  have hb := congrArg (fun b : Block => bytes b.val) h
  rw [bytes_sha256Real, Sha256.hashBytes_nist_empty] at hb
  have h0 : bytes (Array.repeat 32#usize 0#u8).val = List.replicate 32 0 := by
    simp [bytes, Array.repeat_val, byte]
  rw [h0] at hb
  exact absurd hb (by decide)

#print axioms Sha256.padMessage_length_mod_64
#print axioms Sha256.hashBytes_nist_empty
#print axioms Sha256.hashBytes_nist_abc
#print axioms Sha256.hashBytes_nist_56
#print axioms Sha256.hashBytes_nist_112
#print axioms Sha256.hashBytes_boundary_55
#print axioms Sha256.hashBytes_boundary_63
#print axioms Sha256.hashBytes_boundary_64
#print axioms Sha256.hashBytes_aspis_retry56
#print axioms bytes_sha256Real
#print axioms sha256Real_empty_ne_zero

end V2.ProverRefine2
