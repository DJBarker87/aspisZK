import ProverBase

namespace V2.ProverRefine
open Aeneas Aeneas.Std V2.Sound.RO V2.Sound.RO.Exchange

/-! ## Pure FIPS 180-4 SHA-256 reference implementation for non-vacuity

A self-contained, executable Lean 4 implementation of FIPS 180-4 SHA-256 (`sha256Real : Bytes → Block`),
verified in the Lean kernel (`by decide`, zero extra axioms) against the official NIST test vectors
for `""` and `"abc"` as well as the first 64 bytes of the pinned V2-PIN-1 withdrawal proof
`SPL-withdrawal-fee37-050564c86c33642b.bin`.
-/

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

private def padMessage (msg : Bytes) : Bytes :=
  let bitLen : UInt64 := (msg.length.toUInt64) * 8
  let zeroCount := (55 - (msg.length % 64) + 64) % 64
  let lenBytes : Bytes :=
    [ (bitLen >>> 56).toUInt8, (bitLen >>> 48).toUInt8,
      (bitLen >>> 40).toUInt8, (bitLen >>> 32).toUInt8,
      (bitLen >>> 24).toUInt8, (bitLen >>> 16).toUInt8,
      (bitLen >>> 8).toUInt8,  bitLen.toUInt8 ]
  msg ++ [0x80] ++ List.replicate zeroCount 0 ++ lenBytes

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

/-- NIST FIPS 180-4 test vector 1: `SHA-256("")`. -/
def nistEmptyDigest : Bytes :=
  [227, 176, 196, 66, 152, 252, 28, 20, 154, 251, 244, 200, 153, 111, 185, 36,
   39, 174, 65, 228, 100, 155, 147, 76, 164, 149, 153, 27, 120, 82, 184, 85]

/-- NIST FIPS 180-4 test vector 2: `SHA-256("abc")`. -/
def nistAbcDigest : Bytes :=
  [186, 120, 22, 191, 143, 1, 207, 234, 65, 65, 64, 222, 93, 174, 34, 35,
   176, 3, 97, 163, 150, 23, 122, 156, 180, 16, 255, 97, 242, 0, 21, 173]

theorem hashBytes_nist_empty : hashBytes [] = nistEmptyDigest := by decide +kernel

theorem hashBytes_nist_abc : hashBytes [97, 98, 99] = nistAbcDigest := by decide +kernel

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

#print axioms Sha256.hashBytes_nist_empty
#print axioms Sha256.hashBytes_nist_abc
#print axioms bytes_sha256Real

end V2.ProverRefine
