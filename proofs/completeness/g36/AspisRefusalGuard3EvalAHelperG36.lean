import AspisRefusalGuard3MasksG36

/-!
# G36 Guard 4 Fast Pure-`Init` Helpers for `EvalA0` and `EvalA1`

Kept in a separate module importing `AspisRefusalGuard3MasksG36` (which imports
`AspisRefusalGuard3EvalCoreG36`) so already-compiled `S0..S4` and `RW` certificates
are not invalidated.

Fixes four kernel bottlenecks in `EvalA0`/`EvalA1`:
1. `chooseFast n k`: `O(k)` multiplicative binomial coefficient.
2. Precomputed `Nat` literal mask/constant `BTree`s (`maskAllLit`, `maskLaneLitTree`,
   `maskLaneBit0LitTree`, `maskLaneBit1LitTree`, `inactBaseLitTbl`, `lane28LitTree`)
   checked once in `AspisRefusalGuard3MasksG36`.
3. `q4PowFast` binary exponentiation (depth ≤ 6, avoiding `maxRecDepth = 512` at `m ≥ 15`).
4. `asmRowSumFast`: balanced `sumRange` over 11 lanes, ≤ 7 terms/lane.
-/

set_option autoImplicit false

namespace AspisG36.Guard3EvalCore

open AspisG36.PackedCore

def maskValFast : MaskId → Nat
  | .all => maskAllLit
  | .t0 => maskT0Val
  | .t1 => maskT1Val
  | .bit1 r => maskBit1Tbl.getD r 0
  | .bit0 r => maskBit0Tbl.getD r 0
  | .t0Bit1 jp => maskT0Bit1Tbl.getD jp 0
  | .t1Bit1 jp => maskT1Bit1Tbl.getD jp 0
  | .lane idx => maskLaneLitTree.getD 0 idx
  | .laneBit0 idx r => maskLaneBit0LitTree.getD 0 (idx * 10 + r)
  | .laneBit1 idx r => maskLaneBit1LitTree.getD 0 (idx * 10 + r)

def maskedDotIdFast : List (Nat × Nat × MaskId) → Nat → Nat
  | [], acc => acc
  | (c, x, m) :: rest, acc =>
    if c == 0 then maskedDotIdFast rest acc
    else maskedDotIdFast rest (acc + c * (x &&& maskValFast m))

def chooseFastAux (n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc => chooseFastAux n rem (i + 1) (acc * (n - i) / (i + 1))

def chooseFast (n k : Nat) : Nat :=
  if n < k then 0 else chooseFastAux n k 0 1

def q4MulFast : Q4 → Q4 → Q4
  | (x0, x1, x2, x3), (y0, y1, y2, y3) =>
    let e0 := subP (mulP x2 y2) (mulP x3 y3)
    let e1 := addP (mulP x2 y3) (mulP x3 y2)
    (addP (subP (mulP x0 y0) (mulP x1 y1)) (subP (addP e0 e0) e1),
     addP (addP (mulP x0 y1) (mulP x1 y0)) (addP (addP e1 e1) e0),
     addP (subP (mulP x0 y2) (mulP x1 y3)) (subP (mulP x2 y0) (mulP x3 y1)),
     addP (addP (mulP x0 y3) (mulP x1 y2)) (addP (mulP x2 y1) (mulP x3 y0)))

def q4PowBinAux : Nat → Q4 → Nat → Q4
  | 0, _, _ => q4One
  | _ + 1, _, 0 => q4One
  | _ + 1, x, 1 => q4MulFast q4One x
  | fuel + 1, x, n + 2 =>
    let half := q4PowBinAux fuel x ((n + 2) / 2)
    let sq := q4MulFast half half
    if (n + 2) % 2 == 0 then sq else q4MulFast sq x

def q4PowFast (x : Q4) (n : Nat) : Q4 := q4PowBinAux 6 x n

def pref0Fast : Nat → Q4
  | 0 => q4One
  | rnd + 1 => q4MulFast (pref0Fast rnd) (q4Sub q4One (a0Nat rnd))

def s0ValFast (is27 : Bool) (rnd m : Nat) : Q4 :=
  q4MulFast (pref0Fast rnd) (q4PowFast (alphaSumNat is27 rnd) m)

/-- Per-lane term list for `asmRowTerms` (at most 7 terms per lane, depth ≤ 7 << 512). -/
def asmLaneTermsFast (sGet : Nat → Nat → Nat → Nat) (inactBaseTbl : List Nat)
    (rnd k l lnIdx : Nat) : List (Nat × Nat × MaskId) :=
  let ln := covLaneOfIdx lnIdx
  let e := expNat ln
  let is27 := ln == 27
  let w := semWeightNat ln rnd
  let t1 : List (Nat × Nat × MaskId) :=
    if k ≤ e then
      let ck := mulP (chooseFast e k % P) (powP w k)
      [(ck, sGet rnd (e - k) l, .laneBit0 lnIdx rnd)]
    else []
  let t2 : List (Nat × Nat × MaskId) :=
    if k - 1 ≤ e then
      let ckm := mulP (chooseFast e (k - 1) % P) (powP w (k - 1))
      [ (ckm, sGet rnd (e - (k - 1)) l, .laneBit1 lnIdx rnd),
        (negP ckm, sGet rnd (e - (k - 1)) l, .laneBit0 lnIdx rnd) ]
    else []
  let t3 : List (Nat × Nat × MaskId) :=
    if is27 && k == 1 then
      [ (1, sGet rnd 0 l, .laneBit1 lnIdx rnd),
        (P - 1, sGet rnd 0 l, .laneBit0 lnIdx rnd) ]
    else []
  let r0a := if k ≤ e then
      let ck := mulP (chooseFast e k % P) (powP w k)
      q4Scale ck (s0ValFast is27 rnd (e - k))
    else q4Zero
  let r0b := if k - 1 ≤ e then
      let ckm := mulP (chooseFast e (k - 1) % P) (powP w (k - 1))
      q4Sub r0a (q4Scale ckm (s0ValFast is27 rnd (e - (k - 1))))
    else r0a
  let r0 := if is27 && k == 1 then q4Sub r0b (s0ValFast is27 rnd 0) else r0b
  let negR0 := q4Neg r0
  let t4 : List (Nat × Nat × MaskId) :=
    if negR0 == q4Zero then []
    else
      [ (qMulCoeff negR0 l 0, inactBaseLitTbl.getD 0 0, .lane lnIdx),
        (qMulCoeff negR0 l 1, inactBaseLitTbl.getD 1 0, .lane lnIdx),
        (qMulCoeff negR0 l 2, inactBaseLitTbl.getD 2 0, .lane lnIdx),
        (qMulCoeff negR0 l 3, inactBaseLitTbl.getD 3 0, .lane lnIdx) ]
  t1 ++ t2 ++ t3 ++ t4

/-- Depth-bounded sum across all 11 lanes (`sumRange` depth 4 + ≤ 7 terms/lane). -/
def asmRowSumFast (sGet : Nat → Nat → Nat → Nat) (inactBaseTbl : List Nat)
    (c4 l : Nat) : Nat :=
  let rnd := (c4 - 1) / 27
  let k := (c4 - 1) % 27 + 1
  let l28 := if 217 ≤ c4 then lane28LitTree.getD 0 ((c4 - 217) * 4 + l) &&& maskAllLit else 0
  l28 + sumRange (fun lnIdx => maskedDotIdFast (asmLaneTermsFast sGet inactBaseTbl rnd k l lnIdx) 0) 0 11

def checkAsmRowFast (hi32 hi48 : Nat) (sGet : Nat → Nat → Nat → Nat) (inactBaseTbl : List Nat)
    (c4 l y q : Nat) : Bool :=
  checkSlotBounds32 hi32 y && checkSlotBounds48 hi48 q &&
  (asmRowSumFast sGet inactBaseTbl c4 l == y + P * q)

def checkMaskedEqFast (hi32 hi48 : Nat) (ts : List (Nat × Nat × MaskId)) (y q : Nat) : Bool :=
  checkSlotBounds32 hi32 y && checkSlotBounds48 hi48 q &&
  (maskedDotIdFast ts 0 == y + P * q)

end AspisG36.Guard3EvalCore
