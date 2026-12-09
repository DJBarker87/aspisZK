import AspisRefusalGuard3CovTreeG36

/-!
# G36 Guard 4 Pure-`Init` Evaluation Core

Defines all computable helpers, `MaskId` tables, packed-`QM31` recurrence term builders,
and `Bool` checkers for certifying that `guard3ARows0 ++ guard3ARows1` equals
`PTOP.GuardModel.coverageColumn (recOfAlpha fallback guard3A0)` entrywise.

Imports only `GuardModelTables` and `AspisRefusalPackedCoreG36` (pure `Init`) so all
evaluation certificate modules compile at ~1–2 GiB RSS.
-/

set_option autoImplicit false

namespace AspisG36.Guard3EvalCore

open AspisG36.PackedCore

abbrev Q4 := Nat × Nat × Nat × Nat

def q4Limb (x : Q4) : Nat → Nat
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2.1
  | _ => x.2.2.2

def addP (a b : Nat) : Nat := (a + b) % P
def subP (a b : Nat) : Nat := (a + (P - b % P)) % P
def mulP (a b : Nat) : Nat := (a * b) % P
def negP (a : Nat) : Nat := (P - a % P) % P

def powP (base : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => mulP (powP base e) base

def q4One : Q4 := (1, 0, 0, 0)
def q4Zero : Q4 := (0, 0, 0, 0)

def q4Add (x y : Q4) : Q4 :=
  (addP x.1 y.1, addP x.2.1 y.2.1, addP x.2.2.1 y.2.2.1, addP x.2.2.2 y.2.2.2)

def q4Sub (x y : Q4) : Q4 :=
  (subP x.1 y.1, subP x.2.1 y.2.1, subP x.2.2.1 y.2.2.1, subP x.2.2.2 y.2.2.2)

def q4Neg (x : Q4) : Q4 :=
  (negP x.1, negP x.2.1, negP x.2.2.1, negP x.2.2.2)

def q4Scale (c : Nat) (x : Q4) : Q4 :=
  (mulP c x.1, mulP c x.2.1, mulP c x.2.2.1, mulP c x.2.2.2)

def q4Mul (x y : Q4) : Q4 :=
  let e0 := subP (mulP x.2.2.1 y.2.2.1) (mulP x.2.2.2 y.2.2.2)
  let e1 := addP (mulP x.2.2.1 y.2.2.2) (mulP x.2.2.2 y.2.2.1)
  (addP (subP (mulP x.1 y.1) (mulP x.2.1 y.2.1)) (subP (addP e0 e0) e1),
   addP (addP (mulP x.1 y.2.1) (mulP x.2.1 y.1)) (addP (addP e1 e1) e0),
   addP (subP (mulP x.1 y.2.2.1) (mulP x.2.1 y.2.2.2)) (subP (mulP x.2.2.1 y.1) (mulP x.2.2.2 y.2.1)),
   addP (addP (mulP x.1 y.2.2.2) (mulP x.2.1 y.2.2.1)) (addP (mulP x.2.2.1 y.2.1) (mulP x.2.2.2 y.1)))

def q4Pow (x : Q4) : Nat → Q4
  | 0 => q4One
  | e + 1 => q4Mul (q4Pow x e) x

/-- Concrete 4-limb witness `a₀[r] = (2+r, 3+2r, 5+3r, 7+5r)`. -/
def a0Nat (r : Nat) : Q4 := (2 + r, 3 + 2 * r, 5 + 3 * r, 7 + 5 * r)

def copyActiveRowMasks : List Nat := [
  6144, 6144, 6145, 6145, 6145, 6145, 6145, 6145,
  6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
  6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
  6145, 6144, 4097, 2048, 6145, 2049, 2048, 6145,
  2049, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
  6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
  6145, 6145, 6145, 6145, 6145, 4097, 6145, 6145,
  4097, 26214, 26214, 26214, 26214, 26214, 26214, 1749
]

def isInactNat (r : Nat) : Bool :=
  ((copyActiveRowMasks.getD (r / 16) 0 >>> (r % 16)) &&& 1) == 0

def covEntry (j : Nat) : Nat := covTree.getD 0 j
def covLane (j : Nat) : Nat := covEntry j / 4096
def covRow (j : Nat) : Nat := covEntry j / 4 % 1024
def covBeta (j : Nat) : Nat := covEntry j % 4

def bitNat (row j : Nat) : Bool := row.testBit (9 - j)

def expNat (lane : Nat) : Nat :=
  if lane == 27 then 26 else ([1, 3, 5, 7, 9, 11, 15, 17, 19, 21]).getD (lane - 16) 0

def semWeightNat (lane j : Nat) : Nat :=
  3 + 22 * j + if lane == 27 then 16 * (17 + 8 * j) else 0

def towerNat : Nat → Q4
  | 0 => (1, 0, 0, 0)
  | 1 => (0, 1, 0, 0)
  | 2 => (0, 0, 1, 0)
  | _ => (0, 0, 0, 1)

def semTowerNat (lane : Nat) : Q4 :=
  if lane == 27 then (1, 0, 0, 0) else towerNat ((lane - 16) % 4)

def tauNat (j : Nat) : Nat :=
  (j % 4) * 64 + (j / 4 % 4) * 256 + (j / 16 % 4) * 16 + (j / 64 % 4) + (j / 256 % 4) * 4

def invTau56 (row : Nat) : Option Nat :=
  (List.range 56).find? (fun d => tauNat d == row)

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

/-- The 12 coverage lanes in index order `0..11`. -/
def covLanes : List Nat := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28]
def covLaneOfIdx (idx : Nat) : Nat := covLanes.getD idx 0

/-- `alphaSumNat is27 rnd = ∑_{j < rnd} a0[j] * semWeight(lane, j)`. -/
def alphaSumNat (is27 : Bool) : Nat → Q4
  | 0 => q4Zero
  | rnd + 1 =>
    let lane := if is27 then 27 else 16
    q4Add (alphaSumNat is27 rnd) (q4Scale (semWeightNat lane rnd) (a0Nat rnd))

/-- Row-0 prefix `∏_{j < rnd} (1 - a0[j])`. -/
def pref0Nat : Nat → Q4
  | 0 => q4One
  | rnd + 1 => q4Mul (pref0Nat rnd) (q4Sub q4One (a0Nat rnd))

/-- Row-0 value `pref0(rnd) * alphaSum(is27, rnd)^m`. -/
def s0ValNat (is27 : Bool) (rnd m : Nat) : Q4 :=
  q4Mul (pref0Nat rnd) (q4Pow (alphaSumNat is27 rnd) m)

/-- `succ` and `xor12` points for `rawWeight` kinds 1..3. -/
def succCarryNat : Nat → Q4
  | 0 => q4One
  | k + 1 => q4Mul (if k < 10 then a0Nat (9 - k) else q4Zero) (succCarryNat k)

def succPtNat (c : Nat) : Q4 :=
  let carry := succCarryNat (9 - c)
  let ac := q4Mul (a0Nat c) carry
  q4Sub (q4Add (a0Nat c) carry) (q4Add ac ac)

def xor12PtNat (c : Nat) : Q4 :=
  if c == 7 || c == 6 then q4Sub q4One (a0Nat c) else a0Nat c

def rwPtNat (kind c : Nat) : Q4 :=
  match kind with
  | 1 => a0Nat c
  | 2 => succPtNat c
  | _ => xor12PtNat c

def rw0ValNat (kind : Nat) : Q4 :=
  match kind with
  | 1 | 2 | 3 =>
    (List.range 10).foldl (fun acc j => q4Mul acc (q4Sub q4One (rwPtNat kind j))) q4One
  | _ => q4One  -- kind = 4: tau 0 = 0 => d = 0 => a0[8]^0 = 1

/-! ## 1. Constant slot evaluators (`base`, `inactBase`, `c4 = 0`, `lane 28`, `extra`) -/

def baseLimb (j l : Nat) : Nat :=
  if covLane j == 28 then 0
  else q4Limb (q4Mul (semTowerNat (covLane j)) (towerNat (covBeta j))) l

def inactBaseLimb (j l : Nat) : Nat :=
  if isInactNat (covRow j) then baseLimb j l else 0

def towerBaseLimb (j l : Nat) : Nat :=
  q4Limb (towerNat (covBeta j)) l

def inactTowerLimb (j l : Nat) : Nat :=
  if isInactNat (covRow j) then towerBaseLimb j l else 0

def sem0Q4 (lane row : Nat) : Q4 :=
  if lane == 28 then
    match invTau56 row with
    | some d => (if d % 28 == 0 then 1024 else 512, 0, 0, 0)
    | none => q4Zero
  else
    let s := (List.range 10).foldl
      (fun acc j => if bitNat row j then (acc + semWeightNat lane j) % P else acc) 0
    let v := (powP s (expNat lane) + if lane == 27 then 1 else 0) % P
    q4Scale v (semTowerNat lane)

def covC0Limb (j l : Nat) : Nat :=
  let lane := covLane j
  let row := covRow j
  let v := if isInactNat row then q4Sub (sem0Q4 lane row) (sem0Q4 lane 0) else sem0Q4 lane row
  q4Limb (q4Mul v (towerNat (covBeta j))) l

def lane28Limb (c4 j l : Nat) : Nat :=
  if covLane j == 28 then
    match invTau56 (covRow j) with
    | some d =>
      let k := d % 28
      let i := 8 + d / 28
      if 0 < k && c4 == 1 + 27 * i + k - 1 then
        q4Limb (q4Scale (if i == 8 then 2 else 1) (towerNat (covBeta j))) l
      else 0
    | none => 0
  else 0

def extraLimb (j l : Nat) : Nat :=
  match invTau56 (covRow j) with
  | some d =>
    let v := if d < 28 then q4Pow (a0Nat 8) d else q4Pow (a0Nat 9) (d - 28)
    q4Limb (q4Mul v (towerNat (covBeta j))) l
  | none => 0

def basePack (l : Nat) : Nat := packRange (fun j => baseLimb j l) 0 1272
def inactBasePack (l : Nat) : Nat := packRange (fun j => inactBaseLimb j l) 0 1272
def towerBasePack (l : Nat) : Nat := packRange (fun j => towerBaseLimb j l) 0 1272
def inactTowerPack (l : Nat) : Nat := packRange (fun j => inactTowerLimb j l) 0 1272
def extraPack (l : Nat) : Nat := packRange (fun j => extraLimb j l) 0 1272
def covC0Pack (l : Nat) : Nat := packRange (fun j => covC0Limb j l) 0 1272
def lane28Pack (c4 l : Nat) : Nat := packRange (fun j => lane28Limb c4 j l) 0 1272

/-! ## 2. Indexed `MaskId` predicates and precomputed mask tables -/

inductive MaskId where
  | all
  | bit1 (r : Nat)
  | bit0 (r : Nat)
  | t0
  | t1
  | t0Bit1 (jp : Nat)
  | t1Bit1 (jp : Nat)
  | lane (lnIdx : Nat)
  | laneBit0 (lnIdx r : Nat)
  | laneBit1 (lnIdx r : Nat)
  deriving DecidableEq

def maskPred : MaskId → Nat → Bool
  | .all => fun _ => true
  | .bit1 r => fun j => bitNat (covRow j) r
  | .bit0 r => fun j => !bitNat (covRow j) r
  | .t0 => fun j => covLane j != 27 && covLane j != 28
  | .t1 => fun j => covLane j == 27
  | .t0Bit1 jp => fun j => (covLane j != 27 && covLane j != 28) && bitNat (covRow j) jp
  | .t1Bit1 jp => fun j => (covLane j == 27) && bitNat (covRow j) jp
  | .lane idx => fun j => covLane j == covLaneOfIdx idx
  | .laneBit0 idx r => fun j => (covLane j == covLaneOfIdx idx) && !bitNat (covRow j) r
  | .laneBit1 idx r => fun j => (covLane j == covLaneOfIdx idx) && bitNat (covRow j) r

-- Cached tables so each mask is evaluated once per `by decide` call
def maskAllVal : Nat := selectMaskFast 1272 (maskPred .all)
def maskT0Val : Nat := selectMaskFast 1272 (maskPred .t0)
def maskT1Val : Nat := selectMaskFast 1272 (maskPred .t1)
def maskBit1Tbl : List Nat := (List.range 10).map (fun r => selectMaskFast 1272 (maskPred (.bit1 r)))
def maskBit0Tbl : List Nat := (List.range 10).map (fun r => selectMaskFast 1272 (maskPred (.bit0 r)))
def maskT0Bit1Tbl : List Nat := (List.range 10).map (fun r => selectMaskFast 1272 (maskPred (.t0Bit1 r)))
def maskT1Bit1Tbl : List Nat := (List.range 10).map (fun r => selectMaskFast 1272 (maskPred (.t1Bit1 r)))
def maskLaneTbl : List Nat := (List.range 12).map (fun i => selectMaskFast 1272 (maskPred (.lane i)))
def maskLaneBit0Tbl : List Nat :=
  (List.range 120).map (fun k => selectMaskFast 1272 (maskPred (.laneBit0 (k / 10) (k % 10))))
def maskLaneBit1Tbl : List Nat :=
  (List.range 120).map (fun k => selectMaskFast 1272 (maskPred (.laneBit1 (k / 10) (k % 10))))

def maskVal : MaskId → Nat
  | .all => maskAllVal
  | .t0 => maskT0Val
  | .t1 => maskT1Val
  | .bit1 r => maskBit1Tbl.getD r 0
  | .bit0 r => maskBit0Tbl.getD r 0
  | .t0Bit1 jp => maskT0Bit1Tbl.getD jp 0
  | .t1Bit1 jp => maskT1Bit1Tbl.getD jp 0
  | .lane idx => maskLaneTbl.getD idx 0
  | .laneBit0 idx r => maskLaneBit0Tbl.getD (idx * 10 + r) 0
  | .laneBit1 idx r => maskLaneBit1Tbl.getD (idx * 10 + r) 0

def maskedDotId : List (Nat × Nat × MaskId) → Nat → Nat
  | [], acc => acc
  | (c, x, m) :: rest, acc =>
    if c == 0 then maskedDotId rest acc
    else maskedDotId rest (acc + c * (x &&& maskVal m))

/-! ## 3. Term builders for `S_pack`, `R_kind`, and `A_rows` assembly -/

/-- Terms for multiplying packed 4-limb `prev` by `z1` on `bit1 r` and `z0` on `bit0 r`. -/
def bitMulTerms (z1 z0 : Q4) (r : Nat) (prev : List Nat) (l : Nat) : List (Nat × Nat × MaskId) :=
  [ (qMulCoeff z1 l 0, prev.getD 0 0, .bit1 r),
    (qMulCoeff z1 l 1, prev.getD 1 0, .bit1 r),
    (qMulCoeff z1 l 2, prev.getD 2 0, .bit1 r),
    (qMulCoeff z1 l 3, prev.getD 3 0, .bit1 r),
    (qMulCoeff z0 l 0, prev.getD 0 0, .bit0 r),
    (qMulCoeff z0 l 1, prev.getD 1 0, .bit0 r),
    (qMulCoeff z0 l 2, prev.getD 2 0, .bit0 r),
    (qMulCoeff z0 l 3, prev.getD 3 0, .bit0 r) ]

/-- Terms for `S(rnd, m + 1, l) = S(rnd, m) * semanticLinear(rnd)`. -/
def powStepTerms (rnd : Nat) (prev : List Nat) (l : Nat) : List (Nat × Nat × MaskId) :=
  let a0s := alphaSumNat false rnd
  let a1s := alphaSumNat true rnd
  let baseTerms : List (Nat × Nat × MaskId) := [
    (qMulCoeff a0s l 0, prev.getD 0 0, .t0),
    (qMulCoeff a0s l 1, prev.getD 1 0, .t0),
    (qMulCoeff a0s l 2, prev.getD 2 0, .t0),
    (qMulCoeff a0s l 3, prev.getD 3 0, .t0),
    (qMulCoeff a1s l 0, prev.getD 0 0, .t1),
    (qMulCoeff a1s l 1, prev.getD 1 0, .t1),
    (qMulCoeff a1s l 2, prev.getD 2 0, .t1),
    (qMulCoeff a1s l 3, prev.getD 3 0, .t1)
  ]
  let curL := prev.getD l 0
  let tailTerms := ((List.range 10).drop (rnd + 1)).flatMap fun jp =>
    [ (semWeightNat 16 jp, curL, .t0Bit1 jp),
      (semWeightNat 27 jp, curL, .t1Bit1 jp) ]
  baseTerms ++ tailTerms

/-- Terms for assembling `A[4 * c4 + l]` (`1 ≤ c4 ≤ 270`) from `sGet rnd m l` and `inactBaseTbl`. -/
def asmRowTerms (sGet : Nat → Nat → Nat → Nat) (inactBaseTbl : List Nat)
    (c4 l : Nat) : List (Nat × Nat × MaskId) :=
  let rnd := (c4 - 1) / 27
  let k := (c4 - 1) % 27 + 1
  let l28 : List (Nat × Nat × MaskId) :=
    if 217 ≤ c4 then [(1, lane28Pack c4 l, .all)] else []
  let laneTerms := (List.range 11).flatMap fun lnIdx =>
    let ln := covLaneOfIdx lnIdx
    let e := expNat ln
    let is27 := ln == 27
    let w := semWeightNat ln rnd
    let t1 : List (Nat × Nat × MaskId) :=
      if k ≤ e then
        let ck := mulP (chooseNat e k % P) (powP w k)
        [(ck, sGet rnd (e - k) l, .laneBit0 lnIdx rnd)]
      else []
    let t2 : List (Nat × Nat × MaskId) :=
      if k - 1 ≤ e then
        let ckm := mulP (chooseNat e (k - 1) % P) (powP w (k - 1))
        [ (ckm, sGet rnd (e - (k - 1)) l, .laneBit1 lnIdx rnd),
          (negP ckm, sGet rnd (e - (k - 1)) l, .laneBit0 lnIdx rnd) ]
      else []
    let t3 : List (Nat × Nat × MaskId) :=
      if is27 && k == 1 then
        [ (1, sGet rnd 0 l, .laneBit1 lnIdx rnd),
          (P - 1, sGet rnd 0 l, .laneBit0 lnIdx rnd) ]
      else []
    let r0a := if k ≤ e then
        let ck := mulP (chooseNat e k % P) (powP w k)
        q4Scale ck (s0ValNat is27 rnd (e - k))
      else q4Zero
    let r0b := if k - 1 ≤ e then
        let ckm := mulP (chooseNat e (k - 1) % P) (powP w (k - 1))
        q4Sub r0a (q4Scale ckm (s0ValNat is27 rnd (e - (k - 1))))
      else r0a
    let r0 := if is27 && k == 1 then q4Sub r0b (s0ValNat is27 rnd 0) else r0b
    let negR0 := q4Neg r0
    let t4 : List (Nat × Nat × MaskId) :=
      if negR0 == q4Zero then []
      else
        [ (qMulCoeff negR0 l 0, inactBaseTbl.getD 0 0, .lane lnIdx),
          (qMulCoeff negR0 l 1, inactBaseTbl.getD 1 0, .lane lnIdx),
          (qMulCoeff negR0 l 2, inactBaseTbl.getD 2 0, .lane lnIdx),
          (qMulCoeff negR0 l 3, inactBaseTbl.getD 3 0, .lane lnIdx) ]
    t1 ++ t2 ++ t3 ++ t4
  l28 ++ laneTerms

/-- Terms for assembling `A[coord]` (`1084 ≤ coord < 1272`) from `rFinal` (kinds 1..4) and `inactTowerTbl`. -/
def rwRowTerms (rFinal : Nat → Nat → Nat) (inactTowerTbl : List Nat)
    (coord : Nat) : List (Nat × Nat × MaskId) :=
  let lnIdx := (coord - 1084) / 16
  let kind := 1 + ((coord - 1084) % 16) / 4
  let l := (coord - 1084) % 4
  let negR0 := q4Neg (rw0ValNat kind)
  [ (1, rFinal kind l, .lane lnIdx),
    (qMulCoeff negR0 l 0, inactTowerTbl.getD 0 0, .lane lnIdx),
    (qMulCoeff negR0 l 1, inactTowerTbl.getD 1 0, .lane lnIdx),
    (qMulCoeff negR0 l 2, inactTowerTbl.getD 2 0, .lane lnIdx),
    (qMulCoeff negR0 l 3, inactTowerTbl.getD 3 0, .lane lnIdx) ]

/-! ## 4. Fast `Bool` checkers for certificate modules -/

def checkSlotBounds32 (hi32 x : Nat) : Bool :=
  (x >>> (80 * 1272) == 0) && (x &&& hi32 == 0)

def checkSlotBounds48 (hi48 x : Nat) : Bool :=
  (x >>> (80 * 1272) == 0) && (x &&& hi48 == 0)

def checkMaskedEq (hi32 hi48 : Nat) (ts : List (Nat × Nat × MaskId)) (y q : Nat) : Bool :=
  checkSlotBounds32 hi32 y && checkSlotBounds48 hi48 q &&
  (maskedDotId ts 0 == y + P * q)

end AspisG36.Guard3EvalCore
