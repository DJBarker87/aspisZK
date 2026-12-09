import AspisRefusalPackedCoreG36

/-!
# G36 Fast Single-Pass Packed-Nat LU Row Checker

Pure-`Init` extension of `AspisRefusalPackedCoreG36` (kept in a separate module so
already-compiled `U`, `A`, and `Eval` certificates are not invalidated).

`checkLURowFast` traverses `lRow : BTree Nat` structurally in a single pass:
- eliminates all `lRow.getD` tree lookups (`O(N)` instead of `O(N log N)`),
- skips `L[i, k] == 0` entries (skipping `uShifted.getD`, shift, multiply, add),
- checks `v < 2^31` and tree node lengths in the same pass,
- implies `checkLURow` identically so `scheduledChart_of_packed_LU` and
  `det_ne_zero_of_packed_LU` apply verbatim.
-/

set_option autoImplicit false

namespace AspisG36.PackedCore

def checkLLeafFast (uShifted : BTree Nat) : Nat → Nat → Nat → List Nat → Bool × Nat × Nat
  | _, len, acc, [] => (true, len, acc)
  | k, len, acc, v :: vs =>
    if v < 2147483648 then
      let acc' := if v == 0 then acc else acc + v * (uShifted.getD 0 k <<< (80 * k))
      checkLLeafFast uShifted (k + 1) (len + 1) acc' vs
    else (false, 0, 0)

def checkLTreeFast (uShifted : BTree Nat) : Nat → BTree Nat → Bool × Nat × Nat
  | base, .leaf xs => checkLLeafFast uShifted base 0 0 xs
  | base, .node ll l r =>
    let (okL, lenL, sumL) := checkLTreeFast uShifted base l
    if okL && (lenL == ll) then
      let (okR, lenR, sumR) := checkLTreeFast uShifted (base + ll) r
      (okR, lenL + lenR, sumL + sumR)
    else (false, 0, 0)

def checkLURowFast (n hi48 : Nat) (uShifted : BTree Nat)
    (i : Nat) (lRow : BTree Nat) (aP qP : Nat) : Bool :=
  let (ok, len, s) := checkLTreeFast uShifted 0 lRow
  ok && (len == i + 1) &&
  (lRow.getD 0 i == 1) &&
  (qP >>> (80 * n) == 0) &&
  (qP &&& hi48 == 0) &&
  (s == aP + P * qP)

/-- Extract the `k`-th 32-bit slot of a packed `L`-row `Nat`. -/
def lSlot (x k : Nat) : Nat := (x >>> (32 * k)) &&& 4294967295

/-- Binary-splitting traversal of a 32-bit-packed `L` row (`len ≤ 2^(fuel - 1)`),
skipping zero subtrees in O(1), checking every slot `< 2^31`, and summing `L[i,k] * (u_k <<< 80*k)`. -/
def checkLPackAux (uShifted : BTree Nat) : Nat → Nat → Nat → Nat → Bool × Nat
  | 0, _, _, _ => (false, 0)
  | _ + 1, _, 0, _ => (true, 0)
  | _ + 1, k, 1, x =>
    if x == 0 then (true, 0)
    else if x < 2147483648 then (true, x * (uShifted.getD 0 k <<< (80 * k)))
    else (false, 0)
  | fuel + 1, k, len, x =>
    if x == 0 then (true, 0)
    else
      let half := len / 2
      let hi := x >>> (32 * half)
      let lo := x - (hi <<< (32 * half))
      let (okL, sL) := checkLPackAux uShifted fuel k half lo
      if okL then
        let (okR, sR) := checkLPackAux uShifted fuel (k + half) (len - half) hi
        (okR, sL + sR)
      else (false, 0)

/-- Check one LU row `i` with a 32-bit-packed `L` row `lPack` (avoiding `List.cons` `.olean` bloat).
Checking `lPack >>> (32 * i) == 1` simultaneously verifies `L[i, i] = 1` and `lPack < 2^(32*(i+1))`. -/
def checkLURowPack32 (n hi48 : Nat) (uShifted : BTree Nat)
    (i lPack aP qP : Nat) : Bool :=
  if lPack >>> (32 * i) == 1 then
    let (ok, s) := checkLPackAux uShifted 12 0 (i + 1) lPack
    ok &&
    (qP >>> (80 * n) == 0) &&
    (qP &&& hi48 == 0) &&
    (s == aP + P * qP)
  else false

end AspisG36.PackedCore
