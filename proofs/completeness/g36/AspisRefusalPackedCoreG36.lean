import Init

/-!
# G36 Pure-`Init` Packed-Nat Core Definitions (Depth-Bounded for Default `maxRecDepth = 512`)

Zero Mathlib or project-proof imports so certificate modules (`U`, `A`, `LU`, `Eval`)
stay around 1–2 GiB RSS during kernel `by decide` checks.
All large-index operations (`repSlot`, `packRange`, `allRange`, `sumRange`, `BTree`)
use structural `fuel = 16` binary splitting (recursion depth ≤ 16 << 512).
-/

set_option autoImplicit false

namespace AspisG36.PackedCore

abbrev P : Nat := 2147483647
abbrev W : Nat := 80
abbrev SLOT_MASK : Nat := (1 <<< 80) - 1

/-- Extract the `j`-th 80-bit slot of a packed `Nat`. -/
def slot (x j : Nat) : Nat := (x >>> (80 * j)) &&& SLOT_MASK

/-- Binary-tree node for packing two sub-blocks without `List.cons` recursion depth. -/
def p2 (s a b : Nat) : Nat := a + (b <<< s)

/-- Balanced binary tree with small leaf lists (depth ≤ 10 for `n = 1272`). -/
inductive BTree (α : Type) where
  | leaf (xs : List α)
  | node (leftLen : Nat) (l r : BTree α)

def BTree.getD {α : Type} (d : α) : BTree α → Nat → α
  | .leaf xs, i => xs.getD i d
  | .node ll l r, i => if i < ll then l.getD d i else r.getD d (i - ll)

/-- Structural-fuel binary-splitting universal check over `[lo, lo + len)`. -/
def allRangeAux : Nat → (Nat → Bool) → Nat → Nat → Bool
  | 0, _, _, _ => false
  | _ + 1, _, _, 0 => true
  | _ + 1, p, lo, 1 => p lo
  | fuel + 1, p, lo, n + 2 =>
    let half := (n + 2) / 2
    allRangeAux fuel p lo half && allRangeAux fuel p (lo + half) (n + 2 - half)

def allRange (p : Nat → Bool) (lo len : Nat) : Bool := allRangeAux 16 p lo len

/-- Structural-fuel balanced sum `∑ k ∈ [lo, lo + len), f k` (depth ≤ 16 << 512). -/
def sumRangeAux : Nat → (Nat → Nat) → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _ + 1, _, _, 0 => 0
  | _ + 1, f, lo, 1 => f lo
  | fuel + 1, f, lo, n + 2 =>
    let half := (n + 2) / 2
    sumRangeAux fuel f lo half + sumRangeAux fuel f (lo + half) (n + 2 - half)

def sumRange (f : Nat → Nat) (lo len : Nat) : Nat := sumRangeAux 16 f lo len

/-- Structural-fuel binary-doubling replication of a single 80-bit slot `n` times. -/
def repSlotAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _, _, 0 => 0
  | fuel + 1, val, n + 1 =>
    let half := (n + 1) / 2
    let h := repSlotAux fuel val half
    if (n + 1) % 2 == 0 then h + (h <<< (80 * half))
    else val + ((h + (h <<< (80 * half))) <<< 80)

def repSlot (val n : Nat) : Nat := repSlotAux 16 val n

/-- Fast computable high-bits mask for `n` slots of width `80`, masking bits `[s, 80)`. -/
def hiMaskFast (n s : Nat) : Nat := repSlot ((2 ^ (80 - s) - 1) * 2 ^ s) n

/-- Structural-fuel divide-and-conquer range packer: `∑ j < len, f (lo + j) * 2^(80*j)`. -/
def packRangeAux : Nat → (Nat → Nat) → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _ + 1, _, _, 0 => 0
  | _ + 1, f, lo, 1 => f lo
  | fuel + 1, f, lo, n + 2 =>
    let half := (n + 2) / 2
    packRangeAux fuel f lo half + (packRangeAux fuel f (lo + half) (n + 2 - half) <<< (80 * half))

def packRange (f : Nat → Nat) (lo len : Nat) : Nat := packRangeAux 16 f lo len

/-- Fast computable slot-selection mask for boolean predicate `p`. -/
def selectMaskFast (n : Nat) (p : Nat → Bool) : Nat :=
  packRange (fun j => if p j then SLOT_MASK else 0) 0 n

/-- Computable masked linear combination `∑ (c, x, m) ∈ ts, c * (x &&& m)` (for short lists `len ≤ 80`). -/
def maskedDot : List (Nat × Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (c, x, m) :: rest, acc => maskedDot rest (acc + c * (x &&& m))

/-- Entry `(l, lp)` of the 4×4 `M31` multiplication matrix of `z = (a, b, c, d)` in `QM31`,
reduced to `[0, P)` so every coefficient is nonnegative. -/
def qMulCoeff (z : Nat × Nat × Nat × Nat) (l lp : Nat) : Nat :=
  let a := z.1 % P
  let b := z.2.1 % P
  let c := z.2.2.1 % P
  let d := z.2.2.2 % P
  let neg := fun v => (P - v % P) % P
  let sub := fun u v => (u % P + (P - v % P)) % P
  let add := fun u v => (u % P + v % P) % P
  match l, lp with
  | 0, 0 => a
  | 0, 1 => neg b
  | 0, 2 => sub (add c c) d
  | 0, 3 => neg (add c (add d d))
  | 1, 0 => b
  | 1, 1 => a
  | 1, 2 => add c (add d d)
  | 1, 3 => sub (add c c) d
  | 2, 0 => c
  | 2, 1 => neg d
  | 2, 2 => a
  | 2, 3 => neg b
  | 3, 0 => d
  | 3, 1 => c
  | 3, 2 => b
  | 3, 3 => a
  | _, _ => 0

/-- Check `uShifted : BTree Nat` over `0..n-1`: shifted rows `u = us <<< (80*k)` fit in
`80*n` bits, all slots `< 2^32`, and every diagonal entry satisfies `0 < U[k,k] < P`. -/
def checkUShifted (n : Nat) (hi32 : Nat) (uShifted : BTree Nat) : Bool :=
  allRange (fun k =>
    let us := uShifted.getD 0 k
    let u := us <<< (80 * k)
    let diag := us &&& SLOT_MASK
    (u >>> (80 * n) == 0) && (u &&& hi32 == 0) && (0 < diag) && (diag < P)) 0 n

/-- Check `aRows : BTree Nat` over `0..len-1`: every row fits in `80*n` bits and has slots `< 2^32`. -/
def checkARows (n len : Nat) (hi32 : Nat) (aRows : BTree Nat) : Bool :=
  allRange (fun i =>
    let a := aRows.getD 0 i
    (a >>> (80 * n) == 0) && (a &&& hi32 == 0)) 0 len

/-- Check one LU row `i` using balanced `sumRange` over `k ∈ [0, i+1)` (depth ≤ 16 << 512). -/
def checkLURow (n : Nat) (hi48 : Nat) (uShifted : BTree Nat)
    (i : Nat) (lRow : BTree Nat) (aP qP : Nat) : Bool :=
  (lRow.getD 0 i == 1) &&
  (allRange (fun k => lRow.getD 0 k < 2147483648) 0 (i + 1)) &&
  (qP >>> (80 * n) == 0) &&
  (qP &&& hi48 == 0) &&
  (sumRange (fun k =>
    let v := lRow.getD 0 k
    if v == 0 then 0 else v * (uShifted.getD 0 k <<< (80 * k))) 0 (i + 1) == aP + P * qP)

/-- Check a chunk of LU rows `[lo, lo + len)`. -/
def checkLUChunk (n : Nat) (hi48 : Nat) (uShifted : BTree Nat)
    (lo len : Nat) (aRowOf : Nat → Nat) (lqSlice : BTree (BTree Nat × Nat)) : Bool :=
  allRange (fun off =>
    let (lRow, qP) := lqSlice.getD (.leaf [], 0) off
    checkLURow n hi48 uShifted (lo + off) lRow (aRowOf off) qP) 0 len

end AspisG36.PackedCore
