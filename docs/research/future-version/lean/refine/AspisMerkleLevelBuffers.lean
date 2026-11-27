import AspisMerkleLevelBody

/-! Symbolic unread ranges for the level-loop invariant. The carried index is
separate from the mutable index at the current cursor. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortFrozenOrder

def bufferRange (idx : Indices) (cur : Digests) (start len : Nat) : Live :=
  List.ofFn (fun j : Fin len =>
    (idx.val[start+j.val]!.val, stateOf cur.val[start+j.val]!))

theorem bufferRange_zero (idx : Indices) (cur : Digests) (start : Nat) :
    bufferRange idx cur start 0 = [] := by simp [bufferRange]

theorem bufferRange_succ (idx : Indices) (cur : Digests) (start len : Nat) :
    bufferRange idx cur start (len+1) =
      (idx.val[start]!.val, stateOf cur.val[start]!) :: bufferRange idx cur (start+1) len := by
  simp only [bufferRange, List.ofFn_succ]
  congr 1
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Writes behind the unread range leave that entire range unchanged. -/
theorem bufferRange_write (idx : Indices) (cur : Digests) (start len w : Nat)
    (value : U32) (behind : w < start) :
    bufferRange (Array.from (idx.val.set w value) (by simp [idx.property]))
      cur start len = bufferRange idx cur start len := by
  unfold bufferRange
  apply congrArg List.ofFn
  funext j
  simp only [Array.from_val]
  have ne : w ≠ start+j.val := by omega
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne ne]

/-- The source has already saved index[i] before a possible write at w=i. -/
def pendingLive (idx : Indices) (cur : Digests) (n i : Nat) (carried : U32) : Live :=
  if i < n then (carried.val, stateOf cur.val[i]!) ::
    bufferRange idx cur (i+1) (n-i-1) else []

theorem pendingLive_length (idx : Indices) (cur : Digests) (n i : Nat) (carried : U32) :
    (pendingLive idx cur n i carried).length = n-i := by
  by_cases active : i < n
  · simp [pendingLive, active, bufferRange]; omega
  · simp [pendingLive, active]; omega

theorem pendingLive_range (idx : Indices) (cur : Digests) (n i : Nat) :
    pendingLive idx cur n i idx.val[i]! = bufferRange idx cur i (n-i) := by
  by_cases active : i < n
  · have h : n-i = (n-i-1)+1 := by omega
    rw [h, bufferRange_succ]
    simp [pendingLive, active]
  · have h : n-i = 0 := by omega
    simp [pendingLive, active, h, bufferRange_zero]

/-- The next carried index is read before writing the consumed prefix. -/
theorem pendingLive_write_next (idx : Indices) (cur : Digests) (n j w : Nat)
    (value : U32) (behind : w < j) :
    pendingLive (Array.from (idx.val.set w value) (by simp [idx.property]))
      cur n j (if j < n then idx.val[j]! else 0#u32) =
      bufferRange idx cur j (n-j) := by
  by_cases active : j < n
  · simp only [if_pos active, pendingLive, active, ↓reduceIte]
    rw [bufferRange_write idx cur (j+1) (n-j-1) w value (by omega)]
    simpa only [pendingLive, if_pos active] using pendingLive_range idx cur n j
  · simp [pendingLive, active, show n-j = 0 by omega, bufferRange_zero]

theorem pendingLive_single (idx : Indices) (cur : Digests) (n i : Nat)
    (carried : U32) (active : i < n) :
    pendingLive idx cur n i carried =
      (carried.val, stateOf cur.val[i]!) :: bufferRange idx cur (i+1) (n-(i+1)) := by
  simp [pendingLive, active, Nat.sub_sub]

theorem pendingLive_pair (idx : Indices) (cur : Digests) (n i : Nat)
    (carried : U32) (active : i+1 < n) :
    pendingLive idx cur n i carried =
      (carried.val, stateOf cur.val[i]!) ::
      (idx.val[i+1]!.val, stateOf cur.val[i+1]!) ::
      bufferRange idx cur (i+2) (n-(i+2)) := by
  rw [pendingLive_single idx cur n i carried (by omega)]
  have h : n-(i+1) = (n-(i+2))+1 := by omega
  rw [h, bufferRange_succ]

#print axioms bufferRange_zero
#print axioms bufferRange_succ
#print axioms bufferRange_write
#print axioms pendingLive_length
#print axioms pendingLive_range
#print axioms pendingLive_write_next
#print axioms pendingLive_single
#print axioms pendingLive_pair
end AspisRefine.Merkle
end
