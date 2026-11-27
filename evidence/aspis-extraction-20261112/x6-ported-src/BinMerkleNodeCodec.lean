import BinMerkle32Path
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD
import Lean.Elab.Tactic.Omega

/-! Mirrors `MerkleNodeCodec.lean`; see design/BIN-COMMITMENT-MODEL-20261019.md for line pins.
 Constructive fixed-width reader and exact node-input re-encoding guard. -/
set_option autoImplicit false
namespace AspisR1.BinMerkleNodeCodec

open BinMerkle32Path

def readChildren (input : List Byte) : Children :=
  fun child byte => (input[1 + child.val * 33 + byte.val]?).getD 0

def parse (input : List Byte) : Option Children :=
  let cs := readChildren input
  if nodeInput cs = input then some cs else none

theorem readChildren_nodeInput (cs : Children) :
    readChildren (nodeInput cs) = cs := by
  funext child byte
  have hidx : child.val * 33 + byte.val < 65 := by omega
  change ((0x12 : Byte) :: List.ofFn (childByte cs))[1 + child.val * 33 + byte.val]?.getD 0 =
    cs child byte
  rw [show 1 + child.val * 33 + byte.val = (child.val * 33 + byte.val) + 1 by omega,
    List.getElem?_cons_succ]
  simp only [List.getElem?_ofFn]
  rw [dif_pos hidx]
  exact childByte_operand cs child byte

theorem parse_nodeInput (cs : Children) : parse (nodeInput cs) = some cs := by
  simp [parse, readChildren_nodeInput]

theorem parse_sound {input : List Byte} {cs : Children}
    (h : parse input = some cs) : nodeInput cs = input := by
  unfold parse at h
  dsimp only at h
  by_cases hguard : nodeInput (readChildren input) = input
  · simp [hguard] at h
    subst cs
    exact hguard
  · simp [hguard] at h


#print axioms readChildren_nodeInput
#print axioms parse_nodeInput
#print axioms parse_sound

end AspisR1.BinMerkleNodeCodec
