import AspisRRKS23Auth
import BinRawByteCollisionTargets

/-! The old recovery collision targets do not parse the item-29 node layout. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS60
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.UniformStateFirstHit
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisRR.RoundKS9

theorem old_parser_rejects_nodeC (l r : State) :
    BinMerkleNodeCodec.parse (nodeC 0xFF l r) = none := by
  cases h : BinMerkleNodeCodec.parse (nodeC 0xFF l r) with
  | none => rfl
  | some cs =>
    have e := BinMerkleNodeCodec.parse_sound h
    have lens := congrArg List.length e
    rw [BinMerkle32Path.nodeInput_length, nodeC_length] at lens
    omega

theorem old_child_target_rejects_nodeC (j : Fin 2) (l r : State) :
    BinRawByteCollisionTargets.child j (nodeC 0xFF l r) = none := by
  simp [BinRawByteCollisionTargets.child, old_parser_rejects_nodeC]

def nodeCTarget (j : Fin 5) (input : Bytes) : Option State :=
  if j.val = 0 then BinRawByteCollisionTargets.fixed 1 input
  else if j.val = 1 then BinRawByteCollisionTargets.fixed 34 input
  else BinRawByteCollisionTargets.pred j input

theorem nodeC_target_left (l r : State) :
    nodeCTarget 0 (nodeC 0xFF l r) = some l := by
  change BinRawByteCollisionTargets.fixed 1 (nodeC 0xFF l r) = some l
  have e : nodeC 0xFF l r = [0x12] ++ bytes l ++ ([0xFF] ++ bytes r) := by
    simp only [nodeC, List.append_assoc]
  rw [e]
  exact BinRawByteCollisionTargets.fixed_frame 1 [0x12] l ([0xFF] ++ bytes r) rfl

theorem nodeC_target_right (l r : State) :
    nodeCTarget 1 (nodeC 0xFF l r) = some r := by
  change BinRawByteCollisionTargets.fixed 34 (nodeC 0xFF l r) = some r
  have e : nodeC 0xFF l r = ([0x12] ++ bytes l ++ [0xFF]) ++ bytes r ++ [] := by
    simp only [nodeC, List.append_assoc, List.append_nil]
  rw [e]
  exact BinRawByteCollisionTargets.fixed_frame 34 ([0x12] ++ bytes l ++ [0xFF]) r []
    (by simp [bytes_length])

theorem nodeC_collision_mass {O : Type} (iv : State) (Q : Nat)
    (p : Program Bytes State O)
    (hQ : ∀ H : Bytes → State, firstReads emptyTable (eval H p).1 ≤ Q) :
    lazyMean p emptyTable (fun v => indicator
      (hitsBad (AllAddressCollision.bad iv nodeCTarget Q) emptyTable v.1)) ≤
        6 * (Q : ℚ)^2 / (256^32 : ℚ) := by
  have h := AllAddressCollision.mass iv nodeCTarget Q p hQ
  rw [state_card] at h
  calc
    _ ≤ ((5 : ℚ) + 1) * (Q : ℚ)^2 / (256^32 : ℚ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    _ = 6 * (Q : ℚ)^2 / (256^32 : ℚ) := by ring

#print axioms nodeC_target_left
#print axioms nodeC_target_right
#print axioms nodeC_collision_mass
#print axioms old_parser_rejects_nodeC
#print axioms old_child_target_rejects_nodeC
end AspisRR.RoundKS60
end
