import AspisHonestBlockPlacement
import AspisHonestHashChain
import AspisHonestLinkedTrace
import AspisHonestAppendTrace

/-! One trace containing the chosen owner, input, nullifier, change, append
and membership blocks. These are actual model hash calls, kept symbolic.
Production copy/LogUp closure is a separate obligation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestDigestPlacement
open R0P AspisR1 HonestBlockPlacement
abbrev K := HonestSpend.M31
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

def membershipSeed (d : HonestSpend.Data) : Trace K :=
  HonestScheduleTrace.seed (HonestSpend.statement d)
    (HonestNodeTrace.seed
      (HonestPathTrace.fill (HonestValueTrace.putValues (HonestAssetTrace.seed d))
        (HonestMembershipTrace.current (HonestSpend.inputCommitment d) HonestSpend.path) HonestSpend.path)
      (HonestMembershipTrace.left (HonestSpend.inputCommitment d) HonestSpend.path)
      (HonestMembershipTrace.right (HonestSpend.inputCommitment d) HonestSpend.path))

def appendSeed (d : HonestSpend.Data) : Trace K :=
  HonestScheduleTrace.seed (HonestSpend.statement d)
    (HonestNodeTrace.seed (HonestLinkedTrace.trace d) (HonestAppendTrace.left d) HonestAppendTrace.right)

def sources (d : HonestSpend.Data) (b : Fin 57) : Source K :=
  if b.val = 0 then
    ⟨HonestHashChain.seed (spongeInit 0x4153_0001 8) (fun _ => d.sk), 0⟩
  else if h : 1 ≤ b.val ∧ b.val < 4 then
    ⟨HonestHashChain.seed (spongeInit 0x4153_0003 18)
      (HonestHashChain.noteChunks (ownerKey d.sk) 2 d.asset d.salt), ⟨b.val-1, by omega⟩⟩
  else if h : 25 ≤ b.val ∧ b.val < 27 then
    ⟨HonestHashChain.seed (spongeInit 0x4153_0002 16) (fun n => if n = 0 then d.sk else d.salt),
      ⟨b.val-25, by omega⟩⟩
  else if h : 30 ≤ b.val ∧ b.val < 33 then
    ⟨HonestHashChain.seed (spongeInit 0x4153_0003 18)
      (HonestHashChain.noteChunks d.changeOwner 1 d.asset d.changeSalt), ⟨b.val-30, by omega⟩⟩
  else if 33 ≤ b.val ∧ b.val < 54 then ⟨appendSeed d, b⟩
  else ⟨membershipSeed d, b⟩

def trace (d : HonestSpend.Data) : Trace K :=
  HonestBlockPlacement.trace (sources d) (HonestLinkedTrace.trace d)

theorem poseidon_holds (d : HonestSpend.Data) :
    Holds poseidonScalarFamily (HonestSpend.statement d) (trace d) :=
  HonestBlockPlacement.poseidon_holds _ _ _

theorem late_read (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024) (h : 57 ≤ b.val/16) :
    trace d c b = HonestLinkedTrace.trace d c b :=
  HonestBlockPlacement.preserves_late _ _ _ _ h

theorem owner_read (d : HonestSpend.Data) (r : Fin 16) :
    poseidonState (trace d) 0 r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0001 8) (fun _ => d.sk)) 0 r := by
  rw [trace, HonestBlockPlacement.state_read]
  rfl

theorem input_read (d : HonestSpend.Data) (b : Fin 3) (r : Fin 16) :
    poseidonState (trace d) ⟨1+b.val, by omega⟩ r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0003 18)
        (HonestHashChain.noteChunks (ownerKey d.sk) 2 d.asset d.salt)) (b.castLE (by omega)) r := by
  rw [trace, HonestBlockPlacement.state_read]
  have hz : 1+b.val ≠ 0 := by omega
  simp only [sources, hz, ite_eq_right, dite_eq_left (show 1 ≤ 1+b.val ∧ 1+b.val < 4 by omega)]
  have he : 1+b.val-1 = b.val := by omega
  simp only [he]
  rfl

theorem nullifier_read (d : HonestSpend.Data) (b : Fin 2) (r : Fin 16) :
    poseidonState (trace d) ⟨25+b.val, by omega⟩ r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0002 16) (fun n => if n = 0 then d.sk else d.salt))
      (b.castLE (by omega)) r := by
  rw [trace, HonestBlockPlacement.state_read]
  simp only [sources, ite_eq_right (show 25+b.val ≠ 0 by omega),
    dite_eq_right (show ¬ (1 ≤ 25+b.val ∧ 25+b.val < 4) by omega),
    dite_eq_left (show 25 ≤ 25+b.val ∧ 25+b.val < 27 by omega)]
  have he : 25+b.val-25 = b.val := by omega
  simp only [he]
  rfl

theorem change_read (d : HonestSpend.Data) (b : Fin 3) (r : Fin 16) :
    poseidonState (trace d) ⟨30+b.val, by omega⟩ r = poseidonState
      (HonestHashChain.trace (spongeInit 0x4153_0003 18)
        (HonestHashChain.noteChunks d.changeOwner 1 d.asset d.changeSalt)) (b.castLE (by omega)) r := by
  rw [trace, HonestBlockPlacement.state_read]
  simp only [sources, ite_eq_right (show 30+b.val ≠ 0 by omega),
    dite_eq_right (show ¬ (1 ≤ 30+b.val ∧ 30+b.val < 4) by omega),
    dite_eq_right (show ¬ (25 ≤ 30+b.val ∧ 30+b.val < 27) by omega),
    dite_eq_left (show 30 ≤ 30+b.val ∧ 30+b.val < 33 by omega)]
  have he : 30+b.val-30 = b.val := by omega
  simp only [he]
  rfl

theorem append_read (d : HonestSpend.Data) (b : Fin 57) (hb : 33 ≤ b.val ∧ b.val < 54)
    (r : Fin 16) : poseidonState (trace d) b r =
      poseidonState (HonestAppendTrace.trace d (HonestLinkedTrace.trace d)) b r := by
  rw [trace, HonestBlockPlacement.state_read]
  simp only [sources, ite_eq_right (show b.val ≠ 0 by omega),
    dite_eq_right (show ¬ (1 ≤ b.val ∧ b.val < 4) by omega),
    dite_eq_right (show ¬ (25 ≤ b.val ∧ b.val < 27) by omega),
    dite_eq_right (show ¬ (30 ≤ b.val ∧ b.val < 33) by omega), ite_eq_left hb]
  rfl

theorem membership_read (d : HonestSpend.Data) (b : Fin 57)
    (hb : (4 ≤ b.val ∧ b.val < 25) ∨ 54 ≤ b.val) (r : Fin 16) :
    poseidonState (trace d) b r = poseidonState (HonestLinkedTrace.trace d) b r := by
  rw [trace, HonestBlockPlacement.state_read]
  simp only [sources, ite_eq_right (show b.val ≠ 0 by omega),
    dite_eq_right (show ¬ (1 ≤ b.val ∧ b.val < 4) by omega),
    dite_eq_right (show ¬ (25 ≤ b.val ∧ b.val < 27) by omega),
    dite_eq_right (show ¬ (30 ≤ b.val ∧ b.val < 33) by omega),
    ite_eq_right (show ¬ (33 ≤ b.val ∧ b.val < 54) by omega)]
  rfl

/-- Every public hash-output call, at the model's actual addresses. -/
theorem output_bindings (d : HonestSpend.Data) :
    (∀ i : Fin 8, trace d (i.castAdd 21) 907 = (HonestSpend.statement d).anchor i) ∧
    (∀ i : Fin 8, trace d (i.castAdd 21) 427 = (HonestSpend.statement d).nullifier i) ∧
    (∀ i : Fin 8, trace d (i.castAdd 21) 523 = (HonestSpend.statement d).change i) ∧
    (∀ i : Fin 8, trace d (i.castAdd 21) 859 = (HonestSpend.statement d).nextRoot i) ∧
    (∀ i : Fin 8, trace d (i.castAdd 21) 539 = (HonestSpend.statement d).nextFrontier 0 i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (congrFun (membership_read d 56 (Or.inr (by decide)) 11) (i.castAdd 8)).trans
      (HonestLinkedTrace.anchor_binding d i)
  · have h := nullifier_read d 1 11
    have ho := HonestHashChain.chosen_nullifier_output d
    exact fun i => congrFun ((congrArg digestOf h).trans ho) i
  · have h := change_read d 2 11
    have ho := HonestHashChain.note_output (HonestSpend.statement d) d.changeOwner 1 d.asset d.changeSalt
    exact fun i => congrFun ((congrArg digestOf h).trans ho) i
  · intro i
    exact (congrFun (append_read d 53 (by decide) 11) (i.castAdd 8)).trans
      (HonestAppendTrace.next_root d _ i)
  · intro i
    exact (congrFun (append_read d 33 (by decide) 11) (i.castAdd 8)).trans
      (HonestAppendTrace.carry d _ i)

#print axioms poseidon_holds
#print axioms late_read
#print axioms owner_read
#print axioms input_read
#print axioms nullifier_read
#print axioms change_read
#print axioms append_read
#print axioms membership_read
#print axioms output_bindings
end AspisRefine.HonestDigestPlacement
