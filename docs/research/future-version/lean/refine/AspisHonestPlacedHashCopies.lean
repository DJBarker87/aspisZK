import AspisHonestDigestPlacement

/-! Full-state sponge carries and owner-to-note linkage at the actual global
blocks. The permutation remains opaque throughout these copy proofs. -/
set_option autoImplicit false
namespace AspisRefine.HonestPlacedHashCopies
open R0P AspisR1 HonestDigestPlacement
attribute [local irreducible] poseidonPermutation poseidonTransition

theorem input_copy (d : HonestSpend.Data) (i : Fin 2) :
    poseidonState (trace d) ⟨1+i.val, by omega⟩ 11 =
      poseidonState (trace d) ⟨2+i.val, by omega⟩ 0 := by
  have hp := input_read d i.castSucc 11
  have hc := input_read d i.succ 0
  have he : 1+(i.val+1) = 2+i.val := by omega
  simp only [Fin.val_castSucc] at hp
  simp only [Fin.val_succ, he] at hc
  rw [hp, hc, HonestHashChain.output (HonestSpend.statement d), HonestHashChain.initial_read]
  rfl

theorem change_copy (d : HonestSpend.Data) (i : Fin 2) :
    poseidonState (trace d) ⟨30+i.val, by omega⟩ 11 =
      poseidonState (trace d) ⟨31+i.val, by omega⟩ 0 := by
  have hp := change_read d i.castSucc 11
  have hc := change_read d i.succ 0
  have he : 30+(i.val+1) = 31+i.val := by omega
  simp only [Fin.val_castSucc] at hp
  simp only [Fin.val_succ, he] at hc
  rw [hp, hc, HonestHashChain.output (HonestSpend.statement d), HonestHashChain.initial_read]
  rfl

theorem nullifier_copy (d : HonestSpend.Data) :
    poseidonState (trace d) 25 11 = poseidonState (trace d) 26 0 := by
  have hp := nullifier_read d 0 11
  have hc := nullifier_read d 1 0
  change poseidonState (trace d) 25 11 = _ at hp
  change poseidonState (trace d) 26 0 = _ at hc
  rw [hp, hc, HonestHashChain.output (HonestSpend.statement d), HonestHashChain.initial_read]
  rfl

/-- The note consumes this trace's owner-key output, not an unrelated digest. -/
theorem owner_note (d : HonestSpend.Data) :
    digestOf (poseidonState (trace d) 0 11) = AppendNode.left (trace d) 1 := by
  rw [owner_read]
  have ho := HonestHashChain.owner_output (HonestSpend.statement d) d.sk
  rw [ho]
  funext i
  have h := input_read d 0 12
  change poseidonState (trace d) 1 12 = _ at h
  have ha := congrFun (h.trans (HonestHashChain.absorption_read _ _ 0)) ⟨i.val, by omega⟩
  rw [dite_eq_left i.isLt] at ha
  exact ha.symm

#print axioms input_copy
#print axioms change_copy
#print axioms nullifier_copy
#print axioms owner_note
end AspisRefine.HonestPlacedHashCopies
