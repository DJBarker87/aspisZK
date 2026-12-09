import AspisHonestDigestBindingsT

/-! W1 for private transfers, step 6: full-state sponge carries and owner-to-note linkage on the
placed trace of a general transfer (`HonestSpend.DataT`): the G proofs with the T readers, plus
the recipient chain's carries 27 -> 28 -> 29 (`recipient_copyT`). The permutation stays opaque. -/
set_option autoImplicit false
namespace AspisRefine.HonestPlacedHashCopies
open R0P AspisR1 HonestDigestPlacement
attribute [local irreducible] poseidonPermutation poseidonTransition

section transfer
variable (g : HonestSpend.DataT)

theorem input_copyT (i : Fin 2) :
    poseidonState (traceT g) ⟨1+i.val, by omega⟩ 11 =
      poseidonState (traceT g) ⟨2+i.val, by omega⟩ 0 := by
  have hp := input_readT g i.castSucc 11
  have hc := input_readT g i.succ 0
  have he : 1+(i.val+1) = 2+i.val := by omega
  simp only [Fin.val_castSucc] at hp
  simp only [Fin.val_succ, he] at hc
  rw [hp, hc, HonestHashChain.output (HonestSpend.statementT g), HonestHashChain.initial_read]
  rfl

theorem change_copyT (i : Fin 2) :
    poseidonState (traceT g) ⟨30+i.val, by omega⟩ 11 =
      poseidonState (traceT g) ⟨31+i.val, by omega⟩ 0 := by
  have hp := change_readT g i.castSucc 11
  have hc := change_readT g i.succ 0
  have he : 30+(i.val+1) = 31+i.val := by omega
  simp only [Fin.val_castSucc] at hp
  simp only [Fin.val_succ, he] at hc
  rw [hp, hc, HonestHashChain.output (HonestSpend.statementT g), HonestHashChain.initial_read]
  rfl

theorem nullifier_copyT :
    poseidonState (traceT g) 25 11 = poseidonState (traceT g) 26 0 := by
  have hp := nullifier_readT g 0 11
  have hc := nullifier_readT g 1 0
  change poseidonState (traceT g) 25 11 = _ at hp
  change poseidonState (traceT g) 26 0 = _ at hc
  rw [hp, hc, HonestHashChain.output (HonestSpend.statementT g), HonestHashChain.initial_read]
  rfl

/-- The note consumes this trace's owner-key output, not an unrelated digest. -/
theorem owner_noteT :
    digestOf (poseidonState (traceT g) 0 11) = AppendNode.left (traceT g) 1 := by
  rw [owner_readT]
  have ho := HonestHashChain.owner_output (HonestSpend.statementT g) g.d.sk
  rw [ho]
  funext i
  have h := input_readT g 0 12
  change poseidonState (traceT g) 1 12 = _ at h
  have ha := congrFun (h.trans (HonestHashChain.absorption_read _ _ 0)) ⟨i.val, by omega⟩
  rw [dite_eq_left i.isLt] at ha
  exact ha.symm

theorem recipient_copyT (i : Fin 2) :
    poseidonState (traceT g) ⟨27+i.val, by omega⟩ 11 =
      poseidonState (traceT g) ⟨28+i.val, by omega⟩ 0 := by
  have hp := recipient_readT g i.castSucc 11
  have hc := recipient_readT g i.succ 0
  have he : 27+(i.val+1) = 28+i.val := by omega
  simp only [Fin.val_castSucc] at hp
  simp only [Fin.val_succ, he] at hc
  rw [hp, hc, HonestHashChain.output (HonestSpend.statementT g), HonestHashChain.initial_read]
  rfl

end transfer

#print axioms input_copyT
#print axioms change_copyT
#print axioms nullifier_copyT
#print axioms owner_noteT
#print axioms recipient_copyT
end AspisRefine.HonestPlacedHashCopies
