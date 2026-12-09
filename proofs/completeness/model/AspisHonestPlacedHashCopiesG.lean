import AspisHonestDigestBindingsG

/-! W1 step 6: full-state sponge carries and owner-to-note linkage on the placed trace of a
general withdrawal (`HonestSpend.DataG`). The hash-chain blocks (0..3, 25..26, 30..32) do not
depend on the path, pair or append index, so the proofs are the F proofs with the G placement
readers. The permutation stays opaque. -/
set_option autoImplicit false
namespace AspisRefine.HonestPlacedHashCopies
open R0P AspisR1 HonestDigestPlacement
attribute [local irreducible] poseidonPermutation poseidonTransition

section general
variable (g : HonestSpend.DataG)

theorem input_copyG (i : Fin 2) :
    poseidonState (traceG g) ⟨1+i.val, by omega⟩ 11 =
      poseidonState (traceG g) ⟨2+i.val, by omega⟩ 0 := by
  have hp := input_readG g i.castSucc 11
  have hc := input_readG g i.succ 0
  have he : 1+(i.val+1) = 2+i.val := by omega
  simp only [Fin.val_castSucc] at hp
  simp only [Fin.val_succ, he] at hc
  rw [hp, hc, HonestHashChain.output (HonestSpend.statementG g), HonestHashChain.initial_read]
  rfl

theorem change_copyG (i : Fin 2) :
    poseidonState (traceG g) ⟨30+i.val, by omega⟩ 11 =
      poseidonState (traceG g) ⟨31+i.val, by omega⟩ 0 := by
  have hp := change_readG g i.castSucc 11
  have hc := change_readG g i.succ 0
  have he : 30+(i.val+1) = 31+i.val := by omega
  simp only [Fin.val_castSucc] at hp
  simp only [Fin.val_succ, he] at hc
  rw [hp, hc, HonestHashChain.output (HonestSpend.statementG g), HonestHashChain.initial_read]
  rfl

theorem nullifier_copyG :
    poseidonState (traceG g) 25 11 = poseidonState (traceG g) 26 0 := by
  have hp := nullifier_readG g 0 11
  have hc := nullifier_readG g 1 0
  change poseidonState (traceG g) 25 11 = _ at hp
  change poseidonState (traceG g) 26 0 = _ at hc
  rw [hp, hc, HonestHashChain.output (HonestSpend.statementG g), HonestHashChain.initial_read]
  rfl

/-- The note consumes this trace's owner-key output, not an unrelated digest. -/
theorem owner_noteG :
    digestOf (poseidonState (traceG g) 0 11) = AppendNode.left (traceG g) 1 := by
  rw [owner_readG]
  have ho := HonestHashChain.owner_output (HonestSpend.statementG g) g.d.sk
  rw [ho]
  funext i
  have h := input_readG g 0 12
  change poseidonState (traceG g) 1 12 = _ at h
  have ha := congrFun (h.trans (HonestHashChain.absorption_read _ _ 0)) ⟨i.val, by omega⟩
  rw [dite_eq_left i.isLt] at ha
  exact ha.symm

end general

#print axioms input_copyG
#print axioms change_copyG
#print axioms nullifier_copyG
#print axioms owner_noteG
end AspisRefine.HonestPlacedHashCopies
