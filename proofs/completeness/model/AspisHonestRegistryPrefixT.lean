import AspisHonestCopyPatterns
import AspisHonestPlacedFamiliesT
import AspisHonestRegistryPrefixG

/-! W1 for private transfers, step 8: the sponge, salt, value and positivity entries of the
production registry on the placed trace of a general transfer (`HonestSpend.DataT`). The G links
with the T readers (`lateT` excludes both pair rows 1017 and 1018), plus the three prefix links
of weight kind 1 (active for a transfer), each PROVED: 1124073475 and 1124073476 (recipient
chain carries 27 -> 28 -> 29, `recipient_copyT`) and 1124073484 (the recipient chain's absorbed
value at row 460 column 0 equals the output value at row 1010 column 10, where `write_value_aux`
puts `out_value`). No hash is unfolded. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestRegistryPrefix
open R0P AspisR1 HonestDigestPlacement HonestCopyPatterns
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

private theorem eq_of_patternT {A : Trace K} {tag : Nat} {p q : CopyEndpoint}
    (h : copyPatternTuple (copyPatterns p.pattern) (fun c => A (Fin.castLE (by omega) c) p.row) =
      copyPatternTuple (copyPatterns q.pattern) (fun c => A (Fin.castLE (by omega) c) q.row)) :
    copyEndpointTuple A tag p = copyEndpointTuple A tag q := Prod.ext rfl h

section transfer
variable (g : HonestSpend.DataT)

theorem input_absT (b : Fin 3) (j : Fin 8) :
    traceT g (j.castAdd 21) (poseidonBlockRow ⟨1+b.val, by omega⟩ 12) =
      HonestHashChain.noteChunks (ownerKey g.d.sk) (g.v.input : K) g.d.asset g.d.salt b.val j := by
  have h := congrFun ((input_readT g b 12).trans (HonestHashChain.absorption_read _ _ _)) (j.castAdd 8)
  exact h.trans (dite_eq_left j.isLt)

theorem change_absT (b : Fin 3) (j : Fin 8) :
    traceT g (j.castAdd 21) (poseidonBlockRow ⟨30+b.val, by omega⟩ 12) =
      HonestHashChain.noteChunks g.d.changeOwner (g.v.change : K) g.d.asset g.d.changeSalt b.val j := by
  have h := congrFun ((change_readT g b 12).trans (HonestHashChain.absorption_read _ _ _)) (j.castAdd 8)
  exact h.trans (dite_eq_left j.isLt)

theorem nullifier_absT (b : Fin 2) (j : Fin 8) :
    traceT g (j.castAdd 21) (poseidonBlockRow ⟨25+b.val, by omega⟩ 12) =
      (if b.val = 0 then g.d.sk else g.d.salt) j := by
  have h := congrFun ((nullifier_readT g b 12).trans (HonestHashChain.absorption_read _ _ _)) (j.castAdd 8)
  exact h.trans (dite_eq_left j.isLt)

theorem owner_absT (j : Fin 8) : traceT g (j.castAdd 21) 12 = g.d.sk j := by
  have h := congrFun ((owner_readT g 12).trans (HonestHashChain.absorption_read _ _ _)) (j.castAdd 8)
  exact h.trans (dite_eq_left j.isLt)

/-- Late rows other than the pair rows 1017 and 1018 are the value region. -/
theorem lateT (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) (hne : b.val ≠ 1017)
    (hne8 : b.val ≠ 1018) :
    traceT g c b = HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change
      (HonestAssetTrace.seed g.d) c b := by
  exact (late_readT g c b (by omega)).trans (HonestLinkedTrace.late_readVT g c b hb hne hne8)

theorem recipient_absT (b : Fin 3) (j : Fin 8) :
    traceT g (j.castAdd 21) (poseidonBlockRow ⟨27+b.val, by omega⟩ 12) =
      recipientChunksT g b.val j := by
  have h := congrFun ((recipient_readT g b 12).trans (HonestHashChain.absorption_read _ _ _)) (j.castAdd 8)
  exact h.trans (dite_eq_left j.isLt)

theorem link0T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨27, 0, 0⟩ = copyEndpointTuple (traceT g) tag ⟨32, 0, 0⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.input_copyT g 0

theorem link1T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨43, 0, 0⟩ = copyEndpointTuple (traceT g) tag ⟨48, 0, 0⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.input_copyT g 1

theorem link2T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨411, 0, 0⟩ = copyEndpointTuple (traceT g) tag ⟨416, 0, 0⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.nullifier_copyT g

theorem link5T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨491, 0, 0⟩ = copyEndpointTuple (traceT g) tag ⟨496, 0, 0⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.change_copyT g 0

theorem link6T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨507, 0, 0⟩ = copyEndpointTuple (traceT g) tag ⟨512, 0, 0⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.change_copyT g 1

theorem link7T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨11, 0, 1⟩ = copyEndpointTuple (traceT g) tag ⟨28, 0, 1⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 1) _ = copyPatternTuple (copyPatterns 1) _
  rw [pattern1, pattern1]
  funext j
  split_ifs with h
  · exact congrFun (HonestPlacedHashCopies.owner_noteT g) ⟨j.val,h⟩
  · rfl

theorem link8T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨12, 0, 1⟩ = copyEndpointTuple (traceT g) tag ⟨412, 0, 1⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 1) _ = copyPatternTuple (copyPatterns 1) _
  rw [pattern1, pattern1]
  funext j
  split_ifs with h
  · exact (owner_absT g ⟨j.val,h⟩).trans (nullifier_absT g 0 ⟨j.val,h⟩).symm
  · rfl

theorem link9T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨44, 0, 2⟩ = copyEndpointTuple (traceT g) tag ⟨428, 0, 3⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 2) _ = copyPatternTuple (copyPatterns 3) _
  rw [pattern2, pattern3]
  funext j
  split_ifs with h
  · have hi := input_absT g 1 ⟨2+j.val, by omega⟩
    have hn := nullifier_absT g 1 ⟨j.val, by omega⟩
    have hleft : traceT g ⟨2+j.val, by omega⟩ 44 = g.d.salt ⟨j.val, by omega⟩ := by
      simpa [HonestHashChain.noteChunks, poseidonBlockRow, Nat.add_comm,
        show j.val+2 ≠ 0 by omega, show j.val+2 ≠ 1 by omega] using hi
    exact hleft.trans hn.symm
  · rfl

theorem link10T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨60, 0, 4⟩ = copyEndpointTuple (traceT g) tag ⟨428, 0, 5⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 4) _ = copyPatternTuple (copyPatterns 5) _
  rw [pattern4, pattern5]
  funext j
  split_ifs with h
  · have hi := input_absT g 2 ⟨j.val, by omega⟩
    have hn := nullifier_absT g 1 ⟨6+j.val, by omega⟩
    have hleft : traceT g ⟨j.val, by omega⟩ 60 = g.d.salt ⟨6+j.val, by omega⟩ := by
      simpa [HonestHashChain.noteChunks, poseidonBlockRow, h, Nat.add_comm] using hi
    exact hleft.trans hn.symm
  · rfl

theorem link11T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨44, 0, 6⟩ = copyEndpointTuple (traceT g) tag ⟨1008, 0, 7⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 6) _ = copyPatternTuple (copyPatterns 7) _
  rw [pattern6, pattern7]
  funext j
  split_ifs with h
  · subst j
    have h := input_absT g 1 0
    have he : traceT g 0 44 = (g.v.input : K) := by
      simpa [HonestHashChain.noteChunks, poseidonBlockRow] using h
    rw [he, lateT _ _ _ (by decide) (by decide) (by decide)]
    simp [HonestValueTrace.putValuesOf, HonestValueTrace.valAt]
  · rfl

theorem link13T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨508, 0, 6⟩ = copyEndpointTuple (traceT g) tag ⟨1012, 0, 7⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 6) _ = copyPatternTuple (copyPatterns 7) _
  rw [pattern6, pattern7]
  funext j
  split_ifs with h
  · subst j
    have h := change_absT g 1 0
    have he : traceT g 0 508 = (g.v.change : K) := by
      simpa [HonestHashChain.noteChunks, poseidonBlockRow] using h
    rw [he, lateT _ _ _ (by decide) (by decide) (by decide)]
    simp [HonestValueTrace.putValuesOf, HonestValueTrace.valAt]
  · rfl

theorem link14T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨1008, 0, 7⟩ = copyEndpointTuple (traceT g) tag ⟨1014, 0, 6⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 7) _ = copyPatternTuple (copyPatterns 6) _
  rw [pattern7, pattern6]
  funext j
  split_ifs with h
  · subst j
    rw [lateT _ _ _ (by decide) (by decide) (by decide), lateT _ _ _ (by decide) (by decide) (by decide)]
    simp [HonestValueTrace.putValuesOf, HonestValueTrace.valAt]
  · rfl

theorem link15T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨1010, 0, 7⟩ = copyEndpointTuple (traceT g) tag ⟨1014, 0, 8⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 7) _ = copyPatternTuple (copyPatterns 8) _
  rw [pattern7, pattern8]
  funext j
  split_ifs with h
  · subst j
    rw [lateT _ _ _ (by decide) (by decide) (by decide), lateT _ _ _ (by decide) (by decide) (by decide)]
    simp [HonestValueTrace.putValuesOf, HonestValueTrace.valAt]
  · rfl

theorem link16T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨1012, 0, 7⟩ = copyEndpointTuple (traceT g) tag ⟨1015, 0, 8⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 7) _ = copyPatternTuple (copyPatterns 8) _
  rw [pattern7, pattern8]
  funext j
  split_ifs with h
  · subst j
    rw [lateT _ _ _ (by decide) (by decide) (by decide), lateT _ _ _ (by decide) (by decide) (by decide)]
    simp [HonestValueTrace.putValuesOf, HonestValueTrace.valAt]
  · rfl

theorem link17T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨1014, 0, 9⟩ = copyEndpointTuple (traceT g) tag ⟨1015, 0, 6⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 9) _ = copyPatternTuple (copyPatterns 6) _
  rw [pattern9, pattern6]
  funext j
  split_ifs with h
  · subst j
    rw [lateT _ _ _ (by decide) (by decide) (by decide), lateT _ _ _ (by decide) (by decide) (by decide)]
    simp [HonestValueTrace.putValuesOf, HonestValueTrace.valAt]
  · rfl

/-- Link 1124073475 (weight kind 1): recipient chain carry, block 27 output to block 28 initial. -/
theorem link3T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨443, 0, 0⟩ = copyEndpointTuple (traceT g) tag ⟨448, 0, 0⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.recipient_copyT g 0

/-- Link 1124073476 (weight kind 1): recipient chain carry, block 28 output to block 29 initial. -/
theorem link4T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨459, 0, 0⟩ = copyEndpointTuple (traceT g) tag ⟨464, 0, 0⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.recipient_copyT g 1

/-- Link 1124073484 (weight kind 1): the recipient chain's absorbed value (row 460, column 0) is
the value region's output value (row 1010, column 10). -/
theorem link12T (tag : Nat) :
    copyEndpointTuple (traceT g) tag ⟨460, 0, 6⟩ = copyEndpointTuple (traceT g) tag ⟨1010, 0, 7⟩ := by
  apply eq_of_patternT
  change copyPatternTuple (copyPatterns 6) _ = copyPatternTuple (copyPatterns 7) _
  rw [pattern6, pattern7]
  funext j
  split_ifs with h
  · subst j
    have h := recipient_absT g 1 0
    have he : traceT g 0 460 = (g.v.output : K) := by
      simpa [recipientChunksT, HonestHashChain.noteChunks, poseidonBlockRow] using h
    rw [he, lateT _ _ _ (by decide) (by decide) (by decide)]
    simp [HonestValueTrace.putValuesOf, HonestValueTrace.valAt]
  · rfl

end transfer

#print axioms input_absT
#print axioms change_absT
#print axioms nullifier_absT
#print axioms owner_absT
#print axioms recipient_absT
#print axioms lateT
#print axioms link0T
#print axioms link1T
#print axioms link2T
#print axioms link3T
#print axioms link4T
#print axioms link5T
#print axioms link6T
#print axioms link7T
#print axioms link8T
#print axioms link9T
#print axioms link10T
#print axioms link11T
#print axioms link12T
#print axioms link13T
#print axioms link14T
#print axioms link15T
#print axioms link16T
#print axioms link17T
end AspisRefine.HonestRegistryPrefix
