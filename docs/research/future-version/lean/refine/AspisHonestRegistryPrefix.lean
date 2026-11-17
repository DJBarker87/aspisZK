import AspisHonestCopyPatterns
import AspisHonestPlacedFamilies

/-! The sponge, salt, value and positivity entries in the production registry.
No hash is unfolded to establish a copy. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestRegistryPrefix
open R0P AspisR1 HonestDigestPlacement HonestCopyPatterns
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

theorem input_abs (d : HonestSpend.Data) (b : Fin 3) (j : Fin 8) :
    trace d (j.castAdd 21) (poseidonBlockRow ⟨1+b.val, by omega⟩ 12) =
      HonestHashChain.noteChunks (ownerKey d.sk) 2 d.asset d.salt b.val j := by
  have h := congrFun ((input_read d b 12).trans (HonestHashChain.absorption_read _ _ _)) (j.castAdd 8)
  exact h.trans (dite_eq_left j.isLt)

theorem change_abs (d : HonestSpend.Data) (b : Fin 3) (j : Fin 8) :
    trace d (j.castAdd 21) (poseidonBlockRow ⟨30+b.val, by omega⟩ 12) =
      HonestHashChain.noteChunks d.changeOwner 1 d.asset d.changeSalt b.val j := by
  have h := congrFun ((change_read d b 12).trans (HonestHashChain.absorption_read _ _ _)) (j.castAdd 8)
  exact h.trans (dite_eq_left j.isLt)

theorem nullifier_abs (d : HonestSpend.Data) (b : Fin 2) (j : Fin 8) :
    trace d (j.castAdd 21) (poseidonBlockRow ⟨25+b.val, by omega⟩ 12) =
      (if b.val = 0 then d.sk else d.salt) j := by
  have h := congrFun ((nullifier_read d b 12).trans (HonestHashChain.absorption_read _ _ _)) (j.castAdd 8)
  exact h.trans (dite_eq_left j.isLt)

theorem owner_abs (d : HonestSpend.Data) (j : Fin 8) : trace d (j.castAdd 21) 12 = d.sk j := by
  have h := congrFun ((owner_read d 12).trans (HonestHashChain.absorption_read _ _ _)) (j.castAdd 8)
  exact h.trans (dite_eq_left j.isLt)

theorem late (d : HonestSpend.Data) (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) :
    trace d c b = HonestValueTrace.putValues (HonestAssetTrace.seed d) c b := by
  rw [late_read _ _ _ (by omega), HonestLinkedTrace.late_read _ _ _ hb]

private theorem eq_of_pattern {A : Trace K} {tag : Nat} {p q : CopyEndpoint}
    (h : copyPatternTuple (copyPatterns p.pattern) (fun c => A (Fin.castLE (by omega) c) p.row) =
      copyPatternTuple (copyPatterns q.pattern) (fun c => A (Fin.castLE (by omega) c) q.row)) :
    copyEndpointTuple A tag p = copyEndpointTuple A tag q := Prod.ext rfl h

theorem link0 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨27, 0, 0⟩ =
      copyEndpointTuple (trace d) tag ⟨32, 0, 0⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.input_copy d 0

theorem link1 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨43, 0, 0⟩ =
      copyEndpointTuple (trace d) tag ⟨48, 0, 0⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.input_copy d 1

theorem link2 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨411, 0, 0⟩ =
      copyEndpointTuple (trace d) tag ⟨416, 0, 0⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.nullifier_copy d

theorem link5 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨491, 0, 0⟩ =
      copyEndpointTuple (trace d) tag ⟨496, 0, 0⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.change_copy d 0

theorem link6 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨507, 0, 0⟩ =
      copyEndpointTuple (trace d) tag ⟨512, 0, 0⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.change_copy d 1

theorem link7 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨11, 0, 1⟩ =
      copyEndpointTuple (trace d) tag ⟨28, 0, 1⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 1) _ = copyPatternTuple (copyPatterns 1) _
  rw [pattern1, pattern1]
  funext j
  split_ifs with h
  · exact congrFun (HonestPlacedHashCopies.owner_note d) ⟨j.val,h⟩
  · rfl

theorem link8 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨12, 0, 1⟩ =
      copyEndpointTuple (trace d) tag ⟨412, 0, 1⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 1) _ = copyPatternTuple (copyPatterns 1) _
  rw [pattern1, pattern1]
  funext j
  split_ifs with h
  · exact (owner_abs d ⟨j.val,h⟩).trans (nullifier_abs d 0 ⟨j.val,h⟩).symm
  · rfl

theorem link9 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨44, 0, 2⟩ =
      copyEndpointTuple (trace d) tag ⟨428, 0, 3⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 2) _ = copyPatternTuple (copyPatterns 3) _
  rw [pattern2, pattern3]
  funext j
  split_ifs with h
  · have hi := input_abs d 1 ⟨2+j.val, by omega⟩
    have hn := nullifier_abs d 1 ⟨j.val, by omega⟩
    have hleft : trace d ⟨2+j.val, by omega⟩ 44 = d.salt ⟨j.val, by omega⟩ := by
      simpa [HonestHashChain.noteChunks, poseidonBlockRow, Nat.add_comm,
        show j.val+2 ≠ 0 by omega, show j.val+2 ≠ 1 by omega] using hi
    exact hleft.trans hn.symm
  · rfl

theorem link10 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨60, 0, 4⟩ =
      copyEndpointTuple (trace d) tag ⟨428, 0, 5⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 4) _ = copyPatternTuple (copyPatterns 5) _
  rw [pattern4, pattern5]
  funext j
  split_ifs with h
  · have hi := input_abs d 2 ⟨j.val, by omega⟩
    have hn := nullifier_abs d 1 ⟨6+j.val, by omega⟩
    have hleft : trace d ⟨j.val, by omega⟩ 60 = d.salt ⟨6+j.val, by omega⟩ := by
      simpa [HonestHashChain.noteChunks, poseidonBlockRow, h, Nat.add_comm] using hi
    exact hleft.trans hn.symm
  · rfl

theorem link11 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨44, 0, 6⟩ =
      copyEndpointTuple (trace d) tag ⟨1008, 0, 7⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 6) _ = copyPatternTuple (copyPatterns 7) _
  rw [pattern6, pattern7]
  funext j
  split_ifs with h
  · subst j
    have h := input_abs d 1 0
    have he : trace d 0 44 = 2 := by simpa [HonestHashChain.noteChunks, poseidonBlockRow] using h
    rw [he, late _ _ _ (by decide)]
    simp [HonestValueTrace.putValues]
  · rfl

theorem link13 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨508, 0, 6⟩ =
      copyEndpointTuple (trace d) tag ⟨1012, 0, 7⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 6) _ = copyPatternTuple (copyPatterns 7) _
  rw [pattern6, pattern7]
  funext j
  split_ifs with h
  · subst j
    have h := change_abs d 1 0
    have he : trace d 0 508 = 1 := by simpa [HonestHashChain.noteChunks, poseidonBlockRow] using h
    rw [he, late _ _ _ (by decide)]
    simp [HonestValueTrace.putValues]
  · rfl

theorem link14 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨1008, 0, 7⟩ =
      copyEndpointTuple (trace d) tag ⟨1014, 0, 6⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 7) _ = copyPatternTuple (copyPatterns 6) _
  rw [pattern7, pattern6]
  funext j
  split_ifs with h
  · subst j
    rw [late _ _ _ (by decide), late _ _ _ (by decide)]
    simp [HonestValueTrace.putValues]
  · rfl

theorem link15 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨1010, 0, 7⟩ =
      copyEndpointTuple (trace d) tag ⟨1014, 0, 8⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 7) _ = copyPatternTuple (copyPatterns 8) _
  rw [pattern7, pattern8]
  funext j
  split_ifs with h
  · subst j
    rw [late _ _ _ (by decide), late _ _ _ (by decide)]
    simp [HonestValueTrace.putValues]
  · rfl

theorem link16 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨1012, 0, 7⟩ =
      copyEndpointTuple (trace d) tag ⟨1015, 0, 8⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 7) _ = copyPatternTuple (copyPatterns 8) _
  rw [pattern7, pattern8]
  funext j
  split_ifs with h
  · subst j
    rw [late _ _ _ (by decide), late _ _ _ (by decide)]
    simp [HonestValueTrace.putValues]
  · rfl

theorem link17 (d : HonestSpend.Data) (tag : Nat) :
    copyEndpointTuple (trace d) tag ⟨1014, 0, 9⟩ =
      copyEndpointTuple (trace d) tag ⟨1015, 0, 6⟩ := by
  apply eq_of_pattern
  change copyPatternTuple (copyPatterns 9) _ = copyPatternTuple (copyPatterns 6) _
  rw [pattern9, pattern6]
  funext j
  split_ifs with h
  · subst j
    rw [late _ _ _ (by decide), late _ _ _ (by decide)]
    simp [HonestValueTrace.putValues]
  · rfl

#print axioms input_abs
#print axioms change_abs
#print axioms nullifier_abs
#print axioms owner_abs
#print axioms late
#print axioms link0
#print axioms link1
#print axioms link2
#print axioms link5
#print axioms link6
#print axioms link7
#print axioms link8
#print axioms link9
#print axioms link10
#print axioms link11
#print axioms link13
#print axioms link14
#print axioms link15
#print axioms link16
#print axioms link17
end AspisRefine.HonestRegistryPrefix
