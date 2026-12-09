import AspisHonestCopyPatterns
import AspisHonestPlacedFamiliesG

/-! W1 step 8: the sponge, salt, value and positivity entries of the production registry on the
placed trace of a general withdrawal (`HonestSpend.DataG`). These links read the hash-chain
blocks and rows 1008..1015 only, none of which depends on the path, pair or append index; row
1017 (the general pair row) is never read here (`lateG` excludes it). No hash is unfolded. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestRegistryPrefix
open R0P AspisR1 HonestDigestPlacement HonestCopyPatterns
attribute [local instance] Classical.propDecidable
attribute [local irreducible] poseidonPermutation poseidonTransition nodeCompress

private theorem eq_of_patternG {A : Trace K} {tag : Nat} {p q : CopyEndpoint}
    (h : copyPatternTuple (copyPatterns p.pattern) (fun c => A (Fin.castLE (by omega) c) p.row) =
      copyPatternTuple (copyPatterns q.pattern) (fun c => A (Fin.castLE (by omega) c) q.row)) :
    copyEndpointTuple A tag p = copyEndpointTuple A tag q := Prod.ext rfl h

section general
variable (g : HonestSpend.DataG)

theorem input_absG (b : Fin 3) (j : Fin 8) :
    traceG g (j.castAdd 21) (poseidonBlockRow ⟨1+b.val, by omega⟩ 12) =
      HonestHashChain.noteChunks (ownerKey g.d.sk) (g.v.input : K) g.d.asset g.d.salt b.val j := by
  have h := congrFun ((input_readG g b 12).trans (HonestHashChain.absorption_read _ _ _)) (j.castAdd 8)
  exact h.trans (dite_eq_left j.isLt)

theorem change_absG (b : Fin 3) (j : Fin 8) :
    traceG g (j.castAdd 21) (poseidonBlockRow ⟨30+b.val, by omega⟩ 12) =
      HonestHashChain.noteChunks g.d.changeOwner (g.v.change : K) g.d.asset g.d.changeSalt b.val j := by
  have h := congrFun ((change_readG g b 12).trans (HonestHashChain.absorption_read _ _ _)) (j.castAdd 8)
  exact h.trans (dite_eq_left j.isLt)

theorem nullifier_absG (b : Fin 2) (j : Fin 8) :
    traceG g (j.castAdd 21) (poseidonBlockRow ⟨25+b.val, by omega⟩ 12) =
      (if b.val = 0 then g.d.sk else g.d.salt) j := by
  have h := congrFun ((nullifier_readG g b 12).trans (HonestHashChain.absorption_read _ _ _)) (j.castAdd 8)
  exact h.trans (dite_eq_left j.isLt)

theorem owner_absG (j : Fin 8) : traceG g (j.castAdd 21) 12 = g.d.sk j := by
  have h := congrFun ((owner_readG g 12).trans (HonestHashChain.absorption_read _ _ _)) (j.castAdd 8)
  exact h.trans (dite_eq_left j.isLt)

/-- Late rows other than the pair row 1017 are the value region. -/
theorem lateG (c : Fin 29) (b : Fin 1024) (hb : 1008 ≤ b.val) (hne : b.val ≠ 1017) :
    traceG g c b = HonestValueTrace.putValuesOf g.v.input g.v.output g.v.change
      (HonestAssetTrace.seed g.d) c b := by
  rw [late_readG _ _ _ (by omega), HonestLinkedTrace.late_readV g c b hb hne]

theorem link0G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨27, 0, 0⟩ = copyEndpointTuple (traceG g) tag ⟨32, 0, 0⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.input_copyG g 0

theorem link1G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨43, 0, 0⟩ = copyEndpointTuple (traceG g) tag ⟨48, 0, 0⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.input_copyG g 1

theorem link2G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨411, 0, 0⟩ = copyEndpointTuple (traceG g) tag ⟨416, 0, 0⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.nullifier_copyG g

theorem link5G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨491, 0, 0⟩ = copyEndpointTuple (traceG g) tag ⟨496, 0, 0⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.change_copyG g 0

theorem link6G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨507, 0, 0⟩ = copyEndpointTuple (traceG g) tag ⟨512, 0, 0⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 0) _ = copyPatternTuple (copyPatterns 0) _
  rw [pattern0, pattern0]
  exact HonestPlacedHashCopies.change_copyG g 1

theorem link7G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨11, 0, 1⟩ = copyEndpointTuple (traceG g) tag ⟨28, 0, 1⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 1) _ = copyPatternTuple (copyPatterns 1) _
  rw [pattern1, pattern1]
  funext j
  split_ifs with h
  · exact congrFun (HonestPlacedHashCopies.owner_noteG g) ⟨j.val,h⟩
  · rfl

theorem link8G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨12, 0, 1⟩ = copyEndpointTuple (traceG g) tag ⟨412, 0, 1⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 1) _ = copyPatternTuple (copyPatterns 1) _
  rw [pattern1, pattern1]
  funext j
  split_ifs with h
  · exact (owner_absG g ⟨j.val,h⟩).trans (nullifier_absG g 0 ⟨j.val,h⟩).symm
  · rfl

theorem link9G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨44, 0, 2⟩ = copyEndpointTuple (traceG g) tag ⟨428, 0, 3⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 2) _ = copyPatternTuple (copyPatterns 3) _
  rw [pattern2, pattern3]
  funext j
  split_ifs with h
  · have hi := input_absG g 1 ⟨2+j.val, by omega⟩
    have hn := nullifier_absG g 1 ⟨j.val, by omega⟩
    have hleft : traceG g ⟨2+j.val, by omega⟩ 44 = g.d.salt ⟨j.val, by omega⟩ := by
      simpa [HonestHashChain.noteChunks, poseidonBlockRow, Nat.add_comm,
        show j.val+2 ≠ 0 by omega, show j.val+2 ≠ 1 by omega] using hi
    exact hleft.trans hn.symm
  · rfl

theorem link10G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨60, 0, 4⟩ = copyEndpointTuple (traceG g) tag ⟨428, 0, 5⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 4) _ = copyPatternTuple (copyPatterns 5) _
  rw [pattern4, pattern5]
  funext j
  split_ifs with h
  · have hi := input_absG g 2 ⟨j.val, by omega⟩
    have hn := nullifier_absG g 1 ⟨6+j.val, by omega⟩
    have hleft : traceG g ⟨j.val, by omega⟩ 60 = g.d.salt ⟨6+j.val, by omega⟩ := by
      simpa [HonestHashChain.noteChunks, poseidonBlockRow, h, Nat.add_comm] using hi
    exact hleft.trans hn.symm
  · rfl

theorem link11G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨44, 0, 6⟩ = copyEndpointTuple (traceG g) tag ⟨1008, 0, 7⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 6) _ = copyPatternTuple (copyPatterns 7) _
  rw [pattern6, pattern7]
  funext j
  split_ifs with h
  · subst j
    have h := input_absG g 1 0
    have he : traceG g 0 44 = (g.v.input : K) := by
      simpa [HonestHashChain.noteChunks, poseidonBlockRow] using h
    rw [he, lateG _ _ _ (by decide) (by decide)]
    simp [HonestValueTrace.putValuesOf, HonestValueTrace.valAt]
  · rfl

theorem link13G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨508, 0, 6⟩ = copyEndpointTuple (traceG g) tag ⟨1012, 0, 7⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 6) _ = copyPatternTuple (copyPatterns 7) _
  rw [pattern6, pattern7]
  funext j
  split_ifs with h
  · subst j
    have h := change_absG g 1 0
    have he : traceG g 0 508 = (g.v.change : K) := by
      simpa [HonestHashChain.noteChunks, poseidonBlockRow] using h
    rw [he, lateG _ _ _ (by decide) (by decide)]
    simp [HonestValueTrace.putValuesOf, HonestValueTrace.valAt]
  · rfl

theorem link14G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨1008, 0, 7⟩ = copyEndpointTuple (traceG g) tag ⟨1014, 0, 6⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 7) _ = copyPatternTuple (copyPatterns 6) _
  rw [pattern7, pattern6]
  funext j
  split_ifs with h
  · subst j
    rw [lateG _ _ _ (by decide) (by decide), lateG _ _ _ (by decide) (by decide)]
    simp [HonestValueTrace.putValuesOf, HonestValueTrace.valAt]
  · rfl

theorem link15G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨1010, 0, 7⟩ = copyEndpointTuple (traceG g) tag ⟨1014, 0, 8⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 7) _ = copyPatternTuple (copyPatterns 8) _
  rw [pattern7, pattern8]
  funext j
  split_ifs with h
  · subst j
    rw [lateG _ _ _ (by decide) (by decide), lateG _ _ _ (by decide) (by decide)]
    simp [HonestValueTrace.putValuesOf, HonestValueTrace.valAt]
  · rfl

theorem link16G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨1012, 0, 7⟩ = copyEndpointTuple (traceG g) tag ⟨1015, 0, 8⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 7) _ = copyPatternTuple (copyPatterns 8) _
  rw [pattern7, pattern8]
  funext j
  split_ifs with h
  · subst j
    rw [lateG _ _ _ (by decide) (by decide), lateG _ _ _ (by decide) (by decide)]
    simp [HonestValueTrace.putValuesOf, HonestValueTrace.valAt]
  · rfl

theorem link17G (tag : Nat) :
    copyEndpointTuple (traceG g) tag ⟨1014, 0, 9⟩ = copyEndpointTuple (traceG g) tag ⟨1015, 0, 6⟩ := by
  apply eq_of_patternG
  change copyPatternTuple (copyPatterns 9) _ = copyPatternTuple (copyPatterns 6) _
  rw [pattern9, pattern6]
  funext j
  split_ifs with h
  · subst j
    rw [lateG _ _ _ (by decide) (by decide), lateG _ _ _ (by decide) (by decide)]
    simp [HonestValueTrace.putValuesOf, HonestValueTrace.valAt]
  · rfl

end general

#print axioms input_absG
#print axioms change_absG
#print axioms nullifier_absG
#print axioms owner_absG
#print axioms lateG
#print axioms link0G
#print axioms link1G
#print axioms link2G
#print axioms link5G
#print axioms link6G
#print axioms link7G
#print axioms link8G
#print axioms link9G
#print axioms link10G
#print axioms link11G
#print axioms link13G
#print axioms link14G
#print axioms link15G
#print axioms link16G
#print axioms link17G
end AspisRefine.HonestRegistryPrefix
