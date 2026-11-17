import AspisPinnedCanonicalScan
import AspisPinnedSemanticParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft
open PinnedCertificates
attribute [local instance] Classical.propDecidable
attribute [local irreducible] proofBytes semanticRows
theorem pinned_summed_header : AspisOneTx.acceptsSummed proofBytes = true := by
  apply (AspisOneTx.acceptsSummed_iff proofBytes).mpr
  refine ⟨proofBytes_length,?_,?_,?_⟩
  · change slice proofBytes 0 8 = AspisOneTx.summedMagic
    rw [← slice_slice proofBytes 0 16 0 8 (by omega),segmentRead000]
    rfl
  · have h : proofBytes.take 16 = segment000 := by
      change slice proofBytes 0 16 = segment000
      exact segmentRead000
    have he := congrArg (fun bs : Bytes => bs[8]?) h
    have hc : segment000[8]? = some 2 := by rfl
    rw [hc] at he
    simpa only [List.getElem?_take,show (8:Nat) < 16 by omega,ite_true] using he
  · change slice proofBytes 9 7 = List.replicate 7 0
    rw [← slice_slice proofBytes 0 16 9 7 (by omega),segmentRead000]
    rfl
/-- Success of the unchanged stored parser, including every canonical limb. -/
theorem pinned_parse_summed : AspisOneTx.parseSummed proofBytes = some pinnedParsed := by
  rw [AspisOneTx.parseSummed,pinned_summed_header]
  simp only [Bool.true_eq_false,ite_false]
  rw [ite_eq_right (not_not_intro pinned_canonical_scan),semanticParse00]
  congr 1
  unfold pinnedParsed
  rw [semanticParse00]
  rfl
#print axioms pinned_summed_header
#print axioms pinned_parse_summed
end AspisRefine.Pinned
