import AspisPinnedArithmeticFinal04
import AspisPinnedSegmentReads
import AspisHonestCertificate
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned AspisRefine.PinnedCertificates
theorem Final04PayloadPart0 : slice proofBytes 55687 64 = AspisRefine.Pinned.octets [44,238,104,71,113,98,144,58,11,240,100,55,242,103,217,22,35,250,231,61,107,18,182,43,84,93,104,49,191,52,194,84,125,251,226,47,165,183,10,125,179,11,75,119,65,139,41,68,218,18,65,95,116,41,148,38,139,174,149,27,210,200,124,87] := by
  rw [← slice_slice proofBytes 55655 160 32 64 (by omega), segmentRead078]
  simp only [slice, segment078, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Final04StoredPayload : slice proofBytes 55687 64 = AspisR33.claimsPayload Final04Constant Final04Quadratic := by
  rw [Final04PayloadPart0]
  rfl
theorem Final04Supplier : pinnedInput.proof 38 =
    AspisR33.claimsMessage Final04Constant Final04Quadratic := by
  change Messages.baseMsgs proofBytes pinnedParsed 38 = _
  unfold Messages.baseMsgs
  rw [ite_eq_right (by omega : (38:Nat) ≠ 0),
    ite_eq_right (by omega : ¬ (38:Nat)<33),ite_eq_right (by omega : (38:Nat) ≠ 33)]
  apply congrArg LiteralTranscript.Message.payload
  apply Subtype.ext
  rw [Messages.bounded_exact _ (Messages.cert_bound proofBytes 4)]
  change framed (slice proofBytes 55687 64) = _
  rw [Final04StoredPayload]
  exact (AspisRefine.HonestCertificate.framed_payload _ _).symm

theorem Final04StoredDecode : AspisOneTx.decodePairS (pinnedInput.proof 38) =
    some (Final04Constant,Final04Quadratic) := by
  rw [Final04Supplier,AspisR33.decodePairS_claimsMessage]
#print axioms Final04StoredPayload
#print axioms Final04Supplier
#print axioms Final04StoredDecode
end AspisRefine.PinnedArithmetic
