import AspisPinnedArithmeticFinal03
import AspisPinnedSegmentReads
import AspisHonestCertificate
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned AspisRefine.PinnedCertificates
theorem Final03PayloadPart0 : slice proofBytes 55623 32 = AspisRefine.Pinned.octets [138,118,98,15,7,41,123,77,34,94,157,54,190,209,89,59,150,54,91,51,132,188,77,4,252,51,152,30,2,63,239,30] := by
  rw [← slice_slice proofBytes 54631 1024 992 32 (by omega), segmentRead077]
  simp only [slice, segment077, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Final03PayloadPart1 : slice proofBytes 55655 32 = AspisRefine.Pinned.octets [99,87,227,7,95,251,216,85,210,18,67,56,5,220,114,2,122,236,133,75,24,66,231,80,146,66,187,67,123,188,36,91] := by
  rw [← slice_slice proofBytes 55655 160 0 32 (by omega), segmentRead078]
  simp only [slice, segment078, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Final03StoredPayload : slice proofBytes 55623 64 = AspisR33.claimsPayload Final03Constant Final03Quadratic := by
  rw [slice_join proofBytes 55623 32 32]
  rw [Final03PayloadPart0, Final03PayloadPart1]
  rfl
theorem Final03Supplier : pinnedInput.proof 37 =
    AspisR33.claimsMessage Final03Constant Final03Quadratic := by
  change Messages.baseMsgs proofBytes pinnedParsed 37 = _
  unfold Messages.baseMsgs
  rw [ite_eq_right (by omega : (37:Nat) ≠ 0),
    ite_eq_right (by omega : ¬ (37:Nat)<33),ite_eq_right (by omega : (37:Nat) ≠ 33)]
  apply congrArg LiteralTranscript.Message.payload
  apply Subtype.ext
  rw [Messages.bounded_exact _ (Messages.cert_bound proofBytes 3)]
  change framed (slice proofBytes 55623 64) = _
  rw [Final03StoredPayload]
  exact (AspisRefine.HonestCertificate.framed_payload _ _).symm

theorem Final03StoredDecode : AspisOneTx.decodePairS (pinnedInput.proof 37) =
    some (Final03Constant,Final03Quadratic) := by
  rw [Final03Supplier,AspisR33.decodePairS_claimsMessage]
#print axioms Final03StoredPayload
#print axioms Final03Supplier
#print axioms Final03StoredDecode
end AspisRefine.PinnedArithmetic
