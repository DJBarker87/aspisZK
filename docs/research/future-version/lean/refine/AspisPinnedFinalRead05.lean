import AspisPinnedArithmeticFinal05
import AspisPinnedSegmentReads
import AspisHonestCertificate
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned AspisRefine.PinnedCertificates
theorem Final05PayloadPart0 : slice proofBytes 55751 64 = AspisRefine.Pinned.octets [124,110,222,62,249,17,45,59,86,23,45,88,170,91,199,119,169,43,96,118,125,164,204,33,191,131,52,89,233,22,50,126,173,210,33,103,162,52,43,120,219,27,159,86,250,1,148,53,141,233,65,125,99,33,28,23,231,7,205,94,23,166,224,48] := by
  rw [← slice_slice proofBytes 55655 160 96 64 (by omega), segmentRead078]
  simp only [slice, segment078, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Final05StoredPayload : slice proofBytes 55751 64 = AspisR33.claimsPayload Final05Constant Final05Quadratic := by
  rw [Final05PayloadPart0]
  rfl
theorem Final05Supplier : pinnedInput.proof 39 =
    AspisR33.claimsMessage Final05Constant Final05Quadratic := by
  change Messages.baseMsgs proofBytes pinnedParsed 39 = _
  unfold Messages.baseMsgs
  rw [ite_eq_right (by omega : (39:Nat) ≠ 0),
    ite_eq_right (by omega : ¬ (39:Nat)<33),ite_eq_right (by omega : (39:Nat) ≠ 33)]
  apply congrArg LiteralTranscript.Message.payload
  apply Subtype.ext
  rw [Messages.bounded_exact _ (Messages.cert_bound proofBytes 5)]
  change framed (slice proofBytes 55751 64) = _
  rw [Final05StoredPayload]
  exact (AspisRefine.HonestCertificate.framed_payload _ _).symm

theorem Final05StoredDecode : AspisOneTx.decodePairS (pinnedInput.proof 39) =
    some (Final05Constant,Final05Quadratic) := by
  rw [Final05Supplier,AspisR33.decodePairS_claimsMessage]
#print axioms Final05StoredPayload
#print axioms Final05Supplier
#print axioms Final05StoredDecode
end AspisRefine.PinnedArithmetic
