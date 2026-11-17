import AspisPinnedArithmeticFinal01
import AspisPinnedSegmentReads
import AspisHonestCertificate
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned AspisRefine.PinnedCertificates
theorem Final01PayloadPart0 : slice proofBytes 55495 64 = AspisRefine.Pinned.octets [17,27,30,36,151,104,120,94,202,54,44,109,76,173,199,12,76,135,222,50,191,60,48,116,95,70,190,26,247,152,41,1,103,58,135,109,103,181,106,119,103,98,26,123,53,84,89,60,3,80,84,23,86,193,249,22,182,240,158,91,239,66,7,41] := by
  rw [← slice_slice proofBytes 54631 1024 864 64 (by omega), segmentRead077]
  simp only [slice, segment077, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Final01StoredPayload : slice proofBytes 55495 64 = AspisR33.claimsPayload Final01Constant Final01Quadratic := by
  rw [Final01PayloadPart0]
  rfl
theorem Final01Supplier : pinnedInput.proof 35 =
    AspisR33.claimsMessage Final01Constant Final01Quadratic := by
  change Messages.baseMsgs proofBytes pinnedParsed 35 = _
  unfold Messages.baseMsgs
  rw [ite_eq_right (by omega : (35:Nat) ≠ 0),
    ite_eq_right (by omega : ¬ (35:Nat)<33),ite_eq_right (by omega : (35:Nat) ≠ 33)]
  apply congrArg LiteralTranscript.Message.payload
  apply Subtype.ext
  rw [Messages.bounded_exact _ (Messages.cert_bound proofBytes 1)]
  change framed (slice proofBytes 55495 64) = _
  rw [Final01StoredPayload]
  exact (AspisRefine.HonestCertificate.framed_payload _ _).symm

theorem Final01StoredDecode : AspisOneTx.decodePairS (pinnedInput.proof 35) =
    some (Final01Constant,Final01Quadratic) := by
  rw [Final01Supplier,AspisR33.decodePairS_claimsMessage]
#print axioms Final01StoredPayload
#print axioms Final01Supplier
#print axioms Final01StoredDecode
end AspisRefine.PinnedArithmetic
