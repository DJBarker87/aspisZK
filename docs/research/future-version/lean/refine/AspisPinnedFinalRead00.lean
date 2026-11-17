import AspisPinnedArithmeticFinal00
import AspisPinnedSegmentReads
import AspisHonestCertificate
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned AspisRefine.PinnedCertificates
theorem Final00PayloadPart0 : slice proofBytes 55431 64 = AspisRefine.Pinned.octets [138,146,57,66,213,220,210,107,229,97,107,5,184,76,209,79,152,118,140,0,4,37,225,3,222,123,217,93,6,240,105,69,100,65,108,97,201,180,133,30,1,117,174,55,153,246,185,111,59,22,210,53,126,66,195,63,110,254,57,42,83,206,141,112] := by
  rw [← slice_slice proofBytes 54631 1024 800 64 (by omega), segmentRead077]
  simp only [slice, segment077, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Final00StoredPayload : slice proofBytes 55431 64 = AspisR33.claimsPayload Final00Constant Final00Quadratic := by
  rw [Final00PayloadPart0]
  rfl
theorem Final00Supplier : pinnedInput.proof 34 =
    AspisR33.claimsMessage Final00Constant Final00Quadratic := by
  change Messages.baseMsgs proofBytes pinnedParsed 34 = _
  unfold Messages.baseMsgs
  rw [ite_eq_right (by omega : (34:Nat) ≠ 0),
    ite_eq_right (by omega : ¬ (34:Nat)<33),ite_eq_right (by omega : (34:Nat) ≠ 33)]
  apply congrArg LiteralTranscript.Message.payload
  apply Subtype.ext
  rw [Messages.bounded_exact _ (Messages.cert_bound proofBytes 0)]
  change framed (slice proofBytes 55431 64) = _
  rw [Final00StoredPayload]
  exact (AspisRefine.HonestCertificate.framed_payload _ _).symm

theorem Final00StoredDecode : AspisOneTx.decodePairS (pinnedInput.proof 34) =
    some (Final00Constant,Final00Quadratic) := by
  rw [Final00Supplier,AspisR33.decodePairS_claimsMessage]
#print axioms Final00StoredPayload
#print axioms Final00Supplier
#print axioms Final00StoredDecode
end AspisRefine.PinnedArithmetic
