import AspisPinnedArithmeticFinal02
import AspisPinnedSegmentReads
import AspisHonestCertificate
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase
open AspisR1 OraclePortCompactDraft
open AspisRefine.Pinned AspisRefine.PinnedCertificates
theorem Final02PayloadPart0 : slice proofBytes 55559 64 = AspisRefine.Pinned.octets [212,157,2,62,223,134,186,106,107,205,63,13,126,67,231,22,20,225,242,37,53,113,149,97,194,131,35,62,85,251,137,63,227,123,47,111,83,238,70,108,88,138,255,12,233,80,217,60,93,13,151,43,52,139,81,77,66,243,144,55,83,246,0,53] := by
  rw [← slice_slice proofBytes 54631 1024 928 64 (by omega), segmentRead077]
  simp only [slice, segment077, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem Final02StoredPayload : slice proofBytes 55559 64 = AspisR33.claimsPayload Final02Constant Final02Quadratic := by
  rw [Final02PayloadPart0]
  rfl
theorem Final02Supplier : pinnedInput.proof 36 =
    AspisR33.claimsMessage Final02Constant Final02Quadratic := by
  change Messages.baseMsgs proofBytes pinnedParsed 36 = _
  unfold Messages.baseMsgs
  rw [ite_eq_right (by omega : (36:Nat) ≠ 0),
    ite_eq_right (by omega : ¬ (36:Nat)<33),ite_eq_right (by omega : (36:Nat) ≠ 33)]
  apply congrArg LiteralTranscript.Message.payload
  apply Subtype.ext
  rw [Messages.bounded_exact _ (Messages.cert_bound proofBytes 2)]
  change framed (slice proofBytes 55559 64) = _
  rw [Final02StoredPayload]
  exact (AspisRefine.HonestCertificate.framed_payload _ _).symm

theorem Final02StoredDecode : AspisOneTx.decodePairS (pinnedInput.proof 36) =
    some (Final02Constant,Final02Quadratic) := by
  rw [Final02Supplier,AspisR33.decodePairS_claimsMessage]
#print axioms Final02StoredPayload
#print axioms Final02Supplier
#print axioms Final02StoredDecode
end AspisRefine.PinnedArithmetic
