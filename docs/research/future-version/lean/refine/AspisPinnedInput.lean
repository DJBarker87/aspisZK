import AspisPinnedManifest
import AspisPinnedSymbolicCertificates
import AspisDigMsgs
import AspisDigTransport
import AspisSemanticPublic

/-! Transparent pinned bytes and their message supplier. The semantic-row
parser is totalized only in this data definition; its success and the full
canonical scan are later obligations, not hypotheses of the results below. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisR1 OraclePortCompactDraft

/-- Exactly the corrected 1520 public bytes, variant S2. -/
def pinnedPublic : LiteralTranscript.Public :=
  ⟨publicBytes, by rw [publicBytes_length]; change 1595 ≤ 131072; omega, 2⟩

theorem pinned_public_abstraction : Semantic.publicOfBytes publicBytes = some pinnedPublic := by
  unfold Semantic.publicOfBytes
  have fits : 75 + publicBytes.length ≤ SelectedTranscriptParams.L := by
    rw [publicBytes_length]
    change 1595 ≤ 131072
    omega
  rw [dite_eq_left fits]
  rfl

/-- Same semantic-row construction as parseSummed; success is not assumed. -/
def pinnedParsed : Parsed :=
  ⟨proofBytes, (semanticRows 27 0 (slice proofBytes 48 6983)).getD []⟩

def pinnedInput : OraclePortStoredExperimentC4.Input :=
  ⟨pinnedPublic, Messages.baseMsgs proofBytes pinnedParsed, proofBytes⟩

theorem pinned_root : Messages.rootState proofBytes = root := by
  apply List.ofFn_injective
  change bytes (Messages.rootState proofBytes) = bytes root
  rw [Messages.rootState_bytes proofBytes (by rw [proofBytes_length]; omega)]
  exact PinnedCertificates.slice_of_split _ _ _ _ 16 32 split16
    before16_length segment001_length

theorem pinned_message_zero : pinnedInput.proof 0 =
    .initial root (fun _ => (fun _ => 0,0)) := by
  change Messages.baseMsgs proofBytes pinnedParsed 0 = _
  unfold Messages.baseMsgs
  rw [ite_eq_left (show (0 : Nat) = 0 from rfl), pinned_root]

#print axioms pinned_public_abstraction
#print axioms pinned_root
#print axioms pinned_message_zero
end AspisRefine.Pinned
