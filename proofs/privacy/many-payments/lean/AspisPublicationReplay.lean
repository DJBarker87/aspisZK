import AspisPublicationRecord
import AspisPrivacyCertificate62l1

noncomputable section
open Classical
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.ComposeReplayX
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Faithfulness is to the SAME oracle that answers the verifier. It is not
asserted by a parser, nor inferred from arbitrary serialized bytes. -/
def FaithfulTranscript (H : Hash) (p : Publication) (d : Decoded)
    (answers : List State) : Prop :=
  ∀ e ∈ transcriptReads10 p.statement ⟨d.proof,answers⟩, H e.1 = e.2

/-- The selected extended replay, with public anchor answer obtained from H.
Only the published used key is used, never the other attempted nonces. -/
def replayFrom (H : Hash) (p : Publication) (d : Decoded)
    (answers : List State) : List (Bytes × State) :=
  reconstructReads62 H p.statement d.proof d.variant
    (H p.statement.pubBytes) p.usedKey answers

theorem replay_unique (H : Hash) (p : Publication) (d : Decoded)
    (a b : List State) (ha : FaithfulTranscript H p d a)
    (hb : FaithfulTranscript H p d b) : replayFrom H p d a = replayFrom H p d b := by
  have ht := transcript_unique62 H p.statement d.proof a b ha hb
  simp only [replayFrom,reconstructReads62,leafReads10,ht]

/-- Oracle-relative canonical reconstruction. Classical choice selects only
public-oracle-consistent transcripts; uniqueness removes that choice below.
An executable read-program join and a pure exposed-list join are separate. -/
def replay (decode : Decoder) (H : Hash) (p : Publication) : List (Bytes × State) :=
  match decode p.proofBytes with
  | none => []
  | some d => if h : ∃ answers, FaithfulTranscript H p d answers then
      replayFrom H p d (Classical.choose h) else []

theorem replay_recovers (decode : Decoder) (H : Hash) (p : Publication)
    (d : Decoded) (hd : decodes decode p d) (answers : List State)
    (faithful : FaithfulTranscript H p d answers) :
    replay decode H p = replayFrom H p d answers := by
  have h : ∃ a, FaithfulTranscript H p d a := ⟨answers,faithful⟩
  unfold replay
  rw [hd]
  dsimp only
  rw [dif_pos h]
  exact replay_unique H p d _ answers (Classical.choose_spec h) faithful

/-- Recovery of exactly the original X replay, not merely its address set.
The premise is the original replay's oracle consistency, not a new oracle. -/
theorem replay_recovers_X (decode : Decoder) (H : Hash) (p : Publication)
    (d : Decoded) (hd : decodes decode p d)
    (tc : PTOP.ComposeChallenge40P.Reader40)
    (tr : PTOP.ComposeFactor33P.Block33 → Nat → State)
    (faithful : ∀ e ∈ replayLogX p.statement d.proof d.variant
      (H p.statement.pubBytes) p.usedKey tc tr, H e.1 = e.2) :
    replay decode H p = replayLogX p.statement d.proof d.variant
      (H p.statement.pubBytes) p.usedKey tc tr := by
  have hf : FaithfulTranscript H p d (transcriptAnswersX tc) := by
    intro e he
    apply faithful e
    simp only [replayLogX,transcriptLogX,List.mem_append]
    tauto
  rw [replay_recovers decode H p d hd _ hf]
  exact reconstruct_eqX62 H p.statement d.proof d.variant
    (H p.statement.pubBytes) p.usedKey tc tr faithful

/-- The count is inherited from the selected replay theorem. It does not
turn extended prover-head reads into a Rust-verifier read-program join. -/
theorem replay_length (decode : Decoder) (H : Hash) (p : Publication)
    (d : Decoded) (hd : decodes decode p d)
    (tc : PTOP.ComposeChallenge40P.Reader40)
    (tr : PTOP.ComposeFactor33P.Block33 → Nat → State)
    (faithful : ∀ e ∈ replayLogX p.statement d.proof d.variant
      (H p.statement.pubBytes) p.usedKey tc tr, H e.1 = e.2)
    (count : d.proof.openings.length = 22)
    (shape : ∀ q ∈ d.proof.openings, pathShapeX q) :
    (replay decode H p).length = 1437 := by
  rw [replay_recovers_X decode H p d hd tc tr faithful]
  exact replayLogX_length _ _ _ _ _ _ _ count shape

#print axioms replay_unique
#print axioms replay_recovers
#print axioms replay_recovers_X
#print axioms replay_length
end ManySpend2.AspisPublication
