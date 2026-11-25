import AspisRRKSW3Statement
import AspisR33CleanFactsCore
import AspisR33FinalShape

/-! Derive the old decoding proof's syntax premises on the actual nodeC run. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSW3
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

attribute [local irreducible] transcriptR33 LiteralByteProtocol.protocol
  HitMass.original AspisRR.RoundKS14.decision

private theorem guard_transcript_tag (p : ProtocolR33) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat)
    (hg : OraclePortAdmission.Guard
      (take33 (LiteralTranscript.erasePrefix (transcriptR33 p s H pub pf n)))) :
    pub.tag = 2 := by
  have ht := hg.1
  simpa only [take33, LiteralTranscript.erasePrefix, AspisR33.transcript_statement] using ht

theorem accepted_tag (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true) :
    (input (canon P) H).statement.tag = 2 :=
  guard_transcript_tag (pr D) _ H _ _ 40
    (AspisRR.RoundKS20.accepted_guard separatedNode D (canon P) H ha)

theorem accepted_format_tag_late (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (hbad : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (hcoll : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P)))) :
    let i := input (canon P) H
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
      (view (eval H (HitMass.original D (decision separatedNode) (canon P))))
    RWireCheckedFormat.Format (enrich w i).proof ∧ i.statement.tag = 2 ∧
      FinalShape.LatePayload (enrich w i).proof ∧ RWireCheckedFormat.Format i.proof := by
  dsimp only
  obtain ⟨_, _, _, _, hc⟩ := AspisRR.RoundKS86.canonical_nodeC_checks_or_collision D P H iv Q ha budget
  rcases hc with hb | hc
  · exact False.elim (hbad hb)
  rcases hc with hc | hc
  · exact False.elim (hcoll hc)
  obtain ⟨checks⟩ := hc
  have fmt := CleanFacts.format_of_checks D _ H _ _ checks
  exact ⟨fmt, accepted_tag D P H ha, FinalShape.latePayload_of_checks D _ H _ _ checks,
    RWireCheckedFormat.format_of_enrich _ _ fmt⟩

#print axioms accepted_tag
#print axioms accepted_format_tag_late
end AspisRR.RoundKSW3
end
