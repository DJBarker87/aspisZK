import AspisRRBlitzB2cPrefix
import AspisRR340Chain
import AspisRRKS22Clean

/-! The two verifier-side checks, without fixture eligibility. The only Round340
lemma used is parsed_logged_chain, whose decision and prover are arbitrary. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.BlitzB2c
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open OraclePortStoredExperimentC4
open AspisRR.Round116.CachedScanner
open AspisRR.RoundKS14

/-- Acceptance of the separated-node MODEL verifier supplies the row-31 frame,
all eight logged blocks, and the exact actual-query address correspondence.
Statements and the prover are arbitrary. -/
theorem accepted_query_frame (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (accepted : (eval H (AspisR33.HitMass.original D (decision separatedNode) P)).2.2 = true) :
    ∃ (x : AspisRR.Public) (a : Bytes), Round84.Frame x .opening a ∧
      ChainReceipt a (fun i => Round102.chainState H a i.val)
        (fun i => H (Fixed.challengeInput (Round102.chainState H a i.val)))
        ((eval H (AspisR33.HitMass.original D (decision separatedNode) P)).1, ()) ∧
      ∀ i : Fin 8, Round77.actualQueryInput D H (AspisR33.Run.input P H) i.val =
        Fixed.challengeInput (Round102.chainState H a i.val) := by
  obtain ⟨p, _, _, _, parsed, _, _, _⟩ := RoundKS22.accepted_parts separatedNode D P H accepted
  exact Round340.parsed_logged_chain D P (decision separatedNode) H p parsed

/-- The frame is already in the global first-read past of every actual squeeze.
This is stronger than source-code order inside a verifier invocation. -/
theorem accepted_query_frame_order (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (AspisR33.HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (AspisR33.HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (AspisR33.HitMass.original D (decision separatedNode) P))) :
    ∃ (x : AspisRR.Public) (a : Bytes), Round84.Frame x .opening a ∧
      ∀ i : Fin 8, Before
        (eval H (AspisR33.HitMass.original D (decision separatedNode) P)).1 a
        (Round77.actualQueryInput D H (AspisR33.Run.input P H) i.val) := by
  obtain ⟨x, a, frame, receipt, addresses⟩ := accepted_query_frame D P H accepted
  refine ⟨x, a, frame, ?_⟩
  intro i
  rw [addresses i]
  exact absorb_before_squeezes H iv Q
    ((eval H (AspisR33.HitMass.original D (decision separatedNode) P)).1, ())
    (FS.eval_consistent H _) budget clean a _ _ receipt i

#check @accepted_query_frame
#print axioms accepted_query_frame
#check @accepted_query_frame_order
#print axioms accepted_query_frame_order
end AspisRR.BlitzB2c
end
