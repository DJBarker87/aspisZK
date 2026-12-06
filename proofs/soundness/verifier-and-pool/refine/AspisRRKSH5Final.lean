import AspisRRKSH5Raw
import AspisRRKSH4Final

/-! Final rows of the corrected decoder at the protocol initial state. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSH5
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

/-- All seven final rows decode and follow with the shared nodeC decoder.
Only the four existing accepted-run premises of DecodesRowsDecAt are used. -/
theorem decodes_rows_final_iv0 :
    AspisRR.RoundKSW4.DecodesRowsDecAt AspisRR.RoundKSW4.NodeDec iv0 33 40 := by
  intro D P H Q
  dsimp only
  intro accepted budget clean collision n a hlo hhi hfirst
  let i := input (canon P) H
  let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
    (view (eval H (HitMass.original D (decision separatedNode) (canon P))))
  have shape := AspisRR.RoundKSH3.accepted_final_shape D P H iv0 Q
    accepted budget clean collision
  dsimp only at shape
  have late : FinalLiteral.LateLiteral i.proof := by
    have hp := AspisRR.RoundKS117.accepted_late_payload D (canon P) H accepted
    change FinalShape.LatePayload (eval H (canon P)).2.proof at hp
    rw [canon_eval] at hp
    change FinalLiteral.LateLiteral (eval H (canon P)).2.proof
    rw [canon_eval]
    exact FinalLiteral.lateLiteral_of_canon _ hp
  have baseFirst : firstCell (chainR33 (pr D) i.stored H i.statement i.proof n) = some a := by
    change firstCell (chainR33 (pr D) i.stored H i.statement
      (RawCutTranscriptRun.proof w i.proof) n) = some a at hfirst
    rwa [AspisR33.FinalDecoding.chain_enriched] at hfirst
  obtain ⟨own,pend,g,decoded,followed⟩ := raw_final_follow AspisRR.RoundKS23.node
    D (canon P) H Q shape.2.1 late shape.1 budget collision n a hlo hhi baseFirst
  have dispatch := AspisRR.RoundKSH4.accepted_NodeDec_dispatch D P H iv0 Q
    accepted budget clean collision n a hlo hhi hfirst
    (tableBefore emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 a)
  have restoration := AspisRR.RoundKSH4.accepted_final_restoration D P H iv0 Q
    accepted budget clean collision n a hlo hhi hfirst
  refine ⟨own,pend,g,?_,?_⟩
  · rw [dispatch]
    exact decoded
  · rw [restoration] at followed
    exact followed

#print axioms decodes_rows_final_iv0
end AspisRR.RoundKSH5
end
