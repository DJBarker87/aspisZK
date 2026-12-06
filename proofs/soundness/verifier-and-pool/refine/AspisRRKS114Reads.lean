import AspisRRKS29Terminal
import AspisRRKS105Rows
import AspisRRKS71Targets

/-! Reads in accepted nodeC runs: paths, transcript chains and row frames. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS114
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortStoredAdmissionC4 AspisR1.OraclePortStoredDecisionDraftC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

theorem accepted_path_and_transcript_reads (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    (∀ row, row < 33 →
      Read (eval H (HitMass.original D (decision separatedNode) P)).1
        (RawCutWordsFromView.frameFromView D
          (view (AspisRR.RoundKS71R33.run40 separatedNode D P H)) row)) ∧
    (∀ row, row < 40 → ∀ a,
      a ∈ (eval H (chainR33 (pr D) (input P H).stored H
        (input P H).statement (input P H).proof row).toProgram).1.map Prod.fst →
      Read (eval H (HitMass.original D (decision separatedNode) P)).1 a) ∧
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ a ∈ leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H,
            Read (eval H (HitMass.original D (decision separatedNode) P)).1 a := by
  refine ⟨?_, ?_, AspisRR.RoundKS29.accepted_paths_terminal D P H ha⟩
  · intro row hr
    exact AspisRR.RoundKS71R33.frame_read40 separatedNode D P H row hr
  · intro row hr a h
    exact AspisRR.RoundKS105.actual_chain_reads40 separatedNode D P H row hr a h

#print axioms accepted_path_and_transcript_reads
end AspisRR.RoundKS114
end
