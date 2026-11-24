import AspisRRKS92View

/-! The recovered words use only the causal prefix for any terminal decision. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS92
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.BinMerkle32Path OraclePortStoredExperimentC4
open AspisR33 AspisR33.WordRun AspisR33.WordStability

theorem original_words (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) :
    AspisRR.RoundKS79.wordsFromRun node D (view (eval H (HitMass.original D d P))) =
      AspisRR.RoundKS79.wordsFromRun node D (Run40 D P H) := by
  have split : ∃ tail, (eval H (HitMass.original D d P)).1 = FinalRun.proverPrefix D P H ++ tail := by
    rw [HitMass.original_eval]
    unfold FinalRun.proverPrefix FinalBridgeStatement.rawTrace40 Starts.verifier
    dsimp only
    rw [eval_bind]
    change ∃ terminal, (eval H P).1 ++
      (eval H (AspisR33.Decision.verifier D (eval H P).2.stored (d (eval H P).2.stored)
        (eval H P).2.statement (eval H P).2.proof)).1 = _
    rw [AspisR33.Decision.verifier, eval_bind]
    simp only [eval, List.append_nil]
    exact ⟨_, (List.append_assoc ..).symm⟩
  obtain ⟨tail, ht⟩ := split
  let v := view (eval H (HitMass.original D d P))
  let e : RawCutProverCompiler.RunView := ((extended D P H tail).1, ((extended D P H tail).2.1, v.2.2))
  have same : SameView33 (view (eval H (HitMass.original D d P))) e := by
    refine ⟨ht, ?_, ?_, ?_⟩
    · rw [HitMass.original_eval]; rfl
    · intro j hj
      rw [HitMass.original_eval]
      exact (effectiveProof_off33 D _ H _ _ j hj).symm
    · rfl
  have he := words_sameView33 node D _ _ same
  exact he.trans (words_extended node D P H tail (by
    change ∀ q ∈ FinalRun.proverPrefix D P H ++ tail, q.2 = H q.1
    rw [← ht]; exact FS.eval_consistent H _))

#print axioms original_words
end AspisRR.RoundKS92
end
