import AspisR33FinalBridge

/-! R33 phase 2c W4 on the actual prover-prefix trace. Model only: deployed
packed `verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variants are excluded. The prior is the prover's entire actual issued trace,
never empty by specialization. Word-choice stability (W3) and final_decodes for
the complete recorded experiment remain separate obligations. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.FirstReadPrefix
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open CanonicalCutEnrichedTranscript

theorem prover_decodes_and_follows40 (D : LiteralByteProtocol.Decoder)
    (P : OraclePortStoredExperimentC4.Prover) (H : Bytes → State) :
    let i := (eval H P).2
    (∀ j < 33, LiteralTranscript.valid j (i.proof j)) →
    (∀ j, 34 ≤ j → j < 40 → ∃ b, i.proof j = .payload b) →
    i.statement.tag = 2 →
    ∀ Q, firstReads emptyTable (FinalRun.proverPrefix D P H) ≤ Q →
    ¬ hitsBad (AllAddressCollision.bad SelectedTranscriptParams.params.iv
      BinRawByteCollisionTargets.pred Q) emptyTable (FinalRun.proverPrefix D P H) →
    ∀ n, 33 ≤ n → n < 40 → ∀ raw,
    firstCell (chainR33 (pr D) i.stored H i.statement i.proof n) = some raw →
    ∀ W : Words,
    let T := tableBefore emptyTable (FinalRun.proverPrefix D P H) raw
    LiteralTableWordChoiceBin.choose raw T
      (LiteralTranscript.erasePrefix (transcriptR33 (pr D) i.stored H i.statement i.proof n))
      (LiteralTranscript.erase (effectiveMessage D i.stored H i.statement i.proof n)) = W →
    ∃ own pend g, AspisRows40.FinalByte.fin n raw T = some (own, pend, g) ∧
      bfollow g (traceFrom (FinalRun.proverPrefix D P H) raw) own pend T =
        some (enrichPrefix W (transcriptR33 (pr D) i.stored H i.statement i.proof n),
          enrichMessage W (effectiveMessage D i.stored H i.statement i.proof n),
          (eval H (chainR33 (pr D) i.stored H i.statement i.proof n).toProgram).2) := by
  dsimp only
  intro hvalid hlate htag Q hQ hout n hlo hhi raw hfirst W hwords
  exact FinalBridge.decodes_and_follows40 D (eval H P).2.stored (fun _ _ => true) H
    (eval H P).2.statement (eval H P).2.proof hvalid hlate htag (eval H P).1
    (FS.eval_consistent H P) Q hQ hout n hlo hhi raw hfirst W hwords

#print axioms prover_decodes_and_follows40
end AspisR33.FirstReadPrefix
end
