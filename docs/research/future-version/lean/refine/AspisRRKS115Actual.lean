import AspisRRKS115Sampler
import AspisRRKS114Reads
import AspisRRKS114Statement

/-! The sampler exits identified in the actual accepted chain logs. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKS115
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

abbrev rowPrefix (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (row : Nat) :=
  (LiteralByteProtocol.protocol D).transcript H (input P H).statement (input P H).proof row

abbrev frame (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (row : Nat) :=
  RawCutWordsFromView.frameFromView D
    (view (AspisRR.RoundKS71R33.run40 separatedNode D P H)) row

/-- Acceptance supplies the constructor schedule; it is not a prover restriction. -/
theorem accepted_messages (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (row : Nat) (bound : row < 33) :
    UnifiedSampler.messageValid row (LiteralTranscript.erase ((input P H).proof row)) := by
  obtain ⟨p, _, _, _, parsed, _, _, _⟩ :=
    AspisRR.RoundKS22.accepted_parts separatedNode D P H ha
  have aligned := (parsedS _ _ p parsed).2.2.1
  rw [reached_take33] at aligned
  obtain ⟨_, _, _, zero, rows⟩ := aligned
  obtain ⟨ch, atRow⟩ := OraclePortReachedRootsC6.erased_index D P H row bound
  by_cases hr : row = 0
  · subst row
    obtain ⟨root, c, atZero, _⟩ := zero
    have msg := congrArg Prod.fst (Option.some.inj (atRow.symm.trans atZero))
    change LiteralTranscript.erase ((input P H).proof 0) = .initial root at msg
    rw [msg]
    trivial
  · obtain ⟨b, c, atPositive, _⟩ := rows row (by omega) bound
    have msg := congrArg Prod.fst (Option.some.inj (atRow.symm.trans atPositive))
    change LiteralTranscript.erase ((input P H).proof row) = .payload b at msg
    rw [msg]
    cases row with
    | zero => exact (hr rfl).elim
    | succ i => exact True.intro

/-- Every state-carrying address is read in the actual chain, including the
row-zero absorb and row-26 reseed, and its exit is the next prefix state. -/
theorem actual_row_exit (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (row : Nat) (bound : row < 31) :
    ∃ mid b, AspisRR.RoundKS111.targetChain H (frame D P H row) (mid ++ [b]) ∧
      (∀ x ∈ frame D P H row :: (mid ++ [b]),
        x ∈ (eval H (chainR33 (pr D) (input P H).stored H
          (input P H).statement (input P H).proof row).toProgram).1.map Prod.fst) ∧
      UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix (rowPrefix D P H (row+1))) = H b := by
  have valid := accepted_messages D P H ha row (by omega)
  have exits := sampler_exit SelectedTranscriptParams.params
    (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D])
    H row (LiteralTranscript.erasePrefix (rowPrefix D P H row))
    (LiteralTranscript.erase ((input P H).proof row)) valid (by omega)
  change ∃ a mid b,
    firstCell (LiteralByteSampler.samp row (rowPrefix D P H row) ((input P H).proof row)) = some a ∧
    AspisRR.RoundKS111.targetChain H a (mid ++ [b]) ∧
    (∀ x ∈ a :: (mid ++ [b]), x ∈
      (eval H (LiteralByteSampler.samp row (rowPrefix D P H row)
        ((input P H).proof row)).toProgram).1.map Prod.fst) ∧
    (eval H (LiteralByteSampler.samp row (rowPrefix D P H row)
      ((input P H).proof row)).toProgram).2.2 = H b at exits
  obtain ⟨a, mid, b, first, links, reads, output⟩ := exits
  have entry : frame D P H row = a := by
    unfold frame
    rw [AspisRR.RoundKS71R33.frame_eq40 separatedNode D P H row (by omega)]
    change (firstCell (LiteralByteSampler.samp row (rowPrefix D P H row)
      ((input P H).proof row))).getD [] = a
    rw [first]
    rfl
  refine ⟨mid, b, entry.symm ▸ links, ?_, ?_⟩
  · rw [chain_first33 D (AspisRows40.Protocol.protocol D).extract
      (input P H).stored H (input P H).statement (input P H).proof row (by omega)]
    rw [entry]
    exact reads
  · change UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix ((rowPrefix D P H row).ext ((input P H).proof row)
        (eval H (LiteralByteSampler.samp row (rowPrefix D P H row)
          ((input P H).proof row)).toProgram).2)) = H b
    rw [LiteralTranscript.erasePrefix_ext, UnifiedSampler.stateOf_ext]
    exact output

#print axioms accepted_messages
#print axioms actual_row_exit
end AspisRR.RoundKS115
end
