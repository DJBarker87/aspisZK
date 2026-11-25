import AspisRRKS115Actual

/-! First-read order across each actual adjacent row through the query entry. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS115
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

/-- The row-31 query sampler starts with the same state-carrying absorb
as the ordinary and reseeded positive rows. -/
theorem payload_entry_target {M Cv : Type} {L : Nat} (p : Params M Cv L)
    (hD : 5 ≤ p.D) (row : Nat) (positive : row ≠ 0)
    (T : UnifiedSampler.Prefix M Cv L) (m : M) :
    AspisRR.RoundKS60.nodeCTarget 4
      ((firstCell (ProgramSamplerMap.map Addr.toBytes
        (UnifiedSampler.samp p hD row T (.payload m)))).getD []) =
      some (UnifiedSampler.stateOf p T) := by
  by_cases reseed : row = 26
  · subst row
    rw [UnifiedSampler.row_reseed]
    change AspisRR.RoundKS60.nodeCTarget 4 (UnifiedSampler.absorb p 26 T m).toBytes = _
    exact AspisRR.RoundKS112.absorb_target p _ _ _ _
  · by_cases query : row = 31
    · subst row
      rw [UnifiedSampler.row_query]
      change AspisRR.RoundKS60.nodeCTarget 4 (UnifiedSampler.absorb p 31 T m).toBytes = _
      exact AspisRR.RoundKS112.absorb_target p _ _ _ _
    · rw [UnifiedSampler.row_ordinary p hD row positive reseed query]
      change AspisRR.RoundKS60.nodeCTarget 4 (UnifiedSampler.absorb p row T m).toBytes = _
      exact AspisRR.RoundKS112.absorb_target p _ _ _ _

theorem actual_entry_target (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (row : Nat) (positive : row ≠ 0) (bound : row < 33) :
    AspisRR.RoundKS60.nodeCTarget 4 (frame D P H row) =
      some (UnifiedSampler.stateOf SelectedTranscriptParams.params
        (LiteralTranscript.erasePrefix (rowPrefix D P H row))) := by
  have valid := accepted_messages D P H ha row bound
  unfold frame
  rw [AspisRR.RoundKS71R33.frame_eq40 separatedNode D P H row (by omega)]
  change AspisRR.RoundKS60.nodeCTarget 4
    ((firstCell (ProgramSamplerMap.map Addr.toBytes
      (LiteralTranscript.samp row (rowPrefix D P H row) ((input P H).proof row)))).getD []) = _
  unfold LiteralTranscript.samp
  cases msg : LiteralTranscript.erase ((input P H).proof row) with
  | initial root =>
    rw [msg] at valid
    cases row with
    | zero => exact (positive rfl).elim
    | succ i => exact False.elim valid
  | payload b =>
    exact payload_entry_target _ _ row positive _ b

private theorem targetChain_snoc (H : Bytes → State) (a : Bytes)
    (mid : List Bytes) (b c : Bytes)
    (links : AspisRR.RoundKS111.targetChain H a (mid ++ [b]))
    (last : ∃ j : Fin 5, AspisRR.RoundKS60.nodeCTarget j c = some (H b)) :
    AspisRR.RoundKS111.targetChain H a (mid ++ [b, c]) := by
  induction mid generalizing a with
  | nil => exact ⟨links.1, last, trivial⟩
  | cons x xs ih => exact ⟨links.1, ih x links.2⟩

/-- Ordinary advance/absorb, the row-26 reseed, and the transition into the
row-31 query all use the existing five-target event. -/
theorem adjacent_before (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q)
    (clean : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q)
      emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1)
    (row : Nat) (bound : row < 31) :
    Before (eval H (HitMass.original D (decision separatedNode) P)).1
      (frame D P H row) (frame D P H (row+1)) := by
  obtain ⟨mid, b, links, reads, output⟩ := actual_row_exit D P H ha row bound
  have target : AspisRR.RoundKS60.nodeCTarget 4 (frame D P H (row+1)) = some (H b) :=
    (actual_entry_target D P H ha (row+1) (by omega) (by omega)).trans
      (congrArg some output)
  have chain := targetChain_snoc H _ mid b (frame D P H (row+1)) links ⟨4, target⟩
  have acceptedReads := AspisRR.RoundKS114.accepted_path_and_transcript_reads D P H ha
  have oldReads : ∀ x ∈ frame D P H row :: (mid ++ [b]),
      Read (eval H (HitMass.original D (decision separatedNode) P)).1 x := by
    intro x hx
    exact acceptedReads.2.1 row (by omega) x (reads x hx)
  apply AspisRR.RoundKS111.target_chain_before iv H _ Q
    (FS.eval_consistent H _) budget clean (frame D P H row) (mid ++ [b, frame D P H (row+1)])
    chain ?_ (frame D P H (row+1)) (by simp)
  intro x hx
  simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hx | rfl | hx
  · exact oldReads _ (by simp)
  · exact oldReads _ (by simp [hx])
  · exact oldReads _ (by simp)
  · have eq : x = frame D P H (row+1) := by simpa using hx
    subst x
    exact acceptedReads.1 (row+1) (by omega)

#print axioms payload_entry_target
#print axioms actual_entry_target
#print axioms adjacent_before
end AspisRR.RoundKS115
end
