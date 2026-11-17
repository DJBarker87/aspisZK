import AspisRR77CanonicalRecorded

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round77
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 OraclePortStoredExperimentC4 AspisOneTx

theorem actual_row_inclusion (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (r : Nat) (hr : r < 33) (av : Bytes × State)
    (mem : av ∈ (eval H ((LiteralByteProtocol.protocol D).chain H
      (AspisR33.Run.input P H).statement (AspisR33.Run.input P H).proof r).toProgram).1) :
    av ∈ (AspisR33.Run.run40 D P H).1 := by
  have read := AspisR33.Run.chain_reads40 D P H r hr av.1 (List.mem_map.mpr ⟨av,mem,rfl⟩)
  have pair := pair_of_read H (AspisR33.HitMass.original D AspisR33.dV_aspisR33 P) av.1 read
  have value := FS.eval_consistent H
    ((LiteralByteProtocol.protocol D).chain H (AspisR33.Run.input P H).statement
      (AspisR33.Run.input P H).proof r).toProgram av mem
  simpa only [← value,Prod.mk.eta] using pair

/-- Every canonical row receipt is in the actual accepted run's shared log.
The message-shape witnesses are obtained from its accepted parser, not supplied
by a source contract. -/
theorem accepted_prefix (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (accepted : (AspisR33.Run.run40 D P H).2.2 = true) :
    ∃ (c1 : State) (word : LiteralTranscript.C1Word) (b : Nat → SelectedTranscriptParams.Message),
      (AspisR33.Run.input P H).proof 0 = .initial c1 word ∧
      (∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase ((AspisR33.Run.input P H).proof r) = .payload (b r)) ∧
      BuildRecorded H (AspisR33.Run.run40 D P H).1
        (AspisR33.Run.input P H).statement c1 (fun r => (b r).val) 64 := by
  classical
  obtain ⟨_,_,parsed,q,i,hp,_,_,_,_⟩ := AspisR33.accepted_detailsSR33 _ _ _ H
    (AspisR33.Run.accepted40 D P H accepted)
  have aligned := (AspisOneTx.parsedS _ _ parsed hp).2.2.1
  rw [AspisR33.Run.reached_take33] at aligned
  obtain ⟨_,_,_,⟨root,c,row0,bytes0⟩,rows⟩ := aligned
  obtain ⟨c0,at0⟩ := OraclePortReachedRootsC6.erased_index D P H 0 (by omega)
  have erase0 := congrArg Prod.fst (Option.some.inj (at0.symm.trans row0))
  have initial : ∃ word, (AspisR33.Run.input P H).proof 0 = .initial root word := by
    cases eq : (AspisR33.Run.input P H).proof 0 with
    | initial r w =>
      simp only [eq,LiteralTranscript.erase,TranscriptView.Message.initial.injEq] at erase0
      subst r
      exact ⟨w,rfl⟩
    | payload b => simp [eq,LiteralTranscript.erase] at erase0
    | c2 b w => simp [eq,LiteralTranscript.erase] at erase0
    | second b w => simp [eq,LiteralTranscript.erase] at erase0
  obtain ⟨word,initial⟩ := initial
  have payloads (r : Nat) (valid : 0 < r ∧ r ≤ 31) :
      ∃ b : SelectedTranscriptParams.Message,
        LiteralTranscript.erase ((AspisR33.Run.input P H).proof r) = .payload b := by
    obtain ⟨b,c,row,_⟩ := rows r valid.1 (by omega)
    obtain ⟨c',atRow⟩ := OraclePortReachedRootsC6.erased_index D P H r (by omega)
    exact ⟨b,congrArg Prod.fst (Option.some.inj (atRow.symm.trans row))⟩
  let b : Nat → SelectedTranscriptParams.Message := fun r =>
    if valid : 0 < r ∧ r ≤ 31 then Classical.choose (payloads r valid)
    else ⟨[],by simp⟩
  have payload (r : Nat) (lo : 0 < r) (hi : r ≤ 31) :
      LiteralTranscript.erase ((AspisR33.Run.input P H).proof r) = .payload (b r) := by
    dsimp only [b]
    rw [dif_pos (show 0 < r ∧ r ≤ 31 from ⟨lo,hi⟩)]
    exact Classical.choose_spec (payloads r ⟨lo,hi⟩)
  refine ⟨root,word,b,initial,payload,?_⟩
  apply canonical_recorded64 D H _ _ root word b _ initial payload
  intro r hr av mem
  exact actual_row_inclusion D P H r (by omega) av mem

#print axioms actual_row_inclusion
#print axioms accepted_prefix
end AspisRR.Round77
end
