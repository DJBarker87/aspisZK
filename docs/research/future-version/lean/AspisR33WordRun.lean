import AspisR33FirstReadPrefix
import AspisR33IgnoredSlot
import AspisRec40FinalWords

/-! Pointwise word-run views for the causal experiment. Model only: deployed
packed `verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variants excluded. The effective view below is data, never a prover Program. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33.WordRun
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1
open RawCutWordsFromView (frame frameFromView)
abbrev Prover := OraclePortStoredExperimentC4.Prover
abbrev project := OraclePortStoredProjectionC4.project
abbrev Run33 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :=
  eval H (RawCutProverCompiler.experiment (project P)
    (RawCutProverCompiler.verifier D (fun _ _ => true)))
def Run40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    RawCutProverCompiler.RunView :=
  let i := (eval H P).2
  (FinalRun.proverPrefix D P H, ((i.statement, effectiveProof D i.stored H i.statement i.proof), true))

theorem trace_eq (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (Run40 D P H).1 = (eval H P).1 ++
      (eval H (FS2.verifier (AspisRows40.Protocol.protocol D) (fun _ _ => true)
        (Run40 D P H).2.1.1 (Run40 D P H).2.1.2)).1 := by
  unfold Run40 FinalRun.proverPrefix FinalBridgeStatement.rawTrace40
  dsimp only
  rw [starts_effective]
  rfl

theorem consistent40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    ∀ q ∈ (Run40 D P H).1, q.2 = H q.1 := by
  rw [trace_eq]
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact FS.eval_consistent H P q h
  · exact FS.eval_consistent H _ q h

theorem early_proof (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (i : Nat) (hi : i ≠ 33) : (Run40 D P H).2.1.2 i = (Run33 D P H).2.1.2 i := by
  rw [Run33, RawCutProverCompiler.experiment_eval, OraclePortStoredProjectionC4.project_eval]
  exact effectiveProof_off33 D _ H _ _ i hi

theorem early_pub (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    (Run40 D P H).2.1.1 = (Run33 D P H).2.1.1 := by
  rw [Run33, RawCutProverCompiler.experiment_eval, OraclePortStoredProjectionC4.project_eval]
  rfl

theorem early_frame (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (i : Nat) (hi : i < 33) :
    frame D H (Run40 D P H).2.1.1 (Run40 D P H).2.1.2 i =
      frame D H (Run33 D P H).2.1.1 (Run33 D P H).2.1.2 i := by
  unfold frame
  congr 1
  apply congrArg firstCell
  rw [early_pub]
  exact r1_chain_ignore33 D H _ _ _ (early_proof D P H) i hi

theorem split (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State) :
    ∃ tail, (Run40 D P H).1 = (Run33 D P H).1 ++ tail := by
  rw [trace_eq, FS2.verifier_eval]
  rw [Run33, RawCutProverCompiler.experiment_eval, OraclePortStoredProjectionC4.project_eval,
    RawCutProverCompiler.verifier, FS2.verifier_eval]
  dsimp only
  rw [show (AspisRows40.Protocol.protocol D).r = 33 + 7 from rfl,
    List.range_add, List.map_append, List.flatten_append]
  have he : (List.range 33).map (fun j =>
      (eval H ((AspisRows40.Protocol.protocol D).chain H
        (Run40 D P H).2.1.1 (Run40 D P H).2.1.2 j).toProgram).1) =
      (List.range 33).map (fun j => (eval H ((LiteralByteProtocol.protocol D).chain H
        (eval H P).2.statement (eval H P).2.proof j).toProgram).1) := by
    apply List.map_congr_left
    intro j hj
    dsimp only [Run40]
    rw [← chain_effective]
    rw [chain_first33 D _ _ H _ _ j (List.mem_range.mp hj)]
    rfl
  rw [he]
  exact ⟨_, (List.append_assoc ..).symm⟩

theorem verifier_read40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (a : Bytes) (ha : a ∈ (eval H (FS2.verifier (AspisRows40.Protocol.protocol D)
      (fun _ _ => true) (Run40 D P H).2.1.1 (Run40 D P H).2.1.2)).1.map Prod.fst) :
    Read (Run40 D P H).1 a := by
  unfold Read
  rw [trace_eq, List.map_append]
  exact List.mem_append_right _ ha

private theorem firstCell_mem (H : Bytes → State)
    (s : Sampler Bytes State LiteralTranscript.Challenge) (a : Bytes)
    (ha : firstCell s = some a) : a ∈ (eval H s.toProgram).1.map Prod.fst := by
  cases s with
  | done c => cases ha
  | ask i k => cases ha; exact List.mem_cons_self ..
  | multi c cs nd k => cases ha; exact List.mem_cons_self ..

theorem frame_read40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (i : Nat) (hi : i < 40) :
    Read (Run40 D P H).1 (frame D H (Run40 D P H).2.1.1 (Run40 D P H).2.1.2 i) := by
  apply verifier_read40
  apply FS2.verifier_reads (AspisRows40.Protocol.protocol D) (fun _ _ => true) H _ _ i hi
  exact firstCell_mem H _ _ (AspisRec40.Frames.frame_firstCell D H _ _ i)

theorem frameFromView_eq40 (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (i : Nat) (hi : i ≤ 40) :
    frameFromView D (Run40 D P H) i =
      frame D H (Run40 D P H).2.1.1 (Run40 D P H).2.1.2 i := by
  unfold frameFromView
  rw [AspisRec40.Frames.frame_eq, AspisRec40.Frames.frame_eq]
  unfold FS2.Protocol.chain
  rw [OracleProgramReplay.transcript_eq_of_agrees (AspisRows40.Protocol.protocol D)
    (fun _ _ => true) H _ _ _ (fun a ha => OracleProgramReplay.oracleOf_eq H _
      (consistent40 D P H) a (verifier_read40 D P H a ha)) i hi]

#print axioms trace_eq
#print axioms consistent40
#print axioms early_proof
#print axioms early_frame
#print axioms split
#print axioms verifier_read40
#print axioms frame_read40
#print axioms frameFromView_eq40
end AspisR33.WordRun
end
