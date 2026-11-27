import AspisRR97ParserAudit

/-! Corrected literal root frames. OraclePortCompactDraft.rowBytes places the
folded 256-byte payload at wire offset 7751 in row 30. Row 28 is unrelated.
The old Round96 parser remains unchanged. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round98
open FS FS2 AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired

def inputRoot (a : Bytes) : Option (State × Nat) :=
  if a.take 38 = RawTranscriptFrameBytes.semanticDomain then
    (BinRawByteCollisionTargets.trailing a).map (fun root => (root,0))
  else if (a.drop 32).take 2 = [0,RawTranscriptFrameBytes.label 2] then
    (BinRawByteCollisionTargets.trailing a).map (fun root => (root,1))
  else if (a.drop 32).take 2 = [0,RawTranscriptFrameBytes.label 30] then
    (BinRawByteCollisionTargets.fixed 38 a).map (fun root => (root,2))
  else none

theorem inputRoot_target (a : Bytes) (root : State) (kind : Nat)
    (parsed : inputRoot a = some (root,kind)) :
    ∃ target : Fin 5, BinRawByteCollisionTargets.pred target a = some root := by
  unfold inputRoot at parsed
  split at parsed
  · cases ht : BinRawByteCollisionTargets.trailing a with
    | none => simp [ht] at parsed
    | some r =>
      have eq : r = root ∧ 0 = kind := by simpa [ht] using parsed
      exact ⟨2,by simpa [BinRawByteCollisionTargets.pred_tail,eq.1] using ht⟩
  · split at parsed
    · cases ht : BinRawByteCollisionTargets.trailing a with
      | none => simp [ht] at parsed
      | some r =>
        have eq : r = root ∧ 1 = kind := by simpa [ht] using parsed
        exact ⟨2,by simpa [BinRawByteCollisionTargets.pred_tail,eq.1] using ht⟩
    · split at parsed
      · cases ht : BinRawByteCollisionTargets.fixed 38 a with
        | none => simp [ht] at parsed
        | some r =>
          have eq : r = root ∧ 2 = kind := by simpa [ht] using parsed
          exact ⟨3,by simpa [BinRawByteCollisionTargets.pred_middle,eq.1] using ht⟩
      · contradiction

theorem initial_root (x : Public) (root : State) :
    inputRoot (Fixed.semanticStartAddress x root) = some (root,0) := by
  have dom : RawTranscriptFrameBytes.semanticDomain.length = 38 := rfl
  simp only [Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
    List.append_assoc]
  rw [inputRoot,if_pos (by rw [List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)])]
  simp only [← List.append_assoc,BinRawByteCollisionTargets.trailing_frame,Option.map_some]

theorem row2_root (s root : State) (pre : Bytes) :
    inputRoot (RawTranscriptFrameBytes.absorb s 2 (pre ++ bytes root)) = some (root,1) := by
  rw [inputRoot,if_neg (Round97.absorb_not_initial s 2 _)]
  have marker : ((RawTranscriptFrameBytes.absorb s 2 (pre ++ bytes root)).drop 32).take 2 =
      [0,RawTranscriptFrameBytes.label 2] := by
    simp [RawTranscriptFrameBytes.absorb,List.drop_append,bytes_length]
  rw [if_pos marker]
  simp only [RawTranscriptFrameBytes.absorb,← List.append_assoc,
    BinRawByteCollisionTargets.trailing_frame,Option.map_some]

theorem row30_root (s root : State) (rest : Bytes) :
    inputRoot (RawTranscriptFrameBytes.absorb s 30
      (RawTranscriptFrameBytes.lengthBytes 256 ++ bytes root ++ rest)) = some (root,2) := by
  rw [inputRoot,if_neg (Round97.absorb_not_initial s 30 _)]
  have marker : ((RawTranscriptFrameBytes.absorb s 30
      (RawTranscriptFrameBytes.lengthBytes 256 ++ bytes root ++ rest)).drop 32).take 2 =
      [0,RawTranscriptFrameBytes.label 30] := by
    simp [RawTranscriptFrameBytes.absorb,List.drop_append,bytes_length]
  have different : ((RawTranscriptFrameBytes.absorb s 30
      (RawTranscriptFrameBytes.lengthBytes 256 ++ bytes root ++ rest)).drop 32).take 2 ≠
      [0,RawTranscriptFrameBytes.label 2] := by
        rw [marker]; simp [RawTranscriptFrameBytes.label]
  rw [if_neg different,if_pos marker]
  rw [← BinRawByteCollisionTargets.pred_middle,Round97.row30_existing_target]
  rfl

/-- Target adequacy for arbitrary payload bytes; the accepted-run caller
supplies the existing target receipt, rather than a new root-shape premise. -/
theorem row_target (s : State) (payload : Bytes) (root : State) (kind : Fin 2)
    (target : BinRawByteCollisionTargets.pred (if kind.val = 0 then 2 else 3)
      (RawTranscriptFrameBytes.absorb s (if kind.val = 0 then 2 else 30) payload) = some root) :
    inputRoot (RawTranscriptFrameBytes.absorb s (if kind.val = 0 then 2 else 30) payload) =
      some (root,kind.val+1) := by
  fin_cases kind
  · change BinRawByteCollisionTargets.pred 2 (RawTranscriptFrameBytes.absorb s 2 payload) = _ at target
    change inputRoot (RawTranscriptFrameBytes.absorb s 2 payload) = some (root,1)
    rw [inputRoot,if_neg (Round97.absorb_not_initial s 2 _)]
    have marker : ((RawTranscriptFrameBytes.absorb s 2 payload).drop 32).take 2 =
        [0,RawTranscriptFrameBytes.label 2] := by
      simp [RawTranscriptFrameBytes.absorb,bytes_length]
    rw [if_pos marker,← BinRawByteCollisionTargets.pred_tail,target]
    rfl
  · change BinRawByteCollisionTargets.pred 3 (RawTranscriptFrameBytes.absorb s 30 payload) = _ at target
    change inputRoot (RawTranscriptFrameBytes.absorb s 30 payload) = some (root,2)
    rw [inputRoot,if_neg (Round97.absorb_not_initial s 30 _)]
    have marker : ((RawTranscriptFrameBytes.absorb s 30 payload).drop 32).take 2 =
        [0,RawTranscriptFrameBytes.label 30] := by
      simp [RawTranscriptFrameBytes.absorb,bytes_length]
    have different : ((RawTranscriptFrameBytes.absorb s 30 payload).drop 32).take 2 ≠
        [0,RawTranscriptFrameBytes.label 2] := by
      rw [marker]; simp [RawTranscriptFrameBytes.label]
    rw [if_neg different,if_pos marker,← BinRawByteCollisionTargets.pred_middle,target]
    rfl

#print axioms row_target

#print axioms inputRoot_target
#print axioms initial_root
#print axioms row2_root
#print axioms row30_root
end AspisRR.Round98
end
