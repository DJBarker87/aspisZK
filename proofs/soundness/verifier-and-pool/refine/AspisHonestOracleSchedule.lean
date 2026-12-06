import AspisHonestZeroChallenge
import R1LiteralByteSampler

/-! Chosen answers at the literal byte sampler, including initialization and
reseed. The ordinary theorem covers the actual final rows 33--39 as well. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOracleSchedule
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open FS FS2 FS2.Duplex AspisR1 HonestOracle HonestOracleRows HonestZeroChallenge
attribute [local instance] Classical.propDecidable


theorem sampler_value (blocks : Fin 8 → State) (i : Nat)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message) :
    (eval (oracle blocks) (LiteralByteSampler.samp i P m).toProgram).2 =
      (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
        (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
        i (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase m)).toProgram).2 := by
  rw [LiteralByteSampler.eval_eq]
  rfl

theorem ordinary_literal (blocks : Fin 8 → State) (i : Nat) (hi : i < 40)
    (h0 : i ≠ 0) (h26 : i ≠ 26) (h31 : i ≠ 31)
    (P : LiteralTranscript.Prefix) (m : LiteralTranscript.Message)
    (payload : SelectedTranscriptParams.Message) (hm : LiteralTranscript.erase m = .payload payload) :
    (eval (oracle blocks) (LiteralByteSampler.samp i P m).toProgram).2 =
      (.ordinary (SelectedTranscriptParams.params.σ i 0), 0) := by
  rw [LiteralByteSampler.eval_eq]
  change (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
    i (LiteralTranscript.erasePrefix P) (LiteralTranscript.erase m)).toProgram).2 = _
  rw [hm]
  exact ordinary_row blocks i hi h0 h26 h31 _ payload

theorem initial_bounded (blocks : Fin 8 → State)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (root : State) :
    (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
      0 P (.initial root)).toProgram).2 = (.ordinary 0,0) := by
  rw [UnifiedSampler.row_zero, DuplexSamplers.initial_eval]
  have ha (st : State) : bounded blocks (PublicInitFrame.row0 SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D]) st) = code 160 := by
    simp only [bounded, PublicInitFrame.row0, absorbA, Addr.toBytes_ofBytes]
    rw [absorb_answer _ _ _ _ (by decide)]
    rfl
  simp only [ha]
  have hs : bounded blocks (squeezeA SelectedTranscriptParams.params (code 160)) = 0 := by
    simp only [bounded,squeezeA,Addr.toBytes_ofBytes,squeeze]
    exact ordinary_pair blocks 160 (by omega) 1
  have hx : bounded blocks (advanceA SelectedTranscriptParams.params (code 160)) = 0 := by
    simp only [bounded,advanceA,Addr.toBytes_ofBytes,advance]
    exact ordinary_pair blocks 160 (by omega) 2
  rw [hs,hx,SelectedTranscriptParams.params_sigma,
    SelectedChallengeMap.semantic_row 0 (by omega),semChal_zero]
  rfl

/-- Row 26's extra reseed remains an actual query to the same oracle. Its
continuation is retained explicitly; the next absorb answer is prefix-total. -/
theorem reseed_bounded (blocks : Fin 8 → State)
    (P : UnifiedSampler.Prefix SelectedTranscriptParams.Message AspisWideTower.WideExact SelectedTranscriptParams.L)
    (m : SelectedTranscriptParams.Message) :
    (eval (bounded blocks) (UnifiedSampler.samp SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params,SelectedTranscriptParams.D])
      26 P (.payload m)).toProgram).2 =
      (.ordinary (SelectedTranscriptParams.params.σ 26 0),
        oracle blocks (OpeningReseedFrame.frame P.statement.tag 0)) := by
  rw [UnifiedSampler.row_reseed,DuplexSamplers.reseeded_eval]
  have ha : bounded blocks (UnifiedSampler.absorb SelectedTranscriptParams.params 26
      P m) = code 186 := by
    simp only [bounded,UnifiedSampler.absorb,absorbA,Addr.toBytes_ofBytes]
    rw [absorb_answer _ _ _ _ (by decide)]
    rfl
  simp only [ha]
  have hs : bounded blocks (squeezeA SelectedTranscriptParams.params (code 186)) = 0 := by
    simp only [bounded,squeezeA,Addr.toBytes_ofBytes,squeeze]
    exact ordinary_pair blocks 186 (by omega) 1
  have hx : bounded blocks (advanceA SelectedTranscriptParams.params (code 186)) = 0 := by
    simp only [bounded,advanceA,Addr.toBytes_ofBytes,advance]
    exact ordinary_pair blocks 186 (by omega) 2
  rw [hs,hx]
  simp only [TranscriptView.liftChallenge,bounded,OpeningReseedFrame.addr,Addr.toBytes_ofBytes]

theorem initial_literal (blocks : Fin 8 → State) (P : LiteralTranscript.Prefix)
    (root : State) (word : LiteralTranscript.C1Word) :
    (eval (oracle blocks) (LiteralByteSampler.samp 0 P (.initial root word)).toProgram).2 = (.ordinary 0,0) := by
  rw [sampler_value]
  exact initial_bounded blocks (LiteralTranscript.erasePrefix P) root

#print axioms sampler_value
#print axioms ordinary_literal
#print axioms initial_bounded
#print axioms initial_literal
#print axioms reseed_bounded
end AspisRefine.HonestOracleSchedule
