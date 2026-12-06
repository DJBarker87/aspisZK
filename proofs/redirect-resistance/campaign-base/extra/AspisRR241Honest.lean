import AspisRR236Prefix
import AspisRR224Forged

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round241
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace OraclePortStoredExperimentC4
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round222 AspisRR.Round223 AspisRR.Round226 AspisRR.Round228 AspisRR.Round236

/-- The root drawn before an accepted selected pass is a committed root of that
    submission.  This is the parser half of the selected-pass reuse bridge. -/
theorem selected_drawn_root_committed (pre post : List KBlk) (L V : List (Bytes × State))
    (inp : Input) (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (good : GoodK tape D H (pre ++ KBlk.sub L inp true V :: post) 0)
    (root : State)
    (h0 : LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root)
    (w : Invocation SRun) (hw : w ∈ pre.flatMap KBlk.vis)
    (hr : root ∈ (Round47.drawn w.publicInput w.history w.call).roots) :
    (∃ p, AspisOneTx.parseSummed inp.stored = some p ∧
      OraclePortBatchDraft.committedRoot p 0 = root) ∧
      ∃ w : Invocation SRun, w ∈ pre.flatMap KBlk.vis ∧
        root ∈ (Round47.drawn w.publicInput w.history w.call).roots := by
  have hv := good_sub_splitK tape D H pre post L inp true V 0 good
  have ha : (eval H (AspisR33.Decision.verifier D inp.stored
      (AspisR33.dV_aspisR33 inp.stored) inp.statement inp.proof)).2 = true :=
    (congrArg Prod.snd hv).symm
  exact ⟨Round224.forged_root_committed D inp.stored H inp.statement inp.proof ha root h0,
    w, hw, hr⟩

#print axioms selected_drawn_root_committed
end AspisRR.Round241
end
