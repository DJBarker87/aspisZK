import AspisRR241Honest

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round243
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace OraclePortStoredExperimentC4
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round222 AspisRR.Round226 AspisRR.Round228

/-- Reuse at submission index i, using the selected stored bytes and prior visits. -/
def ReusedK (bs : List KBlk) (i : Nat) : Prop :=
  ∃ (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool),
    bs = pre ++ KBlk.sub L inp ok V :: post ∧
    (pre.filter KBlk.isSub).length = i ∧
    ∃ p, AspisOneTx.parseSummed inp.stored = some p ∧
      ∃ k < 3, ∃ w : Invocation SRun, w ∈ pre.flatMap KBlk.vis ∧
        OraclePortBatchDraft.committedRoot p k ∈
          (Round47.drawn w.publicInput w.history w.call).roots

/-- A drawn root of the accepted selected submission witnesses campaign reuse. -/
theorem honest_first_read_reusedK
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (good : GoodK tape D H (pre ++ KBlk.sub L inp true V :: post) 0)
    (root : State)
    (h0 : LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root)
    (w : Invocation SRun) (hw : w ∈ pre.flatMap KBlk.vis)
    (hr : root ∈ (Round47.drawn w.publicInput w.history w.call).roots) :
    ReusedK (pre ++ KBlk.sub L inp true V :: post) (pre.filter KBlk.isSub).length := by
  obtain ⟨⟨p, hp, hc⟩, _⟩ :=
    Round241.selected_drawn_root_committed pre post L V inp tape D H good root h0 w hw hr
  exact ⟨pre, post, L, V, inp, true, rfl, rfl, p, hp, 0, by omega, w, hw, hc ▸ hr⟩

#print axioms honest_first_read_reusedK
end AspisRR.Round243
end
