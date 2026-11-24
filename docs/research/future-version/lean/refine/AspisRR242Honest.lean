import AspisRR241Honest

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round242
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace OraclePortStoredExperimentC4
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round222 AspisRR.Round226 AspisRR.Round228

/-- Conditional bridge for an independently supplied outcome-shaped trace.
The selected input and visit must be attached to that trace. -/
theorem honest_first_read_reused_conditional
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (tape : Nat → State) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (good : GoodK tape D H (pre ++ KBlk.sub L inp true V :: post) 0)
    (root : State)
    (h0 : LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root)
    (w : Invocation SRun) (hw : w ∈ pre.flatMap KBlk.vis)
    (hr : root ∈ (Round47.drawn w.publicInput w.history w.call).roots)
    (T : Trace SRun (Outcome × Bool))
    (stored : (eval H (erase T)).2.1.forgery.stored = inp.stored)
    (visit : w ∈ (run H T).2.2.2) :
    RootSplit.Reused (Round47.own T) (eval H (erase T)) := by
  obtain ⟨⟨p, hp, hc⟩, _⟩ :=
    Round241.selected_drawn_root_committed pre post L V inp tape D H good root h0 w hw hr
  refine ⟨p, ?_, 0, by omega, ?_⟩
  · rw [stored]; exact hp
  · rw [hc]
    change root ∈ Round37.produced T Round47.drawn (eval H (erase T))
    rw [Round37.produced_at]
    exact List.mem_flatMap.mpr ⟨w, visit, hr⟩

#print axioms honest_first_read_reused_conditional
end AspisRR.Round242
end
