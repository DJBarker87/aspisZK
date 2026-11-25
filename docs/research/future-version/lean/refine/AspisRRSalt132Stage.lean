import AspisRRSalt132Coordinate

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt132
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8
open AspisRR.RoundSalt11 AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- Every actual stage has a bounded coordinate for every leaf. -/
theorem actual_stage_coordinates {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ RoundSalt82.visits D (tapeOf seeds) C dec K)
    (es : List SEvent) (mem : es ∈ RoundSalt82.visitStages D (tapeOf seeds) K v) :
    ∃ (y : Yc) (mid root : State) (h24 : y.s < 24) (m : Fin n),
      es = completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
        (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root K) K 18 ∧
      m.val = v.history.replies.length ∧ ∀ i : Fin 262144,
      (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root K i.val).salt =
      K (derivAddress D seeds (Fintype.equivFin (DerivIndex n) (m, ⟨y.s,h24⟩, i))) := by
  obtain ⟨y,mid,root,eq,bound,h24⟩ := RoundSalt98.visit_stage_bounded D (tapeOf seeds) K v es mem
  obtain ⟨m,h,hm,hr,hh⟩ := RoundSalt100.visit_sampler_history D (tapeOf seeds) C dec K v hv
  have rep : v.history.replies.length = m := by rw [hh, stepHx_replies, hr]
  refine ⟨y,mid,root,h24,⟨m,hm⟩,eq,rep.symm,?_⟩
  intro i
  obtain ⟨m',hr',salt⟩ := stage_leaf_coordinate D seeds C dec K v hv y mid root i (eq ▸ mem) bound h24
  have same : m' = ⟨m,hm⟩ := Fin.ext (hr'.trans rep)
  simpa only [same] using salt

#print axioms actual_stage_coordinates
end AspisRR.RoundSalt132
end
