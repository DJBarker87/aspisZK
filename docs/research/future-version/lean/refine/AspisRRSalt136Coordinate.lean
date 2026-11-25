import AspisRRSalt132Stage
import AspisRRSalt126View

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt136
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8
open AspisRR.RoundSalt11 AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt17
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- A leaf of an actually visited stage in the installed swapped world uses
    that world's installed derivation answer, including the replaced entry. -/
theorem installed_swapped_stage_answers {n : Nat} (D : R3Data)
    (seeds : Fin (8*n) → NZ) (distinct : Function.Injective seeds)
    (values : Fin (Fintype.card (DerivIndex n)) → State)
    (H : Bytes → State) (a b : Bytes) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder)
    (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D (tapeOf seeds) C dec
      (complete (Round102.install (derivAddress D seeds) values emptyTable) (H ∘ Equiv.swap a b)))
    (es : List SEvent)
    (mem : es ∈ RoundSalt82.visitStages D (tapeOf seeds)
      (complete (Round102.install (derivAddress D seeds) values emptyTable) (H ∘ Equiv.swap a b)) v) :
    ∃ (y : Yc) (mid root : State) (h24 : y.s < 24) (m : Fin n),
      es = completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
        (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root
          (complete (Round102.install (derivAddress D seeds) values emptyTable) (H ∘ Equiv.swap a b)))
        (complete (Round102.install (derivAddress D seeds) values emptyTable) (H ∘ Equiv.swap a b)) 18 ∧
      m.val = v.history.replies.length ∧ ∀ i : Fin 262144,
      (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root
        (complete (Round102.install (derivAddress D seeds) values emptyTable) (H ∘ Equiv.swap a b)) i.val).salt =
      values (Fintype.equivFin (DerivIndex n) (m, ⟨y.s,h24⟩, i)) := by
  obtain ⟨y,mid,root,h24,m,eq,hm,hs⟩ :=
    RoundSalt132.actual_stage_coordinates D seeds C dec _ v hv es mem
  refine ⟨y,mid,root,h24,m,eq,hm,?_⟩
  intro i
  rw [hs i]
  exact complete_cached _ _ _ _ (Round102.install_at _
    (RoundSalt131.derivation_inputs_distinct D seeds distinct) values emptyTable _)

#print axioms installed_swapped_stage_answers
end AspisRR.RoundSalt136
end
