import AspisRRSalt102Full
import AspisRRSalt105Presampled

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt109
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

/-- The installed salt coordinate and its tree belong to the same completed stage. -/
theorem saved_stage_presampled {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (seeds : Fin (8 * n) → NZ)
    (distinct : Function.Injective seeds)
    (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State)
    (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D (tapeOf seeds) C dec
      (complete (Round102.install (derivAddress D seeds) values emptyTable) H))
    (t : Tree) (l : Leaf) (saved : Round49.Saved v.call.privateRun t l) :
    let K := complete (Round102.install (derivAddress D seeds) values emptyTable) H
    ∃ (m : Fin n) (j : Fin 24) (i : Fin 262144) (y : Yc) (mid root : State),
      completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
        (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root K) K 18 ∈
            RoundSalt82.visitStages D (tapeOf seeds) K v ∧
      l = stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root K i.val ∧
      j.val = y.s ∧ m.val = v.history.replies.length ∧
      t = famT (j.val % 3) ∧
      l.salt = values (Fintype.equivFin (DerivIndex n) (m,(j,i))) := by
  let K := complete (Round102.install (derivAddress D seeds) values emptyTable) H
  obtain ⟨y,mid,root,k,stage,leaf,hk,_,hy⟩ :=
    RoundSalt99.saved_stage_joint_bounds D (tapeOf seeds) C dec K v hv t l saved
  obtain ⟨m,j,i,hm,hid,hpos,ht,hr,hs,_,_⟩ :=
    RoundSalt102.saved_full_coordinate D (tapeOf seeds) C dec K v hv t l saved
  have hp : i.val = k := by rw [leaf] at hpos; exact hpos.symm
  have hj : j.val = y.s := by
    rw [leaf] at hid
    change stageId v.history.replies.length y = _ at hid
    have ha := congrArg (fun x : CommitmentId => x.1) hid
    have hb := congrArg (fun x : CommitmentId => x.2.val) hid
    simp only [stageId] at ha hb
    omega
  have installed := (RoundSalt96.installed_event_presampling D C dec seeds distinct
    (fun _ => True)).2 values H (Fintype.equivFin (DerivIndex n) (⟨m,hm⟩,(j,i)))
  have addr : derivAddress D seeds (Fintype.equivFin (DerivIndex n) (⟨m,hm⟩,(j,i))) =
      derivA D (tapeOf seeds) m (j,i) := by
    simp only [derivAddress, Equiv.symm_apply_apply, RoundSalt15.derivAll]
  rw [addr] at installed
  refine ⟨⟨m,hm⟩,j,i,y,mid,root,stage,?_,hj,hr,ht,hs.trans installed⟩
  simpa only [hp] using leaf

#print axioms saved_stage_presampled
end AspisRR.RoundSalt109
end
