import AspisRRSalt125Witness

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt125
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

/-- Attach the pre-sampled coordinate to the very leaf selected by the terminal event. -/
theorem terminal_saved_coordinate {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (seeds : Fin (8 * n) → NZ)
    (distinct : Function.Injective seeds)
    (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State)
    (z : Round56.Observation)
    (visits : z.2.2.2 = RoundSalt82.visits D (tapeOf seeds) C dec
      (complete (Round102.install (derivAddress D seeds) values emptyTable) H))
    (arm : Round56.Semantic dec z (fun p _ kind v id t =>
      RoundSalt94.preimageAt nodeC dec z p kind v id t)) :
    ∃ (id : CommitmentId) (v : Invocation SRun) (t : Tree) (event : Nat) (l : Leaf)
      (m : Fin n) (j : Fin 24) (i : Fin 262144) (y : Yc) (mid root : State),
      Round56.LeafRead z v event t l ∧ l.instanceId = id ∧
      l.label ∉ Round132.shownFor z.2.2.2 id ∧
      completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
        (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root
          (complete (Round102.install (derivAddress D seeds) values emptyTable) H))
        (complete (Round102.install (derivAddress D seeds) values emptyTable) H) 18 ∈
          RoundSalt82.visitStages D (tapeOf seeds)
            (complete (Round102.install (derivAddress D seeds) values emptyTable) H) v ∧
      l = stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root
        (complete (Round102.install (derivAddress D seeds) values emptyTable) H) i.val ∧
      j.val = y.s ∧ m.val = v.history.replies.length ∧ t = famT (j.val % 3) ∧
      l.salt = values (Fintype.equivFin (DerivIndex n) (m,(j,i))) := by
  obtain ⟨id,v,t,event,l,hv,read,saved,hi,unseen⟩ := terminal_saved_visit dec z arm
  rw [visits] at hv
  obtain ⟨m,j,i,y,mid,root,stage,leaf,hj,hm,ht,hs⟩ :=
    RoundSalt109.saved_stage_presampled D C dec seeds distinct values H v hv t l saved
  exact ⟨id,v,t,event,l,m,j,i,y,mid,root,read,hi,unseen,stage,leaf,hj,hm,ht,hs⟩

/-- The visit equality is definitional for the installed experiment, for any campaign. -/
theorem installed_visits {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (seeds : Fin (8 * n) → NZ)
    (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State) :
    (run (complete (Round102.install (derivAddress D seeds) values emptyTable) H)
      (genI nodeC D (tapeOf seeds) C dec)).2.2.2 =
    RoundSalt82.visits D (tapeOf seeds) C dec
      (complete (Round102.install (derivAddress D seeds) values emptyTable) H) := rfl

#print axioms terminal_saved_coordinate
#print axioms installed_visits
end AspisRR.RoundSalt125
end
