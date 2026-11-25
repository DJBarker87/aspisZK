import AspisRRSalt132Alias

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt134
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8
open AspisRR.RoundSalt11 AspisRR.RoundSalt15 AspisRR.RoundSalt17 AspisRR.RoundSalt39
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt61
open AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- Distinct derivation coordinates of actual stage leaves can alias only on a charged collision. -/
theorem actual_stage_alias_collision {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v w : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D (tapeOf seeds) C dec K)
    (hw : w ∈ RoundSalt82.visits D (tapeOf seeds) C dec K)
    (y z : Yc) (mid root mid' root' : State) (i j : Fin 262144)
    (by24 : y.s < 24) (bz24 : z.s < 24)
    (byrun : y.s < 3 * nAttempts D (tapeOf seeds) v.history)
    (bzrun : z.s < 3 * nAttempts D (tapeOf seeds) w.history)
    (hy : completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
      (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root K) K 18 ∈
      RoundSalt82.visitStages D (tapeOf seeds) K v)
    (hz : completed nodeC (famT (stageFamily z)) (stageId w.history.replies.length z)
      (stageLeaf D (tapeOf seeds) w.history w.history.replies.length z mid'
        (stageId w.history.replies.length z) root' K) K 18 ∈
      RoundSalt82.visitStages D (tapeOf seeds) K w)
    (different : v.history.replies.length ≠ w.history.replies.length ∨ y.s ≠ z.s ∨ i ≠ j)
    (halias : (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root K i.val).address =
      (stageLeaf D (tapeOf seeds) w.history w.history.replies.length z mid'
        (stageId w.history.replies.length z) root' K j.val).address) :
    ¬ Function.Injective seeds ∨ RoundSalt131.SaltOutputCollision D seeds K := by
  obtain ⟨m, hm, si⟩ := RoundSalt132.stage_leaf_coordinate D seeds C dec K v hv y mid root i hy byrun by24
  obtain ⟨m', hm', sj⟩ := RoundSalt132.stage_leaf_coordinate D seeds C dec K w hw z mid' root' j hz bzrun bz24
  by_cases ht : Function.Injective seeds
  · right
    let a := Fintype.equivFin (DerivIndex n) (m, ⟨y.s, by24⟩, i)
    let b := Fintype.equivFin (DerivIndex n) (m', ⟨z.s, bz24⟩, j)
    have hab : a ≠ b := by
      intro eq
      have h := (Fintype.equivFin (DerivIndex n)).injective eq
      have h1 := congrArg (fun x : DerivIndex n => x.1.val) h
      have h2 := congrArg (fun x : DerivIndex n => x.2.1.val) h
      have h3 := congrArg (fun x : DerivIndex n => x.2.2) h
      rcases different with d | d | d
      · exact d (hm.symm.trans (h1.trans hm'))
      · exact d h2
      · exact d h3
    refine ⟨a,b, fun e => hab ((RoundSalt131.derivation_inputs_distinct D seeds ht) e), ?_⟩
    exact si.symm.trans ((Round124.address_salt _ _ halias).trans sj)
  · exact Or.inl ht

#print axioms actual_stage_alias_collision
end AspisRR.RoundSalt134
end
