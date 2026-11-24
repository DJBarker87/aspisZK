import AspisRRSalt99Bound

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt99
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- Every saved salt is read from an address in its call's finite derivation inventory. -/
theorem saved_salt_inventory {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (j : Fin 24) (i : Fin 262144),
      l.salt = (v.history.table (RoundSalt13.derivA D tape v.history.replies.length (j,i))).getD 0 := by
  obtain ⟨y,mid,root,i,stage,eq,hi,hb,h24⟩ := saved_stage_joint_bounds D tape C dec K v hv t l saved
  have hi' : i < 262144 := by simpa using hi
  have hf : fin3 (stageFamily y) = fin3 y.s := by
    apply Fin.ext
    simp only [fin3, stageFamily]
    have h := Nat.mod_lt y.s (by omega : 0 < 3)
    split <;> (try split) <;> omega
  refine ⟨⟨y.s,h24⟩,⟨i,hi'⟩,?_⟩
  rw [eq]
  simp only [stageLeaf, salt3, dif_pos hi', RoundSalt13.derivA, hf]

#print axioms saved_salt_inventory
end AspisRR.RoundSalt99
end
